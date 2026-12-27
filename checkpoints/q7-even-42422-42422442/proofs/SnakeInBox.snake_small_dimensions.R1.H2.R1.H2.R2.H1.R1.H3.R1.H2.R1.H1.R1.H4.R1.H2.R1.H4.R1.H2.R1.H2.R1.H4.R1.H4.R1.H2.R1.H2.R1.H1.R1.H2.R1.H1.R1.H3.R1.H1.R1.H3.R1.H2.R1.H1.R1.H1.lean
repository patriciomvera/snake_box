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
private def s32267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 8707908145663846449220) (lf 57349)) (node (lf 100616656707719) (lf 918821192918990878) (lf 100616656707719) (lf 100616656707719)) (node (lf 15772246155) (lf 1130494775867523092) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930605) (lf 1108013059601661960) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 80396297311661228071944203) (lf 7084324422609508073488) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 92487031301390908245950482) (lf 7896017206044386557996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007239381) (lf 882796796832153638) (lf 134705007239381) (lf 134705007239381)) (node (lf 974903) (lf 1071975468100337678) (lf 974903) (lf 974903))) (node (node (lf 46732801155093) (lf 963853888912998424) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543159) (lf 864790089333997620) (lf 4362543159) (lf 4362543159)) (node (lf 2056415) (lf 130856380489838) (lf 2056415) (lf 2056415)) (node (lf 3195149) (lf 9076680872263355498518) (lf 3195149) (lf 3195149))) (node (node (lf 119309428007061) (lf 12214452278) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228243487) (lf 101165472088072) (lf 4228243487) (lf 4228243487)) (node (lf 1876069) (lf 82465519747080) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 7231952429390097743908) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204363) (lf 15033172035) (lf 8707908146763358076998) (lf 1204363)) (node (lf 127555698237606) (lf 1135001675372658732) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832738501) (lf 1130504671606538262) (lf 14832738501) (lf 14832738501)) (node (lf 7584211047) (lf 1062926485121400844) (lf 7584211047) (lf 7584211047))) (node (node (lf 112709673787525) (lf 864770300809052176) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517816152213) (lf 94565516820524) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 1130511270958104632) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338862825528) (lf 1062930883167911956) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 954862087250813060) (lf 11544100908) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 864792845495992488) (lf 963870381587365942) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 15101305037) (lf 140754334580840) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 1153052356557783062) (lf 3522847) (lf 3522847))) (node (node (lf 86441664369572614550798350) (lf 14227767368) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 140750441922748) (lf 138005219033096) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676901) (lf 14495776776) (lf 15906676901) (lf 15906676901)) (node (lf 3473751) (lf 1153052357497307172) (lf 3473751) (lf 3473751)))) (node (node (node (lf 13221601413) (lf 5829855753602429288464) (lf 140753059381352) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 963870387090407478) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920480632667160590) (lf 138001057775648) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211053) (lf 6124994650483552600078) (lf 7584211053) (lf 7584211053))) (node (node (lf 81605370723237347941498886) (lf 10201186328) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339772796951) (lf 1008906378532012078) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804653068487) (lf 138003206406212) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 1098997066267262996) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118208171548823) (lf 105564659515436) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564851) (lf 1008911877164236864) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 140754334629998) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 118760409694240) (lf 3391789) (lf 3391789))) (node (node (lf 53330676293657) (lf 117661971955796) (lf 53330676293657) (lf 53330676293657)) (node (lf 97926681115941660810297348) (lf 118757658820620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577798375) (lf 891803990382395400) (lf 16577798375) (lf 16577798375)) (node (lf 3178857) (lf 9076861025044543668262) (lf 3178857) (lf 3178857)))) (node (node (node (lf 10134610055) (lf 117657408552976) (lf 1153056760107286632) (lf 10134610055)) (node (lf 4362461229) (lf 11275206734) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 17181138976) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329169461) (lf 972867688995258382) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973577) (lf 819738698689396760) (lf 1140973577) (lf 1140973577)) (node (lf 135802505339063) (lf 1135019264605519918) (lf 135802505339063) (lf 135802505339063)) (node (lf 123159866671256) (lf 1044943975603830854) (lf 123159866671256) (lf 123159866671256)) (node (lf 3195139) (lf 1071939182068498454) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551422750854) (lf 14362001454) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107765) (lf 9298167936022699835476) (lf 8389107765) (lf 8389107765)) (node (lf 942181) (lf 1044913185854963720) (lf 942181) (lf 942181)) (node (lf 3408193) (lf 17181638688) (lf 3408193) (lf 3408193))) (node (node (lf 95119098552453) (lf 92369580851230) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661100425350) (lf 1130504671069667342) (lf 117661100425350) (lf 117661100425350)) (node (lf 128108541542568) (lf 1107993268392067080) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424633) (lf 1153049060304551992) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 155659) (lf 10603749406) (lf 9076861041537218084932) (lf 155659)) (node (lf 1035927981128999074) (lf 7896161313535881281566) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 59928551661581) (lf 118757658886164) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 1108015258624950280) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476787339) (lf 79169669414928) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 7896026213243641315372) (lf 12282388627) (lf 12282388627)) (node (lf 134704738771093) (lf 138003206160422) (lf 134704738771093) (lf 134704738771093)) (node (lf 135805189939383) (lf 8781695092272004923406) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 99516071190675) (lf 10603577374) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 954862082686779444) (lf 3825639449) (lf 3825639449)) (node (lf 1728667) (lf 138005219836022) (lf 1728667) (lf 1728667)) (node (lf 3162383) (lf 8707754997987748134934) (lf 3162383) (lf 3162383))) (node (node (lf 972878684850667668) (lf 12214730806) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575583) (lf 138001997414408) (lf 12953575583) (lf 12953575583)) (node (lf 7047258149) (lf 891795194289242120) (lf 7047258149) (lf 7047258149)) (node (lf 3457357) (lf 972886382169604132) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 16913031292) (lf 8781713137456840015942) (lf 872488965)) (node (lf 11611234443) (lf 11274928174) (lf 11611234443) (lf 11611234443)) (node (lf 15906480269) (lf 118757658902550) (lf 15906480269) (lf 15906480269)) (node (lf 7449960527) (lf 1153022669072302092) (lf 7449960527) (lf 7449960527))) (node (node (lf 918813498284261508) (lf 79172354031632) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 9298113870836938735660) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248573974) (lf 1044936279022436408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072827) (lf 972867689397911572) (lf 2072827) (lf 2072827))) (node (node (lf 47830836387863) (lf 12886278208) (lf 47830836387863) (lf 47830836387863)) (node (lf 864792845361676440) (lf 963870381587415094) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 16980353229) (lf 1130537662727225452) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 1107975676205760544) (lf 3178789) (lf 3178789))) (node (node (lf 999886538786652302) (lf 16912449608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 581699) (lf 698139315498287116) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 134148203479048) (lf 1892455) (lf 1892455)) (node (lf 3473755) (lf 8781532975879558823974) (lf 3473755) (lf 3473755)))) (node (node (node (lf 882795696851353733) (lf 684626313029550096) (lf 140753327816812) (lf 882795696851353733)) (node (lf 130304812884109) (lf 105564391194688) (lf 130304812884109) (lf 130304812884109)) (node (lf 1835212) (lf 14496784416) (lf 1835212) (lf 1835212)) (node (lf 1990771) (lf 8781325797102559870990) (lf 1990771) (lf 1990771))) (node (node (lf 87420906365063) (lf 138548666662936) (lf 87420906365063) (lf 87420906365063)) (node (lf 30239992635415) (lf 105558351282222) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1062957274601717828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 210014640521278) (lf 1153049057888632852) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100615985488019) (lf 116559775957036) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 1135023662652096584) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348640) (lf 140753998405750) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3195187) (lf 1107993268392067104) (lf 3195187) (lf 3195187))) (node (node (lf 303139) (lf 123159664394326) (lf 303139) (lf 303139)) (node (lf 1026937276964839618) (lf 1071941932861472780) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040911047) (lf 1098969576328445960) (lf 16040911047) (lf 16040911047)) (node (lf 3391851) (lf 972885284000137272) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13355901063) (lf 6641539514444890226704) (lf 9076897092324469669996) (lf 13355901063)) (node (lf 7583834159) (lf 1008923975550238806) (lf 7583834159) (lf 7583834159)) (node (lf 51132995510293) (lf 882795697320525860) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664461525) (lf 8707610878401625505806) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2214731789) (lf 963853888912736280) (lf 2214731789) (lf 2214731789)) (node (lf 135801968320663) (lf 7516831790) (lf 135801968320663) (lf 135801968320663)) (node (lf 761883) (lf 1071965573368102982) (lf 761883) (lf 761883)) (node (lf 3482023) (lf 972867689532129302) (lf 3482023) (lf 3482023))) (node (node (lf 31337759301653) (lf 105565196386356) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980123837) (lf 137998104625160) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 675621309442588680) (lf 1892581) (lf 1892581)) (node (lf 3178821) (lf 140753058463776) (lf 3178821) (lf 3178821))) (node (node (lf 99517413499013) (lf 8264916051025648255006) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 118757658837006) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 1071965570347876360) (lf 7449976939) (lf 7449976939)) (node (lf 3539321) (lf 972886384317087812) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1138821) (lf 1597486) (lf 1153055658179723332) (lf 1138821)) (node (lf 101716168335525) (lf 9298167906335885885470) (lf 101716168335525) (lf 101716168335525)) (node (lf 12249124504285601153036) (lf 1062934734143586324) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 139104127393965) (lf 140753461166088) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1155085) (lf 7822230214356251344912) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 7896071249239915102252) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406084) (lf 1071947981182058534) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1112522164304265398) (lf 1153052356020912142) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117108257235077) (lf 10603790366) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107974297) (lf 98963563331636) (lf 101717107974297) (lf 101717107974297)) (node (lf 1810525) (lf 1130533264412213352) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 1071975468637208598) (lf 3277077) (lf 3277077))) (node (node (lf 253979) (lf 12885540928) (lf 253979) (lf 253979)) (node (lf 4362592313) (lf 138004279394312) (lf 4362592313) (lf 4362592313)) (node (lf 7852564517) (lf 1071939182068416520) (lf 7852564517) (lf 7852564517)) (node (lf 3457359) (lf 1153030367264423972) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409392645) (lf 810742495423397932) (lf 9076870049835984470086) (lf 1409392645)) (node (lf 1417261) (lf 11275206702) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 1071941933532561430) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 1062968268711362572) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828891648401540) (lf 11275534360) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702322458773) (lf 98960878764078) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1130534360702631992) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436585663037532) (lf 9002839851673342902292) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 47832447049751) (lf 14228455508) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 9298122883533751631926) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 140753327317100) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 1062940778772611104) (lf 3309861) (lf 3309861))) (node (node (lf 18144022437905) (lf 123158993305676) (lf 18144022437905) (lf 18144022437905)) (node (lf 1630403) (lf 738675560435449868) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 882795691481792520) (lf 7047274535) (lf 7047274535)) (node (lf 3408225) (lf 8707755006783841157158) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 94567664025616) (lf 1108019663248212084) (lf 2617319431)) (node (lf 1062952877763674252) (lf 117659019165768) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15034056848) (lf 129752774836256) (lf 15034056848) (lf 15034056848)) (node (lf 16443662515) (lf 118756785520654) (lf 16443662515) (lf 16443662515))) (node (node (lf 86871083442314) (lf 7822131139562495524888) (lf 86871083442314) (lf 86871083442314)) (node (lf 93696104730989123407855638) (lf 5235081262) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 1098986071620747332) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249042656) (lf 9076870022348193775636) (lf 17249042656) (lf 17249042656))) (node (node (lf 118208171532423) (lf 138550008840236) (lf 118208171532423) (lf 118208171532423)) (node (lf 2056363) (lf 1135019264605536332) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 1062926485121237000) (lf 15101321433) (lf 15101321433)) (node (lf 3424567) (lf 1062958370958917664) (lf 3424567) (lf 3424567))) (node (node (lf 1400995) (lf 138553498501216) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 1107970729880502284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15503777959) (lf 118759604289544) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 8560181064089500958776) (lf 3285391) (lf 3285391)))) (node (node (node (lf 40133852274697) (lf 711647911196475408) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583670289) (lf 94562832203820) (lf 7583670289) (lf 7583670289)) (node (lf 12544308438262509879316) (lf 138003206144036) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135041812513980628) (lf 8560172033800502018062) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1543675923) (lf 7084369463003828371480) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 117655261069358) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765570287955020955674) (lf 1107994370387132486) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3178761) (lf 972868789043773462) (lf 3178761) (lf 3178761))) (node (node (lf 18143619751945) (lf 116560312827956) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 85222217662472) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 828743699054886920) (lf 1876131) (lf 1876131)) (node (lf 3342661) (lf 1108016358136594464) (lf 3342661) (lf 3342661))) (node (node (lf 8412490009117514285188) (lf 1008893184392413214) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1477237857281687620) (lf 1071941932995690510) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 15906726059) (lf 127557845188616) (lf 15906726059) (lf 15906726059)) (node (lf 3391869) (lf 9076689904751377694788) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138823) (lf 1597512) (lf 1071975471858434118) (lf 1138823)) (node (lf 101166412513444) (lf 94569274867756) (lf 101166412513444) (lf 101166412513444)) (node (lf 13758980237) (lf 140754333892628) (lf 13758980237) (lf 13758980237)) (node (lf 1135037413930401964) (lf 972859992279531532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 9887797121270329483268) (lf 819734302253563920) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93091568025198314593337364) (lf 918828887218683948) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1130538757541249062) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986913337) (lf 8707538824106122330132) (lf 7986913337) (lf 7986913337))) (node (node (lf 954846693886673028) (lf 117658348077086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288703145) (lf 9298167918430513791028) (lf 106115288703145) (lf 106115288703145)) (node (lf 6241820749) (lf 1130537662458789992) (lf 6241820749) (lf 6241820749)) (node (lf 3359007) (lf 9076843001849941131286) (lf 3359007) (lf 3359007))) (node (node (lf 1269899) (lf 12885819456) (lf 1269899) (lf 1269899)) (node (lf 141300197728441) (lf 138004682096648) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 91262015504392) (lf 15638241477) (lf 15638241477)) (node (lf 3424597) (lf 1098997067341004836) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 107214598111286) (lf 1062977069904658536) (lf 4630683653)) (node (lf 3020201997) (lf 1135006073419169844) (lf 3020201997) (lf 3020201997)) (node (lf 52232104501263) (lf 140747891458070) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958122) (lf 1153049057351761932) (lf 1958122) (lf 1958122))) (node (node (lf 43433863553039) (lf 100065759117336) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002839869819446395028) (lf 864791188308672558) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 140754334187576) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020088509751603462204) (lf 1153030366190682132) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 100615582834835) (lf 16912810108) (lf 100615582834835) (lf 100615582834835)) (node (lf 1548467) (lf 963875879145553984) (lf 1548467) (lf 1548467)) (node (lf 778319) (lf 1108016358136594459) (lf 778319) (lf 778319)) (node (lf 3227943) (lf 118759604289568) (lf 3227943) (lf 3227943))) (node (node (lf 53328528793617) (lf 14362001486) (lf 53328528793617) (lf 53328528793617)) (node (lf 46734412161093) (lf 882790748511567884) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 1071946878649925640) (lf 7986798663) (lf 7986798663)) (node (lf 3162467) (lf 1071975469710950438) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764852231) (lf 105562780467216) (lf 1153051262549065832) (lf 4764852231)) (node (lf 3154436111) (lf 1008918477992099916) (lf 3154436111) (lf 3154436111)) (node (lf 16309199059) (lf 138005084799008) (lf 16309199059) (lf 16309199059)) (node (lf 7852679253) (lf 1107963581577822222) (lf 7852679253) (lf 7852679253))) (node (node (lf 9346855575561) (lf 864783497632940056) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957911) (lf 138546787188782) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866687700) (lf 140750642962500) (lf 123159866687700) (lf 123159866687700)) (node (lf 17248813248) (lf 828744798566613014) (lf 17248813248) (lf 17248813248))) (node (node (lf 7895918115861830975622) (lf 589870) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 116555749425230) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 738668406630367240) (lf 17248821469) (lf 17248821469)) (node (lf 3473723) (lf 129756868476960) (lf 3473723) (lf 3473723))) (node (node (lf 10773348923200854310916) (lf 819747501761806366) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 698140415144149006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161865) (lf 140749836845064) (lf 7584161865) (lf 7584161865)) (node (lf 3482023) (lf 1098997068683182136) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 864783497096069136) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1369155863667130384) (lf 963864884029014060) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 134704470319301) (lf 1130534359360454692) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041811574325428) (lf 8560181040999756775438) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 12013723795) (lf 864774696573861912) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 7084369478396991160372) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056413) (lf 127557845606504) (lf 2056413) (lf 2056413)) (node (lf 3326217) (lf 9076626829067826954262) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345598996) (lf 138550545711156) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 532543) (lf 90170355646472) (lf 532543) (lf 532543)) (node (lf 1892515) (lf 1062930883167813640) (lf 1892515) (lf 1892515)) (node (lf 3293511) (lf 140753998102560) (lf 3293511) (lf 3293511))) (node (node (lf 10846928735012479320070) (lf 819742001116659742) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7181279307) (lf 698140415546802196) (lf 7181279307) (lf 7181279307)) (node (lf 1941613) (lf 135254426697736) (lf 1941613) (lf 1941613)) (node (lf 3359103) (lf 1071975471724216388) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 8781695121958818873412) (lf 90117)) (node (lf 127004935774343) (lf 963857187447881758) (lf 127004935774343) (lf 127004935774343)) (node (lf 1053954476615417994) (lf 882790749048438804) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 62129722466349) (lf 140753058463752) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9597722763) (lf 774698305577123856) (lf 9597722763) (lf 9597722763)) (node (lf 12282405043) (lf 8264952087519248678956) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 1130511269750145062) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986667575) (lf 1098997065864609806) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645284720658) (lf 1134990677303214104) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 3825655833) (lf 7822284277342989189172) (lf 3825655833) (lf 3825655833)) (node (lf 1826971) (lf 138004682965102) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 1153029266813255702) (lf 3244301) (lf 3244301))) (node (node (lf 101165338640532) (lf 116560447045686) (lf 101165338640532) (lf 101165338640532)) (node (lf 516143) (lf 107762541953032) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 738672804676943880) (lf 7315726437) (lf 7315726437)) (node (lf 3375437) (lf 972885282657959972) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 15033983072) (lf 8781695123058330501190) (lf 1597587)) (node (lf 127555698237604) (lf 100066832859182) (lf 127555698237604) (lf 127555698237604)) (node (lf 15906480325) (lf 882790749182656534) (lf 15906480325) (lf 15906480325)) (node (lf 7584211023) (lf 1107962482066194444) (lf 7584211023) (lf 7584211023))) (node (node (lf 112711552868493) (lf 79170072281104) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 1135001672419491884) (lf 134702322573477) (lf 134702322573477)) (node (lf 12618104422856248672326) (lf 891813891691561016) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 206716105818168) (lf 1071938082556870676) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 1237015) (lf 1376302) (lf 1237015) (lf 1237015)) (node (lf 864792845495992472) (lf 100063074910262) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980386013) (lf 1071986464089030764) (lf 16980386013) (lf 16980386013)) (node (lf 3178785) (lf 882795691481792544) (lf 3178785) (lf 3178785))) (node (node (lf 86441664369572064459407374) (lf 14362001480) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441922744) (lf 17181138952) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443547845) (lf 127550328406024) (lf 16443547845) (lf 16443547845)) (node (lf 3490135) (lf 1153056755543883812) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074183301) (lf 684626311284719632) (lf 1071986468182671468) (lf 11074183301)) (node (lf 130303739125925) (lf 1008906383364194358) (lf 130303739125925) (lf 130303739125925)) (node (lf 12322920488879339945998) (lf 107762541953056) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211049) (lf 7231799294908138962958) (lf 7584211049) (lf 7584211049))) (node (node (lf 81605370723245044590043146) (lf 117657945423896) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 31339772698647) (lf 100063074762798) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 1044942872669356059) (lf 135804116066455) (lf 135804116066455)) (node (lf 9335178535360133824700) (lf 140751985082388) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 100615582834823) (lf 11543314476) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 1135012667536048192) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 1130538762775740532) (lf 14967038111) (lf 14967038111)) (node (lf 3178801) (lf 1044942872669356064) (lf 3178801) (lf 3178801))) (node (node (lf 10625612834976808763408) (lf 123159530176596) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 97926681115943859833552900) (lf 1044920335097200652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257863) (lf 118758396182536) (lf 15638257863) (lf 15638257863)) (node (lf 3211625) (lf 9076870032243798425638) (lf 3211625) (lf 3211625)))) (node (node (node (lf 11208351879) (lf 123154966773776) (lf 9003083094431732973676) (lf 11208351879)) (node (lf 3154485265) (lf 138549740404814) (lf 3154485265) (lf 3154485265)) (node (lf 1744981) (lf 17181925408) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 8781388847497343172622) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2214731791) (lf 864774695634190360) (lf 2214731791) (lf 2214731791)) (node (lf 101717107859607) (lf 116553870327854) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 1130531063107223622) (lf 778333) (lf 778333)) (node (lf 3219847) (lf 1107967979624333334) (lf 3219847) (lf 3219847))) (node (node (lf 1253401) (lf 15033172014) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 1135023662652325972) (lf 8389107757) (lf 8389107757)) (node (lf 876647) (lf 1062927584632881160) (lf 876647) (lf 876647)) (node (lf 3506497) (lf 1062977062656868384) (lf 3506497) (lf 3506497))) (node (node (lf 125905692598437) (lf 1134999475678314526) (lf 125905692598437) (lf 125905692598437)) (node (lf 126457193447558) (lf 882790748645785614) (lf 126457193447558) (lf 126457193447558)) (node (lf 128108541542568) (lf 140750642249736) (lf 128108541542568) (lf 128108541542568)) (node (lf 3449251) (lf 9076861034940148318264) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286731) (lf 1376419) (lf 1153051260133146692) (lf 286731)) (node (lf 1035920284480454790) (lf 954849989938020382) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285601153092) (lf 138003206012948) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 139104127590605) (lf 140753326931976) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624270987) (lf 79170072068112) (lf 13624270987) (lf 13624270987)) (node (lf 8929043885775664726162) (lf 819749697698054188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 1044926383417786406) (lf 134705007206597) (lf 134705007206597)) (node (lf 135805928259798) (lf 1153049057485979662) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 117108257235091) (lf 98966650126366) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 98963563282484) (lf 4362543129) (lf 4362543129)) (node (lf 2056395) (lf 17181638811) (lf 2056395) (lf 2056395)) (node (lf 3244303) (lf 1153030366324899862) (lf 3244303) (lf 3244303))) (node (node (lf 118759605084310) (lf 138550679928886) (lf 118759605084310) (lf 118759605084310)) (node (lf 12819292319) (lf 14496784392) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 118757322309640) (lf 7315693637) (lf 7315693637)) (node (lf 3490125) (lf 8707755005684329529380) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 878296495940796446) (lf 9003074066341757288518) (lf 1409359877)) (node (lf 15772000427) (lf 116559507521582) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 1044920335768289302) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449927759) (lf 8707754992490189996044) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046280383705464964) (lf 1134986279256702992) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702591025317) (lf 963864885774172204) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 1130531062167699512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056435) (lf 8707601874500905631764) (lf 2056435) (lf 2056435))) (node (node (lf 47832447000599) (lf 1376328) (lf 47832447000599) (lf 47832447000599)) (node (lf 516157) (lf 100063074959414) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1108015258624950299) (lf 6510338135) (lf 6510338135)) (node (lf 3195173) (lf 140748494503968) (lf 3195173) (lf 3195173))) (node (node (lf 999903581552459926) (lf 13690847308) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 614467) (lf 1130484879725854732) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 135247849324552) (lf 7449944167) (lf 7449944167)) (node (lf 3490139) (lf 1153029267886997542) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 684626313432203280) (lf 1099009165458571374) (lf 1105927)) (node (lf 846771849111306380) (lf 105564391473216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1671312) (lf 16846094368) (lf 1671312) (lf 1671312)) (node (lf 7986913395) (lf 738668406630514702) (lf 7986913395) (lf 7986913395))) (node (node (lf 711647915559436422) (lf 711652307095502872) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 34638307581975) (lf 954868679756480558) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076770979996205891734) (lf 1130533261996294212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 210014103650366) (lf 9076861015148939018260) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 118208171532435) (lf 117659287601196) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 117655261069384) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348640) (lf 140754334695542) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3391797) (lf 140750642249760) (lf 3391797) (lf 3391797))) (node (node (lf 319523) (lf 14362214486) (lf 319523) (lf 319523)) (node (lf 954875284410613892) (lf 1130534357749841932) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911015) (lf 140748628738056) (lf 16040911015) (lf 16040911015)) (node (lf 3244397) (lf 8560172056890246201400) (lf 3244397) (lf 3244397)))) (node (node (node (lf 13356032135) (lf 6715326490739862650896) (lf 1153056760375722092) (lf 13356032135)) (node (lf 7583686673) (lf 123156577517664) (lf 7583686673) (lf 7583686673)) (node (lf 64327135043605) (lf 891802896575283236) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 1153012773601722382) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2214731785) (lf 1134990677302951960) (lf 2214731785) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 138546787237934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778323) (lf 1130534361642156102) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 1153011674626949142) (lf 3514795) (lf 3514795))) (node (node (lf 18143619768329) (lf 12080185396) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058221) (lf 85221680726024) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 81366008102920) (lf 1925349) (lf 1925349)) (node (lf 3195205) (lf 1099008059235991584) (lf 3195205) (lf 3195205))) (node (node (lf 125906229502117) (lf 774706004842872862) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 1044920335231418382) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355938164705535279146) (lf 1098987168514752520) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3187075) (lf 8560181070686570725444) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 12214362166) (lf 1153056757691367492) (lf 1204357)) (node (lf 128104447402149) (lf 1134993975838375966) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124504285601103884) (lf 1071941933398343700) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1135037413930598604) (lf 140753863868424) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9887652990688889487364) (lf 9297969740255699828752) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64325255864357) (lf 8265006130714777223212) (lf 64325255864357) (lf 64325255864357)) (node (lf 8117540287063797563540) (lf 1130534359494672422) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 135805122822326) (lf 675621310113693716) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 117110136316053) (lf 112160789856286) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115288719529) (lf 8265096207105371308084) (lf 106115288719529) (lf 106115288719529)) (node (lf 6510321749) (lf 1071984265065775208) (lf 6510321749) (lf 6510321749)) (node (lf 3162391) (lf 1108004265656238102) (lf 3162391) (lf 3162391))) (node (node (lf 221195) (lf 116561118134336) (lf 221195) (lf 221195)) (node (lf 4362543137) (lf 129752774836232) (lf 4362543137) (lf 4362543137)) (node (lf 6778560549) (lf 1107967979624251400) (lf 6778560549) (lf 6778560549)) (node (lf 3490127) (lf 1044953871812460580) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483134469) (lf 918841537910636588) (lf 1153052359779008582) (lf 2483134469)) (node (lf 3020251173) (lf 864790095776448564) (lf 3020251173) (lf 3020251173)) (node (lf 61028197556295) (lf 1130534358420930582) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040935654) (lf 1098997065730392076) (lf 16040935654) (lf 16040935654))) (node (node (lf 1171471) (lf 94568200896536) (lf 1171471) (lf 1171471)) (node (lf 6936804533563976614036) (lf 98961281417262) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 1130537659237564472) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436585663037500) (lf 1153022669609173012) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84022336846697872777953286) (lf 14362673238) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 516123) (lf 105560633049152) (lf 516123) (lf 516123)) (node (lf 6376054863) (lf 140754334613612) (lf 6376054863) (lf 6376054863)) (node (lf 3326245) (lf 1071947978161569824) (lf 3326245) (lf 3326245))) (node (node (lf 35736342749209) (lf 13691125836) (lf 35736342749209) (lf 35736342749209)) (node (lf 1663171) (lf 747682759690207244) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 891802890870751240) (lf 7986864231) (lf 7986864231)) (node (lf 3490145) (lf 8781541983078813581350) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4764803079) (lf 9664053264) (lf 140753864687732) (lf 4764803079)) (node (lf 8707709974640019669132) (lf 123156577386568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 130849265942555) (lf 1728595) (lf 1728595)) (node (lf 16577880275) (lf 1062927584633028622) (lf 16577880275) (lf 16577880275))) (node (node (lf 86871083442310) (lf 8264852997332330070040) (lf 86871083442310) (lf 86871083442310)) (node (lf 93696104703966975552176150) (lf 116553870278702) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441764505) (lf 1130537660042870852) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249042624) (lf 1153052356423565332) (lf 17249042624) (lf 17249042624))) (node (node (lf 118209782210711) (lf 12080021550) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056347) (lf 954875278705459276) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 140746883694600) (lf 17248821471) (lf 17248821471)) (node (lf 3506487) (lf 1107994367903711264) (lf 3506487) (lf 3506487))) (node (node (lf 1466531) (lf 16912449648) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 1130538755796418572) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1044936275599491080) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375473) (lf 1153030368606601272) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9739988966106397196292) (lf 9297870661063897497616) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7583834129) (lf 918828887084220460) (lf 7583834129) (lf 7583834129)) (node (lf 119311307530437) (lf 1044925283906158628) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135041812513980596) (lf 8707745986390446866446) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10134659219) (lf 819738699897421848) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 1135024762163740718) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1130538759688732742) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 8707610882799672016918) (lf 3211529) (lf 3211529))) (node (node (lf 31338296188949) (lf 117659824472116) (lf 31338296188949) (lf 31338296188949)) (node (lf 4362592311) (lf 137998775795720) (lf 4362592311) (lf 4362592311)) (node (lf 1925351) (lf 891794094777597960) (lf 1925351) (lf 1925351)) (node (lf 3162439) (lf 140753461166112) (lf 3162439) (lf 3162439))) (node (node (lf 8412526037914533249156) (lf 86868935163934) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1477237857281687560) (lf 1130534357884059662) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 16040943819) (lf 129756868476936) (lf 16040943819) (lf 16040943819)) (node (lf 3416479) (lf 1153030369411907652) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 13691805772) (lf 1098997069622706246) (lf 1204359)) (node (lf 1044936279962468516) (lf 918828893258481708) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871749) (lf 85222217744406) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298226494919463764140) (lf 1153003977374351372) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95117487743115) (lf 864770298124697616) (lf 95117487743115) (lf 95117487743115)) (node (lf 101716973740197) (lf 7822338316140471222316) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 140748629696550) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986815033) (lf 1153003977911222292) (lf 7986815033) (lf 7986815033))) (node (node (lf 954862087250813074) (lf 123155906297886) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 106115288703129) (lf 864791188845625398) (lf 106115288703129) (lf 106115288703129)) (node (lf 8389369941) (lf 1108013062084804712) (lf 8389369941) (lf 8389369941)) (node (lf 3440927) (lf 1153049058022850582) (lf 3440927) (lf 3440927))) (node (node (lf 1302559) (lf 138551351017536) (lf 1302559) (lf 1302559)) (node (lf 106115624304824) (lf 134150821412872) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241445) (lf 101158828113928) (lf 15638241445) (lf 15638241445)) (node (lf 3359063) (lf 1108004266595762212) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 963877534855512118) (lf 1071984269159415912) (lf 4630814725)) (node (lf 7315234853) (lf 864791195288076342) (lf 7315234853) (lf 7315234853)) (node (lf 61028197523471) (lf 140754333909014) (lf 61028197523471) (lf 61028197523471)) (node (lf 1958118) (lf 9076861010750892507148) (lf 1958118) (lf 1958118))) (node (node (lf 43433863536647) (lf 105563317338136) (lf 43433863536647) (lf 43433863536647)) (node (lf 9002857884217955877012) (lf 100060793061422) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116164807) (lf 891820488761327684) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224719085) (lf 1044953870738718740) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118207768879251) (lf 11543101484) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548459) (lf 105560633098304) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 1108016360619688046) (lf 6375989279) (lf 6375989279)) (node (lf 3260711) (lf 1107986671322202144) (lf 3260711) (lf 3260711))) (node (node (lf 53330676293663) (lf 15033172046) (lf 53330676293663) (lf 53330676293663)) (node (lf 42336097181701) (lf 1130511268005314572) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798631) (lf 1098968476816801800) (lf 7986798631) (lf 7986798631)) (node (lf 3195235) (lf 1098997067475222566) (lf 3195235) (lf 3195235)))) (node (node (node (lf 2617434119) (lf 9664266256) (lf 9076870068527682142312) (lf 2617434119)) (node (lf 7449468967) (lf 1135019267558703180) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 135247849324571) (lf 14295916691) (lf 14295916691)) (node (lf 8389566549) (lf 140747018076174) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143082831885) (lf 92369177870360) (lf 18143082831885) (lf 18143082831885)) (node (lf 135802102669491) (lf 112155421147182) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008925627905638552) (lf 140754334285892) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304157438144) (lf 118757322391574) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 7896026205551489900690) (lf 13690830894) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362575917) (lf 117655261069390) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 747675606019325960) (lf 17248821465) (lf 17248821465)) (node (lf 3522875) (lf 130856380121120) (lf 3522875) (lf 3522875))) (node (node (lf 10773348927598900822020) (lf 864783498035593246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768159698950) (lf 738675560569667598) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 118760409694216) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3252619) (lf 1108004267937939512) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740205143287027277828) (lf 92368640999440) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1369155863667114000) (lf 94565516558380) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 117112149942421) (lf 1098968479434702884) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 1153030365788028942) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 7896071238244798824472) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813337) (lf 819754093060210740) (lf 31339772813337) (lf 31339772813337)) (node (lf 1810587) (lf 138004280311912) (lf 1810587) (lf 1810587)) (node (lf 3457291) (lf 972885281718435862) (lf 3457291) (lf 3457291))) (node (node (lf 101715094462613) (lf 105565330604086) (lf 101715094462613) (lf 101715094462613)) (node (lf 4228309039) (lf 137999715434504) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 1071938082556772360) (lf 1990891) (lf 1990891)) (node (lf 3342663) (lf 972868789983297572) (lf 3342663) (lf 3342663))) (node (node (lf 10847144907794593103878) (lf 7527136360068471586846) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5302214667) (lf 1130485979774369812) (lf 5302214667) (lf 5302214667)) (node (lf 62129722712141) (lf 17181638664) (lf 62129722712141) (lf 62129722712141)) (node (lf 3383707) (lf 1098997069488488516) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 9076843027138708570180) (lf 155653)) (node (lf 127005875298439) (lf 1008893184392675358) (lf 127005875298439) (lf 127005875298439)) (node (lf 1679437) (lf 1130511268542185492) (lf 1679437) (lf 1679437)) (node (lf 68726792233005) (lf 1071986461069115400) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11476770955) (lf 774698308261478416) (lf 11476770955) (lf 11476770955)) (node (lf 12148170899) (lf 810742498443296812) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 891803996086911014) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 1108004265119367182) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 11275583518) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 9298023803242437673012) (lf 35737953542169) (lf 35737953542169)) (node (lf 1728715) (lf 138005085618292) (lf 1728715) (lf 1728715)) (node (lf 3260685) (lf 972886381230080022) (lf 3260685) (lf 3260685))) (node (node (lf 118757524684948) (lf 117659958689846) (lf 118757524684948) (lf 118757524684948)) (node (lf 516127) (lf 138001863180296) (lf 516127) (lf 516127)) (node (lf 7852597349) (lf 747680004065902600) (lf 7852597349) (lf 7852597349)) (node (lf 3391821) (lf 8707745998485074772004) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 917571) (lf 9076843028238220197958) (lf 7158066364012550996100)) (node (lf 1400875) (lf 105564391079982) (lf 1400875) (lf 1400875)) (node (lf 13758931085) (lf 1130511268676403222) (lf 13758931085) (lf 13758931085)) (node (lf 7584210991) (lf 972867688861040652) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552835717) (lf 79172353982480) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573461) (lf 8265096202707324796972) (lf 134702322573461) (lf 134702322573461)) (node (lf 12618104422856248672278) (lf 1130512370469748792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105719864) (lf 1107966880112705556) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 30238247673875) (lf 12080971828) (lf 30238247673875) (lf 30238247673875)) (node (lf 833265998702641304) (lf 1135007169977581622) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14832804045) (lf 1130534364192292972) (lf 14832804045) (lf 14832804045)) (node (lf 3211553) (lf 118758261948448) (lf 3211553) (lf 3211553))) (node (node (lf 105014031999119) (lf 15033172040) (lf 105014031999119) (lf 105014031999119)) (node (lf 140750441906360) (lf 17181925384) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443547813) (lf 129749620097032) (lf 16443547813) (lf 16443547813)) (node (lf 3391835) (lf 972885282792177702) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221666949) (lf 6715299469142098378768) (lf 1099008065946943596) (lf 13221666949)) (node (lf 130303739125901) (lf 100066833334326) (lf 130303739125901) (lf 130303739125901)) (node (lf 12322920488879339913230) (lf 108862053597216) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584194665) (lf 972859992413749262) (lf 7584194665) (lf 7584194665))) (node (node (lf 81605370723245044590043142) (lf 123155503644696) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 65424767508519) (lf 105557948629038) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798002144061571270) (lf 1044942876092203076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640652382) (lf 8707908119275567382548) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 118207768879239) (lf 112161729380396) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564827) (lf 112157702848584) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 140753864188020) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 1062957271447273504) (lf 3211569) (lf 3211569))) (node (node (lf 10625756950164884619280) (lf 14227996756) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377247941) (lf 1130531059214909452) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257831) (lf 1062940778772611080) (lf 15638257831) (lf 15638257831)) (node (lf 3309929) (lf 1153052357631524902) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13355835527) (lf 9664593936) (lf 9076870070726705397868) (lf 13355835527)) (node (lf 7583686701) (lf 1008922876038611028) (lf 7583686701) (lf 7583686701)) (node (lf 64327135158341) (lf 747687708499165220) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664576181) (lf 7231871352502177021966) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 18143082815497) (lf 83567715926040) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669479) (lf 117653516173358) (lf 135802102669479) (lf 135802102669479)) (node (lf 761939) (lf 1062958374113345606) (lf 761939) (lf 761939)) (node (lf 3350935) (lf 140747554947094) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768341) (lf 917550) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559221) (lf 1135024762163953750) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1098956382188716040) (lf 843843) (lf 843843)) (node (lf 3522881) (lf 1071984262045827104) (lf 3522881) (lf 3522881))) (node (node (lf 125906229469349) (lf 774706002158518302) (lf 125906229469349) (lf 125906229469349)) (node (lf 1035945575395639430) (lf 1130511268139532302) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638249640) (lf 118760543928328) (lf 15638249640) (lf 15638249640)) (node (lf 3473785) (lf 1153055657374416952) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11544059948) (lf 9076870048736472842308) (lf 77978150488493595035746308)) (node (lf 8486322021408760414342) (lf 9298113863140357341214) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12249052438445024641036) (lf 1044920335634071572) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 139104127590573) (lf 1099009158747635720) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624500363) (lf 79172353769488) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 9297978762848117375020) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 1130531060959739942) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805928259766) (lf 9076861011850404134926) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 117110136283283) (lf 100066161770526) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115288719541) (lf 1135006070465953844) (lf 106115288719541) (lf 106115288719541)) (node (lf 1663131) (lf 17181925592) (lf 1663131) (lf 1663131)) (node (lf 3260687) (lf 1044953870872936470) (lf 3260687) (lf 3260687))) (node (node (lf 118759605084308) (lf 12885491776) (lf 118759605084308) (lf 118759605084308)) (node (lf 105565935550622) (lf 16846094344) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693605) (lf 1044917583901540360) (lf 7315693605) (lf 7315693605)) (node (lf 3359055) (lf 8781541981979301953572) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 94568939110444) (lf 9076861042636729712710) (lf 2483101701)) (node (lf 15771984011) (lf 117659019165742) (lf 15771984011) (lf 15771984011)) (node (lf 121509793800333) (lf 1130531059885998102) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449927727) (lf 1153030365653811212) (lf 7449927727) (lf 7449927727))) (node (node (lf 918828891648401546) (lf 9298113855443775946768) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025301) (lf 9298167914032467279916) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 1062950677531951160) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 8707610881700160389140) (lf 2056427) (lf 2056427))) (node (node (lf 30238650327059) (lf 13691584588) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 8265105215404137693238) (lf 499763) (lf 499763)) (node (lf 6510338127) (lf 1108015261108060268) (lf 6510338127) (lf 6510338127)) (node (lf 3227941) (lf 882796790993436704) (lf 3227941) (lf 3227941))) (node (node (lf 999903581552459918) (lf 116561923440716) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 680003) (lf 698140415009931276) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 17180131336) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 972886382303821862) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 86871082516496) (lf 1108016364713328750) (lf 1006706695)) (node (lf 1062952877763674276) (lf 112161460944968) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15034056848) (lf 127553751547936) (lf 15034056848) (lf 15034056848)) (node (lf 16577896691) (lf 747675606019473422) (lf 16577896691) (lf 16577896691))) (node (node (lf 711647915559436422) (lf 7084261376612771282968) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633159703) (lf 963875879145439278) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 1071964473856475204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720439936224313406) (lf 1153051256911921172) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 118209782145171) (lf 123156845821996) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056371) (lf 138546787516488) (lf 2056371) (lf 2056371)) (node (lf 193520556818464) (lf 76967961526280) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359031) (lf 118760543928352) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 138552827412566) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 1098963530625744908) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781959) (lf 882806686598234120) (lf 16577781959) (lf 16577781959)) (node (lf 3162479) (lf 1153029269094957112) (lf 3162479) (lf 3162479)))) (node (node (node (lf 891803995751956615) (lf 7084261372214724771856) (lf 1153056760509939822) (lf 891803995751956615)) (node (lf 4362444817) (lf 138549740404848) (lf 4362444817) (lf 4362444817)) (node (lf 12544308438262509879364) (lf 1130512369127571492) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664330421) (lf 972878684111699982) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 9731956877) (lf 6715425574329711493144) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 963886874261880878) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778315) (lf 1098987171132375110) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 7231871356900223533078) (lf 3547567) (lf 3547567))) (node (node (lf 31338296188951) (lf 112162266251316) (lf 31338296188951) (lf 31338296188951)) (node (lf 16980091061) (lf 137998238859272) (lf 16980091061) (lf 16980091061)) (node (lf 1990885) (lf 738671705165299720) (lf 1990885) (lf 1990885)) (node (lf 3227973) (lf 1108015258624950304) (lf 3227973) (lf 3227973))) (node (node (lf 6641602578041397330052) (lf 819741997224280094) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 1130531059349127182) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1107994367903711240) (lf 16040960235) (lf 16040960235)) (node (lf 3219847) (lf 8707755023276515573828) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335429) (lf 12885450816) (lf 1044953874094161990) (lf 1335429)) (node (lf 128105521160359) (lf 94569274654764) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980293) (lf 1130534358286712852) (lf 13758980293) (lf 13758980293)) (node (lf 1135037413930598572) (lf 140753998102536) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 81000834017446539126980612) (lf 7084369458605781860368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 864785693971841068) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 1130537658029604902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1112522164304265398) (lf 6789077440436839301140) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 117110136283269) (lf 10603839518) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115288719513) (lf 954862084565925940) (lf 106115288719513) (lf 106115288719513)) (node (lf 6510321741) (lf 1130534363923857512) (lf 6510321741) (lf 6510321741)) (node (lf 3277079) (lf 140751985098774) (lf 3277079) (lf 3277079))) (node (node (lf 1302683) (lf 117660629778496) (lf 1302683) (lf 1302683)) (node (lf 11806208975238779568160) (lf 138004547862536) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906709733) (lf 140747554865160) (lf 15906709733) (lf 15906709733)) (node (lf 3375445) (lf 1062968270321975332) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630618117) (lf 107213927071788) (lf 1153055658313941062) (lf 4630618117)) (node (lf 59926403964965) (lf 98967321378868) (lf 59926403964965) (lf 59926403964965)) (node (lf 43435743043599) (lf 1130537656955863062) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040935654) (lf 140751985016844) (lf 16040935654) (lf 16040935654))) (node (node (lf 25840603766799) (lf 10200924184) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 963869282075574318) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 1107986671322202139) (lf 135804250415303) (lf 135804250415303)) (node (lf 1711436585662906428) (lf 972886381095862292) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 84023517546404981246148614) (lf 15033761888) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11584834534455200006170) (lf 918839882334961728) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 778327) (lf 1099009161364930670) (lf 778327) (lf 778327)) (node (lf 3162407) (lf 1107976775717404704) (lf 3162407) (lf 3162407))) (node (node (lf 53328528793625) (lf 138552156323916) (lf 53328528793625) (lf 53328528793625)) (node (lf 1728707) (lf 828747552983023628) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 118758261948424) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 1153030367398641702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543626759) (lf 98965710602256) (lf 140753998905462) (lf 1543626759)) (node (lf 1062952877763625100) (lf 11275206728) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 130852286480416) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 1071934784021987342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86871016292486) (lf 810740302104395800) (lf 86871016292486) (lf 86871016292486)) (node (lf 93696104730989123407757334) (lf 117653516124206) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709622509721) (lf 1107993270875504708) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 1153055654958497812) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118209782145159) (lf 12214255662) (lf 118209782145159) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 963882477960216652) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305049) (lf 666610811518697480) (lf 15101305049) (lf 15101305049)) (node (lf 3522871) (lf 140750776483872) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 92369580310558) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 140754333827084) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 1071957873766367240) (lf 1908841) (lf 1908841)) (node (lf 3441009) (lf 1044953873154637880) (lf 3441009) (lf 3441009)))) (node (node (node (lf 9740205138888510980100) (lf 774711504548495376) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369129474180087824) (lf 94563234857004) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 134704738771155) (lf 1062939682415673380) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135041812513849524) (lf 8781532962685419290638) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12013707411) (lf 819738700300075032) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 123152819290158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 140750777180230) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 1153012774138593302) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 123157382692916) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592303) (lf 10402136072) (lf 4362592303) (lf 4362592303)) (node (lf 1990887) (lf 118757188075528) (lf 1990887) (lf 1990887)) (node (lf 3211591) (lf 1108019656671526944) (lf 3211591) (lf 3211591))) (node (node (lf 8412526040113556504708) (lf 1134993975837835294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1107970730014720014) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 130856380121096) (lf 15772246187) (lf 15772246187)) (node (lf 3441021) (lf 1044953873959944260) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335431) (lf 639043) (lf 1108004268877463622) (lf 1335431)) (node (lf 127554691580068) (lf 1008900885806055468) (lf 127554691580068) (lf 127554691580068)) (node (lf 112713566560397) (lf 738675561106538518) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413527748780) (lf 738667307118886924) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112709673787531) (lf 864770298527350800) (lf 112709673787531) (lf 112709673787531)) (node (lf 101716973740181) (lf 918828889500385324) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 140754334040102) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 828743699054985236) (lf 7852597305) (lf 7852597305))) (node (node (lf 7822230218758660702340) (lf 10604118046) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973658265) (lf 7896071254737473241142) (lf 101716973658265) (lf 101716973658265)) (node (lf 8389369933) (lf 1130538761970434152) (lf 8389369933) (lf 8389369933)) (node (lf 3473695) (lf 9003074039953478221846) (lf 3473695) (lf 3473695))) (node (node (lf 18144022421519) (lf 13690830920) (lf 18144022421519) (lf 18144022421519)) (node (lf 1153027620231151800) (lf 138005084798984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443613413) (lf 107756703186952) (lf 16443613413) (lf 16443613413)) (node (lf 3408215) (lf 140751985213476) (lf 3408215) (lf 3408215)))) (node (node (node (lf 10000375941) (lf 117660831105096) (lf 1099005866923688040) (lf 10000375941)) (node (lf 7315234829) (lf 100066833006646) (lf 7315234829) (lf 7315234829)) (node (lf 12322920488879339946054) (lf 90170355646496) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16040935654) (lf 1153051256375050252) (lf 16040935654) (lf 16040935654))) (node (node (lf 43433863667727) (lf 10201137176) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424645268) (lf 954863182198259758) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 1130512371275055172) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 1062968269248233492) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87421443301511) (lf 98967589650476) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548443) (lf 9298113881832055013440) (lf 1548443) (lf 1548443)) (node (lf 778271) (lf 1130538762373087342) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 140749836845088) (lf 3309863) (lf 3309863))) (node (node (lf 35736342700049) (lf 917582) (lf 35736342700049) (lf 35736342700049)) (node (lf 97926090784102505085681668) (lf 891797947766325260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6912794663) (lf 140748494503944) (lf 6912794663) (lf 6912794663)) (node (lf 3309923) (lf 140751985229862) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764917767) (lf 9664315408) (lf 1153052362060709992) (lf 4764917767)) (node (lf 7449468943) (lf 116559507521614) (lf 7449468943) (lf 7449468943)) (node (lf 16309215443) (lf 135250333057056) (lf 16309215443) (lf 16309215443)) (node (lf 8389566517) (lf 6125057700878335901710) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 963862689435271192) (lf 1140973581) (lf 1140973581)) (node (lf 105015777091751) (lf 954875276826345518) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311374647448) (lf 118760544624710) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162371) (lf 1044917583901622294) (lf 3162371) (lf 3162371))) (node (node (lf 7896026202252887867526) (lf 639022) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389140541) (lf 123152819290190) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942040) (lf 882783596853706760) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 134154915053600) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044026257412) (lf 92369580523550) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 747682759824424974) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638249700) (lf 1062957271447273480) (lf 15638249700) (lf 15638249700)) (node (lf 3375481) (lf 140751985377336) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1006739467) (lf 92368641327120) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 810742495758942252) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 140754334023716) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896951) (lf 1044953870336065550) (lf 7986896951) (lf 7986896951))) (node (node (lf 7748434236364146507923) (lf 864774698855563288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 819754093462863924) (lf 3825655861) (lf 3825655861)) (node (lf 1827027) (lf 129756868862060) (lf 1827027) (lf 1827027)) (node (lf 3490059) (lf 8560172038198548529174) (lf 3490059) (lf 3490059))) (node (node (lf 119307280507029) (lf 12214403126) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309023) (lf 91269867290632) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 1107966880112607240) (lf 1925315) (lf 1925315)) (node (lf 3408201) (lf 8707610890496253411364) (lf 3408201) (lf 3408201))) (node (node (lf 10847144912192639614982) (lf 864777997390446622) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15772262603) (lf 85222083526676) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 1062977062656868360) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408255) (lf 1108004268743245892) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90119) (lf 819744752580083736) (lf 1153049061109858372) (lf 90119)) (node (lf 819747502366670982) (lf 86868935426078) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 42336231399437) (lf 891797948303196180) (lf 42336231399437) (lf 42336231399437)) (node (lf 110016382146554406048989228) (lf 1099008059235991560) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624254603) (lf 864770297587679248) (lf 13624254603) (lf 13624254603)) (node (lf 16308936883) (lf 819749695013699628) (lf 16308936883) (lf 16308936883)) (node (lf 119311307415701) (lf 1130512369261789222) (lf 119311307415701) (lf 119311307415701)) (node (lf 135805995245751) (lf 140751985033230) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10182981059645284720644) (lf 94568603549726) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362543157) (lf 98961281581108) (lf 4362543157) (lf 4362543157)) (node (lf 2056403) (lf 135254426697755) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 8560181045397803286550) (lf 3293453) (lf 3293453))) (node (node (lf 972878684850667668) (lf 123157516910646) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953575607) (lf 108862053597192) (lf 12953575607) (lf 12953575607)) (node (lf 7047258181) (lf 828744798566531080) (lf 7047258181) (lf 7047258181)) (node (lf 3440973) (lf 1153029267752779812) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1089541) (lf 1597552) (lf 1153049061244076102) (lf 1089541)) (node (lf 3154485291) (lf 11274879022) (lf 3154485291) (lf 3154485291)) (node (lf 14832738445) (lf 891797948437413910) (lf 14832738445) (lf 14832738445)) (node (lf 62129856700463) (lf 972878683977482252) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 774698310208405636) (lf 954842291477528592) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447573) (lf 954857686519414828) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 138003206307896) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 206715971502136) (lf 140747420729364) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 30238650343447) (lf 12215189558) (lf 30238650343447) (lf 30238650343447)) (node (lf 864792845495894168) (lf 918834387058524214) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 16980353237) (lf 1099008061853302892) (lf 16980353237) (lf 16980353237)) (node (lf 3277089) (lf 1062939679260966944) (lf 3277089) (lf 3277089))) (node (node (lf 855771350710796430) (lf 917576) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 565315) (lf 698136016963354636) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 130849265942536) (lf 15369543845) (lf 15369543845)) (node (lf 3440987) (lf 8707745999584586399782) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221798021) (lf 7084234350616960499728) (lf 1108015265201700972) (lf 13221798021)) (node (lf 130303739076749) (lf 918839888374759488) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101173905) (lf 138001997414432) (lf 15101173905) (lf 15101173905)) (node (lf 1657386792662171752) (lf 8707538820807587446798) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 87420906365067) (lf 10201464856) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508503) (lf 918839882200645678) (lf 65424767508503) (lf 65424767508503)) (node (lf 8191327264458147414166) (lf 1130531062973005892) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014640652350) (lf 8781695095570539806740) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 118209782161559) (lf 11543363628) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056383) (lf 7516831816) (lf 2056383) (lf 2056383)) (node (lf 193520556818524) (lf 140754334679156) (lf 193520556818524) (lf 193520556818524)) (node (lf 3244337) (lf 1071964470836232224) (lf 3244337) (lf 3244337))) (node (node (lf 87046201075363972919787536) (lf 138552693194836) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111747289221) (lf 1062934733606715404) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577847527) (lf 1071947978161569800) (lf 16577847527) (lf 16577847527)) (node (lf 3342697) (lf 7305793459875714990136) (lf 3342697) (lf 3342697)))) (node (node (node (lf 11208417415) (lf 138548129792016) (lf 1153052362329145452) (lf 11208417415)) (node (lf 4362461201) (lf 1135023665605214292) (lf 4362461201) (lf 4362461201)) (node (lf 46734814781461) (lf 828752501791981604) (lf 46734814781461) (lf 46734814781461)) (node (lf 134706483601589) (lf 972868788506902542) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1140957193) (lf 83568118579224) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669463) (lf 123151745400878) (lf 135802102669463) (lf 135802102669463)) (node (lf 761931) (lf 1130533262130511942) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 7231862349700968775702) (lf 3449251) (lf 3449251))) (node (node (lf 13745439023113) (lf 16912449582) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559213) (lf 85221546491912) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 140747017928712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3547567) (lf 1108013059601661984) (lf 3547567) (lf 3547567))) (node (node (lf 125905424130181) (lf 7895981169550786134046) (lf 125905424130181) (lf 125905424130181)) (node (lf 1035945575395639430) (lf 891797947900542990) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638233256) (lf 1062958370958917640) (lf 15638233256) (lf 15638233256)) (node (lf 3506553) (lf 1153056756886061112) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1106053) (lf 13087637548) (lf 1153052359644790852) (lf 1106053)) (node (lf 1035927981061849222) (lf 963857189192777758) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124496039062568972) (lf 1130531059751780372) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 130307497500845) (lf 1108016358136594440) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 7453250302387237781643) (lf 810727102998806544) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638579237) (lf 7822284272944942678060) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 1062940781927301158) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805928128694) (lf 9076870019049658892302) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 99516071190661) (lf 105563719991326) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974313) (lf 918833287546896436) (lf 101717107974313) (lf 101717107974313)) (node (lf 9224371956932425629850) (lf 1062977065811017832) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195157) (lf 1062968269382451222) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 112163071557696) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 127553751547912) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 1062931982679457800) (lf 7852564549) (lf 7852564549)) (node (lf 3408207) (lf 9002902910864219226148) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630585349) (lf 107213926809644) (lf 1153051260267364422) (lf 4630585349)) (node (lf 1053936882281627786) (lf 123156577386542) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 1062934734277804054) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449731119) (lf 1044953870201847820) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891447050372) (lf 86871619387416) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915996881045) (lf 1135001672419770412) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 1071957876786708536) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 972878684514353172) (lf 2072701) (lf 2072701))) (node (node (lf 47832446984211) (lf 1376334) (lf 47832446984211) (lf 47832446984211)) (node (lf 499739) (lf 963870383332311094) (lf 499739) (lf 499739)) (node (lf 794719) (lf 1130538762238869612) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 118758396182560) (lf 3260709) (lf 3260709))) (node (node (lf 8191210140077751713934) (lf 117661435084876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 85221546655756) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 747687700647411720) (lf 7047274567) (lf 7047274567)) (node (lf 3375457) (lf 8560181054193896308774) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1543577607) (lf 11275468816) (lf 140753462034542) (lf 1543577607)) (node (lf 1062944631225090188) (lf 11274928200) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1835152) (lf 138004279394336) (lf 1835152) (lf 1835152)) (node (lf 16443662547) (lf 882783596853854222) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174434898054) (lf 711652309242986520) (lf 79174434898054) (lf 79174434898054)) (node (lf 93696104730989123407855654) (lf 105560632983598) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1130534361507938372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224555201) (lf 9003083046053221351444) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 100615985488007) (lf 11543642156) (lf 100615985488007) (lf 100615985488007)) (node (lf 1400987) (lf 112157702864972) (lf 1400987) (lf 1400987)) (node (lf 193520556802080) (lf 118756651139080) (lf 193520556802080) (lf 193520556802080)) (node (lf 3408183) (lf 1044943972181000224) (lf 3408183) (lf 3408183))) (node (node (lf 1368227) (lf 15033303136) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 1130537656284774412) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781927) (lf 891813885987192840) (lf 16577781927) (lf 16577781927)) (node (lf 3244399) (lf 972886383511781432) (lf 3244399) (lf 3244399)))) (node (node (node (lf 40133852209157) (lf 711647910793822224) (lf 1153056760912593012) (lf 40133852209157)) (node (lf 7583834157) (lf 810742494416715820) (lf 7583834157) (lf 7583834157)) (node (lf 12544200348022960848916) (lf 118758262923300) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 134705544077493) (lf 972885281181564942) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 9731948684) (lf 7084360455804573614104) (lf 9731948684) (lf 9731948684)) (node (lf 9076653869361651925142) (lf 116555749425198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 680011) (lf 1130537660177088582) (lf 680011) (lf 680011)) (node (lf 3383707) (lf 7305658333195195957270) (lf 3383707) (lf 3383707))) (node (node (lf 31337759301641) (lf 12080234548) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091053) (lf 85222083428360) (lf 16980091053) (lf 16980091053)) (node (lf 1876163) (lf 747678904554258440) (lf 1876163) (lf 1876163)) (node (lf 3293509) (lf 140753326932000) (lf 3293509) (lf 3293509))) (node (node (lf 8412526040113757855906) (lf 86866653462558) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 1062934733740933134) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 140750776483848) (lf 15906726091) (lf 15906726091)) (node (lf 3375485) (lf 8781541999571487998020) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597573) (lf 589891) (lf 1062968272603676742) (lf 1597573)) (node (lf 128105521160357) (lf 864785697729937452) (lf 128105521160357) (lf 128105521160357)) (node (lf 15906480331) (lf 1130538756333289492) (lf 15906480331) (lf 15906480331)) (node (lf 1067481769849749676) (lf 639588115048153100) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887797121270329483274) (lf 819734301850910736) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 93091568025198314593337380) (lf 94565516771372) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9002984002601856041108) (lf 1107976778201088038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986913385) (lf 972859992816402452) (lf 7986913385) (lf 7986913385))) (node (node (lf 810731505810817156) (lf 116558836432926) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107875993) (lf 963869283820683316) (lf 101717107875993) (lf 101717107875993)) (node (lf 8389402717) (lf 1099005862830047336) (lf 8389402717) (lf 8389402717)) (node (lf 3490073) (lf 8781695096670051434518) (lf 3490073) (lf 3490073))) (node (node (lf 1269907) (lf 123158187999296) (lf 1269907) (lf 1269907)) (node (lf 141300197744825) (lf 130852286480392) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443580645) (lf 90162369658888) (lf 16443580645) (lf 16443580645)) (node (lf 3391829) (lf 1071975469576732708) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 13087146030) (lf 1153056757825585222) (lf 2483200005)) (node (lf 4094009381) (lf 954862088324022324) (lf 4094009381) (lf 4094009381)) (node (lf 61029271330887) (lf 1130538756467507222) (lf 61029271330887) (lf 61029271330887)) (node (lf 16040935654) (lf 8707908114877520871436) (lf 16040935654) (lf 16040935654))) (node (node (lf 43432789811215) (lf 98966247473176) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759956) (lf 98963563118638) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 1130538758749208632) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436585126035516) (lf 8707754996888236507156) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 87421443301523) (lf 1376368) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 7896125303430559924288) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 1130537662861443182) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 140748628738080) (lf 3211559) (lf 3211559))) (node (node (lf 35736342749201) (lf 14227767374) (lf 35736342749201) (lf 35736342749201)) (node (lf 1613893) (lf 1130504670935449612) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 1062939679260966920) (lf 7449927719) (lf 7449927719)) (node (lf 3539297) (lf 1062968270456193062) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617368583) (lf 100065222246416) (lf 9076861061328427384936) (lf 2617368583)) (node (lf 3154468903) (lf 963882481718313036) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 138004682096672) (lf 14430150867) (lf 14430150867)) (node (lf 2007157) (lf 1098956382188863502) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 819747501359153176) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 7516782638) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622493337) (lf 1130538759554515012) (lf 123709622493337) (lf 123709622493337)) (node (lf 141304157438144) (lf 1153056754470141972) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 6715326495144419672198) (lf 12885426222) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548349) (lf 1135019264605814860) (lf 1548349) (lf 1548349)) (node (lf 141302345474265) (lf 78067473170440) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391803) (lf 127557845188640) (lf 3391803) (lf 3391803))) (node (node (lf 10773132750418740527108) (lf 810740302507048990) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 698139315632504846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161895) (lf 1107986671322202120) (lf 7584161895) (lf 7584161895)) (node (lf 3457393) (lf 1071975470918910008) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9740205143286557491204) (lf 92368640786448) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369155862459154448) (lf 954857684640055340) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 119311307530389) (lf 1071946881670430756) (lf 119311307530389) (lf 119311307530389)) (node (lf 1103514964915290292) (lf 972886380693209102) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 864774696171208728) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 138546787516462) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 140754334302278) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 8781478923887937257494) (lf 3293449) (lf 3293449))) (node (node (lf 31338296188937) (lf 12080513076) (lf 31338296188937) (lf 31338296188937)) (node (lf 4362592287) (lf 16844587016) (lf 4362592287) (lf 4362592287)) (node (lf 1892547) (lf 1044916484389896200) (lf 1892547) (lf 1892547)) (node (lf 3227975) (lf 140753863868448) (lf 3227975) (lf 3227975))) (node (node (lf 1368103) (lf 7084360459103108497438) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 140754333843470) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 134154915053576) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506557) (lf 1062968272469459012) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 14362001475) (lf 140751985492038) (lf 1597575)) (node (lf 1044936279962468516) (lf 94569275195436) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871693) (lf 1130494776001740822) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 118756651302924) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743109) (lf 8265006115321614434320) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025331) (lf 9298077842039919706156) (lf 134702591025331) (lf 134702591025331)) (node (lf 47834326425623) (lf 882806692436803640) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716105818216) (lf 118757188173844) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 954862087049461892) (lf 138549069316126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288604825) (lf 864791191529979958) (lf 106115288604825) (lf 106115288604825)) (node (lf 15101305045) (lf 140753058881640) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 9076861016248450646038) (lf 3490079) (lf 3490079))) (node (node (lf 86441664369572614550798358) (lf 639048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1153027620231151800) (lf 135250333057032) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906676933) (lf 108856349032456) (lf 15906676933) (lf 15906676933)) (node (lf 3424599) (lf 9076861023945032040484) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 1108013066178445416) (lf 11074117765)) (node (lf 59926403915789) (lf 100066833055798) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423038629232654) (lf 91269867290656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 62129856946281) (lf 1153052355886694412) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81604190059559036492267526) (lf 112160387203096) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1499191) (lf 963870381587218478) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 118760410406980) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 1071975468502990868) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100615985504407) (lf 100067101294636) (lf 100615985504407) (lf 100615985504407)) (node (lf 2056381) (lf 963875880890449984) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 140753461534830) (lf 15101321431) (lf 15101321431)) (node (lf 3326247) (lf 891820483057057824) (lf 3326247) (lf 3326247))) (node (node (lf 53328528744465) (lf 16912449614) (lf 53328528744465) (lf 53328528744465)) (node (lf 97926681079912863791333380) (lf 1130512367516958732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040927463) (lf 882796790993436680) (lf 16040927463) (lf 16040927463)) (node (lf 3342691) (lf 9003074048749571244070) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4765048839) (lf 116557896908816) (lf 1153055660595642472) (lf 4765048839)) (node (lf 61026049777679) (lf 123156577386574) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 138005219033120) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 7231862345302922264590) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143082831881) (lf 92369178198040) (lf 18143082831881) (lf 18143082831881)) (node (lf 105015777091735) (lf 112157702848558) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159866687640) (lf 138003206422598) (lf 123159866687640) (lf 123159866687640)) (node (lf 3187075) (lf 1062931982679539734) (lf 3187075) (lf 3187075))) (node (node (lf 7896026205551489900678) (lf 14227767342) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094074925) (lf 138546787516494) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 118756785373192) (lf 843877) (lf 843877)) (node (lf 3375425) (lf 135254426697760) (lf 3375425) (lf 3375425))) (node (node (lf 99517413531813) (lf 92369580572702) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121538) (lf 828747553117241358) (lf 126458200121538) (lf 126458200121538)) (node (lf 128108541542568) (lf 1071964470836232200) (lf 128108541542568) (lf 128108541542568)) (node (lf 3408249) (lf 8781695115361749106744) (lf 3408249) (lf 3408249)))) (node (node (node (lf 2885804043) (lf 774698303832293392) (lf 2885804043) (lf 2885804043)) (node (lf 3691421747) (lf 7527082324569524437036) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237829) (lf 1130504672680280102) (lf 121510599237829) (lf 121510599237829)) (node (lf 974935) (lf 1062968268845580302) (lf 974935) (lf 974935))) (node (node (lf 1220629) (lf 9298023787849274884120) (lf 1220629) (lf 1220629)) (node (lf 35737953558553) (lf 819754095744565300) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827019) (lf 138004548747372) (lf 1827019) (lf 1827019)) (node (lf 3178765) (lf 8707745990788493377558) (lf 3178765) (lf 3178765))) (node (node (lf 119309428007063) (lf 112162400469046) (lf 119309428007063) (lf 119309428007063)) (node (lf 516151) (lf 137999849668616) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 140747420631048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424585) (lf 1153012775078117412) (lf 3424585) (lf 3424585))) (node (node (lf 88859811120685952352403462) (lf 86868935376926) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758980235) (lf 738675560972320788) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 1071984262045827080) (lf 68727060930637) (lf 68727060930637)) (node (lf 3441023) (lf 140751985475652) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p32267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d230cc61d0ad6186259ec65d0cbe2cf28d0c5a703e93a0e23d850e9cdb193433942e18b4619ca0d6c33d066e15040d642db85c20b6c1aa420f8716083a719ce331cd938be07981589c4f38bc7134e339cfa1a7474147c78eba1f1a717ce330d3a38ba0ecc1c9006608fc0ec519f810602aa8cec0f301060092349c6a90da91a3e34785750d25466e30886d0a1570654855850ea333073c8cbc5cf041d464e1a1824c8d831b048c9475b900a0cd43b3875aa32b0b443ff87518fc61d428c9c8c50362246a8c8c68d0d160ba4263518f85ce131a8c6d18d037a06dc457518d917606c4487518b810602a28c4c1990151461e0e8822900491fee02987faa30b16fc3195183858a07f28c0c01d0afd45fe2de917d87520f5a828c3af079a00442014fdba0a21a747ed517b8b9218ca8bcc3a900be0f626f5c05100be37aa8bbc28306a945d60bf8158a2e71a647ea5171867a0d3c125516f839e172c2bf4faf80a2014c7d7516d839605ac166807322d707f48b4c63b0de1459e07d84af08c122b619e850e912705c441f4891915a224c32d8890915b197432f88aca2cb01d4395c72b22c71fb437947478fb61d1a8b0c5db03f618ec3e047438fd61d0a3fdc3a907ae1fe603a87730fd61bc23cac7f90ff61e528afc01b004203328aec7f50f331f8c3cc515b8afe1aac329850ea2b344b443251578b7e177a871c30306162c6a0eec1c921c607723f0c7f50d461b9e37387e0a2ab0e9c1df51538e5245463f58772a29f24240da88b4a29b0b1451e514b839207628a4c98d122206cc45e4e9582e205ac0bb8e94a28f31346068171171d45168a28b7102ca2dba8a2c17102d62fe28a1c5bf0bb944fe355913ea2831c0c396513f8c9e143a89ec2910b1200dc0ed513b8cda1afa058c0f3023102b605680110161426e1c5909aa27306441be8127033d44de0c88381017a068289ac6690cc615fa899c3630c0a1ada209c7b30f6a1d8a0d5c1950355103e20784e7082544c62898546a25f1294872871aa25b231c0d8891c8d8306fc0dc88ae874b14a436041218d521afc360864d0b3a15fa08dc11b002604821d1c3a5066e0e8a371c0450795008e22f80230036132426385cd07c51b8600686e30dc144ae2f9840287cf01a41f351298a961b2c893d07f0f5d0f9e1d884c30b9a0f9a892c599079117862cd82130bc108360e782e3042a0832891c58903b1443e1d8910e87cb12d41f2448b88f2122c287469185d21a42890c5970bbd447e14182eca23b03cc0ae4e859d0a39f434d8e6c87c30ec41f0511b875e07340238024a233115c287470f8fda1c3a3e6c7eb0f992fce5f98bf10a1d445e88987c2a22b169c02383cc8edf1eb43b751138fda1caa348c64d0d210f8625b83e0a223170c882510f896e0f92886c0f32217010c158811c8e6712d434846e58dca1cca047c199011d442604580cca20f0ec41f0510587620f8a880c3b122011c860f080248ddb1c842a586ed0f6d43f601081608e3343f438c4791887e1c76374871c8e3f1c7c3c851038bda18ca880c5d107c543fe0e7820ea1fb1fec3d750fb8216044401250f98af619ca87bc525092543d61d883e6a1e70ec42e883e6a1e3073c2e8820e8edb1db4381c7db0e051e363fd878c8e231f4438847cb8fb61f2a877c64d0ce143b635486c0a1d71fb43b550e98ba208323cdc7fb0f351ba637487908e831fcc3a050e78fe21ec23d1c7b50f454396373879e8ea71e8c3da8752a1c71dbc3d68730a1c314a421850df8ed61fb43e146ef832a066406646eb888e1bac3778959166709ac42d46ef914a2d1c56b80b90a720e0c31786cb0ff2200437786e90fde1e4422184e721be099c59950df8d9e2d3486e8b0b20f2295286ec65d06c21ad286dc5c721a61a3286cc5c10bb9435e2cb86730aea177286ac5690d19179e7ab869d1e7117962f285690bcd434e2ba857b0c6543462b4856b0c65433e29c9090a19b171c34647d38ff21fec3e947d78dd21f5a865c6c9219341fc3f750c78a72188c36250c586ce0e6a861c36721830c7c1cd50bf863641da85ec32d05a142ee4c689a704e6216a85cc1d103a60d52839c39520e61b2a85bc6991e7142d61ff850ea1671aa41b786110d8542c634b8f56a15f061414e818a8e9b1bbc3a682d08ec31d841ca50ad83be0dac12550ab81f606aa3a5c7f30e9542a61d983b50a1d429e22a84a4a14b02940f482528ec31fc43b050a386d60942850c27f05a1427e18b818aa13b044c0c6509b832a04fc0d550998b2e177284bc5a3079d228e394863b8fd61cd231cc6390ae618ea44bc62f15ad1ee6069826b15a1034e05b908481a3034400c80d28dd71bac4d347658dda1d92375c55b088e1bac42d82730f7121be31286810d8d212631185390d021b123dcc26b15891b7e36f87b90acd1c7e3ec88008dd70dc41c48397070e425c45288a310de225c444853b0c46064405e86cb10061bac38f81a30246049c0c58848a12f269c1358958a12b1894849c53d0d95424631186caa11f03cc012508d832a06b2845c45709291fc63f987f0a1131d7c843c7fb0e31421629d81910c460e1436581a12107200c840c7b50e3d41fe3fd87f8a0fb0ce4176507b89ce110a83cc31920ef0d941cd507586d60932839c7f90ff61d7a2a7c52d0a9515362a784e30a9941c62fb834f0a1d) (ReplayFast.packedGroup 6 0x162c03e8035047a02543b69154a47b0674062523b8a461af216cc2d902b948e628f84928f5b17b43d65237857e057291ac58f243948ce0fe91c107b148c609583d8a45f161c233522d866e0bd2891c259224548ae1c481a6a45317048f951d78b82475a90fc55f22a947168e283d8a42715040d45203891e425a047c3ff011d47d66358c6d0a1d479e8da858700721f0c875921ca39f015c90951c38b6207ea8dac5870bb546ce8e0917ea32316542ee50e9a1d244da8b9c59f0799434e868914288d3434c234516d8a82423289dc5bf2205448e06091b303f543a63bd873f03f541c62e5820a8fe7170c87a47eda152487a3f5c5cf23211f8e027916c88cf16c423347d98b06480a3e8c5b5239d1f2635690708bcf179c7ae47bf875e48a23dec18123851ed602692128f6701448e847ad875e46d23d5c05f23cd16e61d485b88f53017c87447a58d2e45ca3c9c1c92245057e0bb815e8ecf1aa489d41a1832206820ebc1c903ad076e0e481da877b0e9c1de43c3874e0f0a0d1c1910345067e0c8819e83ff072c0ff41f9839607e21ecc3a907b107ee0e581fa87b70ea41ed47558ece1d523a4c7b50e9102063da80808f171ed43d947898f6a1e4a3aec7b50f151c5e3da87168df31d7437c47798f5a1de2383c7ad0e0d1b763ec86dc8f0b1f643c447818fb21e023bfc7e30efd17ae3f985ea8dfb1fcc37e46fb8fe61bea3acc7f30f091c9e3e8872685031fb414047018fda1c02006c7eb001917ae3e485ea8acf1efc2b347578f7a159a278c7a909e11d263d584f08dfb1e9427843358eb20cd237dc75706690a063a4828081031bf404046dd8df60202006c6dd001946f635d859d2379474e2e483dea34301648fa517f80be474a15ec3b10579083e0e7820ea2cf07348d041d98b1a07621dac3b522cd44de02f917ea2570ecc89543a58d520e92892c53b226d1b8e1d786e287c301a41f0510f875e449232ac069221d17862e285e081fb065c07e422f8d5619520e8c1d1045d082e0e7820a8413073c10444038766100a0fac1cd03e907ce0e681f283df07340f741f1839a07c2103c1cf040d0f2e1d783ca87a30ebc1e845f78d5a17da35fc6a90d7d1af635486bc8517074c1454461876a11820d4c195035106be0ca81ae834f06540d346c38d521b0a1e6c3af07990f261d783c8841b019c10650f180d643c288ac3af222942ce29490b2a45310941e652278d02215a8b0c32506ca0c9a894c4570989095609b8024849f093c19d8254814f045c01080a68ee71724882476b8bda184a216c59f08591cfe3ae873e85af0b5c1aa44698b8e1a2a233c1cb04b6190c8b043d78116033a1e0c52f22510efe01c83a90f861f043f687eb0ed61dcc1df83c107b20f5c23484670a661e7e1fb84f10f3e1292912c2c709422c82911c1cf05ca173c10451a58b9a46923cbc7f30f2d48861468104a43f44fc28780fb08c13a0e03590f2891b1234741521d874e0f020fec1cb03f9486e173868ea39f072c8fa825f239d48662e39102a42f036403a519780ce073c1749196a3b716748ed51bf839646fa90ac487030213723d3c4f10f3f1e7c3f187a6a42716c48e852118b0e483e2d586430bb548360738074a3bf19342d191dea417173c34552098bde143a903c5ed0d76184a3e3c6f90f8e176a902c7c70df1480e32285daa40345a403951e5898247928f5c06923d546ae23b850e8fb7016c8d543e3876201ac1f147098fd61c223e7c7db0f9d46a6029816701e246a28ffc73504ed47f601080d4a3530b3425091a923a51d0e0e58742a3f7121426e51f98b324752099c0090265475624391d4a3a3072c8e851f78b2a01e28fac5b5087645f2874c2c323a51dde326868c8937073c8744497892e13d424d43cf875e0f3a385c0c10e161dda3a1c1fb04f21cd63a18734a3e7178c2b6868aa3e30e1c175833907351c4e3f58712885b0ebc21651ef855a122433b429d854e0a741aa407b839601ea8f6c5e90c0d04d60788134a3d7170c88751e98aee15e401251e787520b342dc91d3238347043bc442d808210bc1e6441d885a107428751e58976143a1f2c3b10b820f928f1c14703151eee3f687bb0acd47862cc85e2a3bf123c1568676a307072c028807b8b76460a03cc5ed0c2d000603c800100f547761d3802f078144760bd911ca3ab0ebc8ea44cd899a184a8edc64d0d7619c28b1d1630ed547660e585bb059a07f28ebc64d0d15475602283cea3a7072c2de81fc841b1714106516b839605bc161916b00f1474612c81faa39f1de48e081faa39b00f405851cb801e007c2d18485079d47263b9816f0fd61bc403b51c7890e04628e2d0eb0ee9470e24482ad023947063d6873c896712cc257850ea37f096c0fd51bd8c2a13362bd86708997132c27e84cca37701ac88051b989a646de22b84c8a36b19342d1857ea12f0ebc84b46f7859a46b22dcc5b909420f62179c7ad0ded0bc6178834105e544f60e4913ca35b072c8d651b38e721c2e3ed870aa363004c0078156a35f003c0ac51ad8b62016c0fe43df87620f7a8d5c1cb01e205a416181fd235304d439d87158fa21c5215ec06507c50ae615e8339057143a603590e8a34f05042a184c8a34b12d41ef51a38b32177233ccf3902bf05d474f415b82be006c0ad41ed839a00fc0f6467581e6045a30ec6790ada)) (q (ReplayFast.packedGroup 6 0x3f047f1902ca01312dc8794fe38ba219548234e8d943238241df8e3b00524a0c03a4d2d943238241df8e3b0052013c746904705e61f146968f9f0012415c83286431edb2864832800920ae16ac2ed91b50b0216148049069090a3b2e02383ce9d1b49d403b4d2f8f8e01d2696ce09077e38ec941800920ae1624704804f14320efc71d802900ea1bcc889926c9433002482b8f6d1e3e28647cf85891d1928667048f6d1e3e013c1df8e3b0012415c1f6902d208e0fbc8049253005234bc69685a7222a011c20a8421079e34ac2438ecb02ce01cc88386f10c7628627b6c00920ae38241f6902d07c2411a746c3bf1c7638249298029009e3a3493a80729d1b3824004905707de402482383ed205a0efc71d80291a5e34b437986f1222618ec0ed8a191d1a3db46958415220a15a42b990509edb108423f83c90dc6168c765829520d12866004905720ca01ac0328a189d1b3824004905707da441c8164a199f8228647464d2b896212b428743bf8012415c70483bf07da0fbc8169047201201042128741222a0f2c2c085690b463e7c23184870caa41a40168ecb1e3e0a540b380f10e5f1cbc0ed45e1880a45521dfc5e11c120efc746804d1a5649dc03a4d2ba0ca002482b85ab05e61f1432191b50bb640242c08740877f0efc816808301da01940674a1984be470a1dfd0650012415c2d58e09077e035c50c85e10ff5286621d80ed1d190efe704805320ca002482b85ab1a5628640138041007a402476585871eda176c3e282f3077e059c03b4f6d8012415c321906494333824832800920ae16ac50c8e8d0876178493b87fa9433382450c802f20d528668328e0900a6002482b85ab1eda28648be843708660f640488d2b1fc63b2c0b880770de643ac91e906ba01210948c54fe3a0ca002482b85ab1c12014c7b68a1907b212748be8437086602446958fe3208e12249019009247a1dc437c807702c641ac26d523d8b0e18827f1d0651c12014c00490570b563db450c917d086e10cc1ec90470012415c8348585012234ac7f187c321d61884804920f884a46fe24386e29fc7002482b90690b0a483c8324a199c12014c3bd86f90bc203ac03a45e19c1200b40178f9f20120b062d387408013382400480eb1ed90a3e2cc8740801300248328e09058240b402985e124aa0fac71d9047201200a48fc8ecb14321bcc37891130c7603047e085c500c609e47cf823924da075c2c8829120d20a3c7f14a19a3f23b2c7048e3b00524a1403945e1a0ca0b0481685b51c12014c2f090090b3228647e0825b03f61cf4179874100ea00a471d4a198bc24024160902d1c12014c004806304f216643a08e3b1c123e7c01680750de6444c127823924da075c50c8591042a41a47f182911d961e1602292028e8301043df45e1a0ca0b0481685b51c12014c695802f0ff601d421984370de61bc487591130c76454406083d91f8217847cf859324da188690e91550a3211542b0c41107231e1427842c1a51e0022147c21522410a062c8926c84f3084c92740c18b6e46fa004d0651c123a3412e80e100123f8c13c863b0e1201fc7e0820d1e3e48f421d80c084f300247f182791c12038402690650de21bfc03a8073051e38ec03e82811d9649fc0b3902d1e3e16d421d820d22463f02140c28f1c763824160900907d60a0481642c184f216640228241079a3e7c202823901290a3e92a902d1c120a0682391eb24f509e67048027005a00ac7cf8ecb0483085c2cd80c3855207ca004ce09253238ec0048027005a00bc7cf90090b361efa060d27d2059002694c8e3b1c120384832804d252e1bc48a880c1001240b2060d255234101fe2db87b280170a4c9464009a0ca34ac12e8e0901c24a6402692970de61bc437a8747252a1c2406180c10016002403f82410c7618848e8927d1f810906889827704f20d6c1c983910a7a1b243fe88030e821bec8408241051e067c0ed82c10ac20a0294cce0901c2419412e804d005201f494b86f10e124a5406052979c1201d4039816f02ea411c78f8ecb23d647e481683eb20114a5670480e1009a419421d9295205a3c7c888816f00d601cc7e086f10b6e18ec3d95295887640b4949c06922214a462c99154a51f170c15e528d8b22076a945c28305dd1cbe3978104a4ab382492a83eb00824022944c7110e754a1e03a916903f54a160b88f6ca50703947b652818b86178a93fce0902ce3c7c8f59046a4fb01ac888527ba4ea3c7a93cc5d1041549de06f8f6ca4ab38241f59254a4eb05ac7b652738b8a177a938c07d0125437e8aa90df0bb549be2028448a47b48f47b6526d806608e48a5526b80720a440ed526980b60b0c0fe52678b4a07ca932c4f30991498e2b49104a4c3044c845525f827603f292ec59b03e1496e88987c30bb504ce02a87090e2604cc05f52598e5a1c0c049525780be16f48df5255a01216643df525381d23db2928c19d1099493e2e2820aa49b169c0f9524b86ce0e6c924c34304a1491e2d381f0a48b1014225472f8e221cba835c55b20d5490e3a782d0a46f18ec067917f004248da8d5c5cb21fd120e24191aa8d23173c3484727862a0e6a042c2450be20212385c3870739031602c91a104ba1c2a061c0c5000e030a386c7270e19490624783d083a315cc3094085810a074291ec055247948fe1c483a08edb) (ReplayFast.packedGroup 6 0x17d23acc38906e208d41b38511065e111c9688759142628044ff8a0721da0fdc1dc85390bf21e0c2054759937a14f411a83a306ce18e41c48371068a0d0c2318511065e3bbc2238b45012203b404f83cb13660fdc3ac8d8921da17e420887838f0641fc593475987ee39d422183b90f1e2d343ac90ed0bf210425a2c53d08c6092c12885a113f24b341fa83f716ae2d1435f853f055644fc33b52cd88861ba44008b278d021b324fcc0b301dd1446197823506ce111c28885590a3e148c91f83a116c62d7c5ab8b4d1426225c1a1853907ee0ee46c484430f1e1d642058b2708190cbe11a83671dde0cbc2888559247e24744fc89890a7a4b7a593c0910bf209424fcc32f0ab24b32197ceef088e0cbc970855325d24b8c9728b2b164e2bfc4fc853907ee43741c487ef22da1e3405992e708854b96971837f0d024b9429c8b11140e09fc86e82fd071206ac3f781230e994bae31786caa5d30e1429e92e325ca2cac57f90dd0fde41fc36592e78c5e2b0a972d2e325bf4b7c95d52e1865e08d41b38447247e4b823c8c53b02620f543c881a296ab2d5421e52e186ce0e841b892e125c714744d952e1923a4b4429e86cb25bf25dc96ec7fd25b71fc486e432f865e4b32968d2d113794b66530862f14610cbe777832f131117d6365871f08850cbe94b823506ce111c777855b0aa60cbc4de83f70a3a14e495d87fd0eb21e5c96c89a7138a0ee432d840b08da17e4229840d198232fc048850f04a202342fa8402865f0cbc4de51938576341e1a4824c865f26241fb851d06ce14e434092bb0ffa1d643f892d91a0e195c35886b50bf20cbc37e845309260ab4158919307354b661db92d90bf2102a683c49108a6115c37e868f1a0d4b661db9115081a024412752bd846a0d9c7778447247e4acc5a242359dde111c11a86cf13a64af44d952d78a36196c35a52bd8a3a253c89987ef20fe4af44de52d588862d5638f86cc968b2c9c5a28b4f15be2d54500837d0a7218bc1ea8685017a1b3438f8444a5a71a0483652d18c5e259211ac235259b4b341d152cf95de0ee456b52cd863224da965d0c90d694b2635192bf8dce1ffa44bcb5f0c5e2bda3a4c749100508d67778447046a148c36783690d7e43b42ce86170af615cc2f785ed112e19dc5958b230a461aa434692b307be2cbc33f92be912f08d43678369088e148c35f90ed0b3a185c2bd8677046a1b3c29192b31dde08d41b486cf0a461afc876859d088e185c2b9857b0d1a0dfc2f683df112e2bc45558b5b162e18bc113853906be09fc34092c8912f3bbc11a83690d9e148c35f90ed0b3a111c30b85730af61a341bf85ed0bde1aa429a8685137a4afc5858a9715ae225c1af827f044e4b2669c92c78eb61b3295fd2bf0c5e0f5481852bfa57e2ba244bc897168d4afe1ea8cf1257e154480e52bf8aba432e23a850e961f0f5425442359dde111c86592bf164e2d3c5878b570a7208d2962c53907aa1a1422a84a2846b0dfc1af827f05fa197495d87fd0e961fc414b86b50d6613a411a86faa57f4afc4e952c38d0a1b22960c68102560b4295fc9bd219625dc1b186050a3a3bbc32e86b90fde41fc95ec9890a724aee1bf86810d914ace29f92b2a573135c95bc51f0ab94ad618f83a2a56713442ae50cb9dde111c54e8a8b15422abc542851d0a720dfc34090cb21b94ac637387f4a55f18144e952ad8f46200a3aec75d0fed4aae3fa92a98dce1a9a953ce7d1eae0674786529b8806143a777c3871dde0d9c94d839aa54b092c1158612a547125424892a1808a45ca93fc04324fd4a762ce8673252b15ec3094eef888e4a5494b929d0ab21b3c2ad929f0c3224dc1898223222a4a8431c894f137a3bbc4bb52a18c3a16940fa86730086193c249529f870e0c3483b529d87464a6e1898936a533122430e5297888e26ca94ac387088e37041d1839b0ab61b3c1b283671366435c30c894f13a625dc302865d2089418e091867b05dd3bbe4b289d30c5e181432e90629b830c4c2f24d8996be02f457b4d85817a28c236ec069220d0fee1c38315073d0cd619a83fb00be01746c243fb866a370402d8d88866b013c02880531ddd0b2e2c9926c859301340708072846f05d4935872b000108ce0e483a90de61bc4889863b22a2452c8bf917d07b208dc11982cb059204bc19a86e107f61b72847c061211d4a362de81faa50b49b40739164851703d4145528380c646aa885c489221547f603091fd02c149fe07b8116a4f700b407391651fc549de2a181aaa4eb039c000525580ca1dca91ac46b246948ce24e82bf2465002631c8008a4a743ac02881cb005e161c370921d22aa0fec28c84f188861ba4278507180c641c2927c57b0ced485e378863b0f69480e0c0811aa31701a4264506b8522075a765c5a71d9541a62c8829500e61cac0ed424180860902832c2150bc9415e2a1908c8ca319441455051807a047a099c19d0265411e02185a5056207ca816c04107950f8e2e583e2889b156c077844c9fc716249364fc1870e42fa7cfc08722553db63a382769c7716bc1f6802d1a5b16246974a19805e01da1dfc57b0ad619da004d0650012415c1df8e3b143234b47cf8f1f8b1216ac321925b24d93a36014804d242d34b6832800920ae190c8238d2d05e61f147b64e0980a20302696cd2d1e3e3824746805100a6))) (q (q (ReplayFast.packedGroup 6 0xb245de816707c22eb22bec33d069e09440cb81990afa20ac0e681d5223620d4012880d105a08f44178bc91766190412d8836905b0ec45e38d23199233944168c8f04b62042416c5b5006a084c5c98d0f01ce0fac02980750c8648148da482b8afa0cf41a78251267e4cec0cb8199105a4d244158d2318ea096c64781cf267a0092415c82d0332065406a819703324d140e78025075e20aa9a4c82d033206545e4934784ba03545d3533ba68e4cec5e3533f8afa0cf41a782510a1a065c27d819908620ebc01281cf26824d144169347267e2f1a9a3c239047a31d29a2d34504ba096464853458a1a140c27d850917ba4d0e12d8bf2a67f2ecc5d38bb104b208ec4164835832e066441a457da67e065c0cc880d047608f45d881cd004a15f42bb8636a68306640ca80d4906b07c40e6856f0049203619e834f04a22032419c377072920ae0ca8835106620ac05e8be308122e9a406c197033220344078024a67f065c0cc8bc7267e00940e68c7504720cf41a7825110194cfe99f8bc7191e0ec4672805f0b7a0ebc6648035033206545c980e707d601d4378863b23a203545f7533f832e06640e785cb004a15f4319533d875e33242c98035076233945c983eb2679496e92d8792a67b014c942482f8ade0ec41d7882f047a203a417c19717722ef45d8858b03e208441098bb516ce2f0c01783ef00a619142d785db0f861f1487582f3243a01dc231816302ea04645d4482d832e0664417882d00494cee11d8bb0a67306640cb911b1772009c0218b6717520fbc8f385db08d61f145e682f30b4a03340ba8bb5042207ba066c199032a000416480d7019a2e9a3b3c52706da1d9a0f7c2ab03dd0626089831d03114cde2cf859d092117ce35685f30a1d4cd60a5815100494cce15893228ccb1994335857ea6630e2c2a1815303554cbe2ba85690ced4cb61c5813f034d4cae2a1814103514ca62a181410355053e1c5814f034d1c6638c854ca64b141427f84c8a2bb1bb40d046b98a36198435c915d26494c9e2f78402a64b11542385303870a4c0a991c5a503e94ba629b92e8a643188c8364afb860e0c0457d531f88123f3298ec59b03e92d1636492bf060e2d1298dc67f214d2d2632e865f16914c36291930c8413173c10453198a2e437207ec45f01f94c5e1b486cf07f54c561b486cf07414c1629e83850d0a4c12989c4d721394bee03182068feb4bec3fa5093870a424a988c6d1074542561c09094a61f16840f8524f8d9e1afc876859d249e185a986c6cf21d94c2e28e86b68ea7269c3a98943261309944ac53078d464afc364530582621b34981d08303451c6e05e871aa60316840f752b38a3e4aca97fc5c70c694bf60f785a50b421b0a899c51d22650a66198829888230fdc20852fb8f3211c297cc3791ceb14d473a52f78cfe4bd61bc86c88ea71d4c4884727870e1c9a979d2ad09494bc6189839aa5df14bc95d52ed8d021a8a3a9c753259a26323cac4550cfe11c43ca86c8a5d30e1473a52df813e4b7a973d07f212314ec1c29090a5cb077c15952e38b8a1772970c6250d954b7e04d8024a5ab077c10c52cd934e09a44ac52c781aa03ba95ec59f079d4ac629e92baa52b146c35192b10d691c6e1be853702621a0c0d182d10ea21c6a8a4c5a3079942f634086c9257e1a82777c45b01f939d633f86c89b1314ec05e81a296af0c7c0c549ffa32e08823a9c3670ea627fc1cd838706860d041d186d10a7a0e144be86810d921ffc3a8892b1ace25ac17e827f16ae0b3c2ea81f70441359e0ef8b2716cb1aec1264b5786ce1d4c1cd838712fa14f41c286810d922d563ff86e70d492c9e0ef82b48ea72c9c3a94b4d88ae131a5a2c65f0d4527fe3a989ff164e0e8a599c53f09aa15724ffc75313fe2c9e18f892a93ff269c29e8385164e27fc3654b2792b21b3c59389a888870fdc2214b278ffa1fc41b38b3307360d04593844713392c9e28e85ff21ba1ac432b865b134225ac584c113056d2bbe2b69294940303ac6b348978cb6197458447538ea622f23fbc7f70f16151a3a9c163036a1d4c44b8a0122912ade18186812576196c9644a1381460942500ca01088e2692507c9a91417146c86e4a01933a26944d389ff0a7a0e1436587fd0ffe200c3f88751210228041d1839b0d9e0e1c4d4897d0a3a17fc09383030d0242f435b4a01870a0bdc50086cf135214742ff90dd0d6e25ac196929f12fa049c34082d0940314f41c283a1070e25644be8127034602f44cf49ff8c46267a44bc1b110b51d6638e84428ea70d9c8a445118a82426a1b8c68504fe4b1a197c5cd07bd08d67778989065e225c223823506ce14443ac89ff08c6139c197923f07460e8417b8371256628043b38753137927fe4d9851913891d6611a8367065e111c3ac8897247e0e841b889ff16b22d4c5778a0b07ee14e405e8a1293ff08d41b38447065e14443ac8897247e0e841b88a0107460bdc3b392bd256626f41fb87538ea627fc4f98a0f0d0214e431783d516a91e4638f843c8ea714ec3c880bd15ae2adc578868104fe04c41ea82d10ea612a23c8c53b14262b5c3c88af094271a0431792d494032d7c5ab8b4d16c62bdc50983f7256602f43c88b648eb308d41b3832f0eb20e8444bc6cf13a51d661c48371065e111c3ac86cf16be2d5c50988971b121e3e29c878387ee) (ReplayFast.packedGroup 6 0x2eb22d6c6f305e643ac3e29235242246d45e68bc90b5a16c42f68bd1176619348b74831832e06645de93550b5e014c88d8bb9005e20c48da535781d6039c5d7535597622ef471dc0531c75226e3e282f324ea05c462448838dde0d3c19e834506964d4c43d8889268a174487f90f30caa12d417782110626092c44d826111054d4e07080e7174d4d460ca8199220a174406a934512b14d3e0ca934d8ea62dd29a5c05f08cd4d2603e80dd018b10ec06253478b9618ca99fc5ed0b3e108c30b52078b92440a64bd2070b96171c64b52079a76173c64851db80a60f626a4c1970086046269ac043023d326e64d91031a69326e2ce8c9b1a76481c6a44c9b8b3a19348ed8d3f19364ce62f6916ea4e70b9434652598ae6185a8f4c197032a12dc0ac51218b3e108c1e64d31832e06648f44d2f832e0d141a5819502b205840bf82ec995b16649394a7f8e5601ca2bec195089b1d4c6284017a682005c2be8a7f09f614342188cfd089a34c2633c21324e529fe5e38027008e011499d8c75172630440738a7f19fa30746178c671a1e1e4c394863b195a49d403983ed00a233948048c8e995b065c0ca816302ea46c40ac8cad057e12dc1718ce522fe323a633c027183a30bc8f58ce500a601cc0b88c50983b013c0b3807294ff2f1c37991132296075c7f18591051a343c6938cfd090a4cbc8d1476d80fa037404a47358ab60e8200bc33d069e094400b8b67047a2dd407485b310a1005e00b87350eda1dcc5de476d8e6a005c2be802726822e9c07087c7178616fc3b683eb23462ee23b6c02701c21f1c5e1805300ea1bcc37890eb222618ec3b68a7f04262ecc2de91d08edb2ec42c6876c94ff009c0cb81992236010c5dc8ba9246a44845e6476da676452c5d84735802e15f4013833d069e0944073876d14fe1cd43e38a9ba6822faa3e3c0530c8a160c1f685af1a5d1cd6073823d004e01f43e38735198a011c639925903b11cd607383eb0e691f1e322858307da16bc3e38e8c94ff009c3b9823d19c2191453f86f30e6e2a6c0228c0726822f9c8e782c9190a059c0ba85cb21fe309c54fc2e319452a6e28684fb086232ec2048a9c94ff160c28681970a0613ec284819921d6444c0ec91f5223632ec20483ef22a91f3e14a893c8edb1db42c6926d0e620bcc00b857d004e06640ca91110f9e4a14746805301aa2f9a3e7c7cf0b7e29fc1f58a9b234632fa54dc4fb0b7e14348d1843119b22a162ad844894ff13ec19e86c30b1a49b4398876f047a009c1a7825119da143427d91a3086232ec20483c30cb62a7a41bc5bf23451db600b85bf0afa1db4406c59b0bb91db611e833d069e094427d87cf0d8631ec3b685bf0a1a13ec40691a30861203654f91a30cba196c0248a7f022a2a6a3e7c59722851db62df8409234631a239ac4090ed91bd688987448c930b8c8d8462d8ba20af213dc197032a058c0ba816718ce30741718156802f15f419e834f04a21f3c99d880d0c82005c3168b7901ce09ec39a8c6484f71f3c316801716f2039c19e834f04a215f440686412676009c324883721fe2a1410a8c6726721bd43a3827b072630f299ec53122b94ce607380270a1a140c27d8509267201d4029804f23ea30748f58c6ea673039c013850d0a0613ec2849339059201cc5ed8053251e47d299cc17502de2ffc6378c1d008a47ac63483eb18d52a16013864116f2039c41b822318e60b8c60e804f150a01d403983ef02ce31a40228bfe950b16ac2c186410a1a140c27d85090dea0bcc3a387c5106a176c5ed83ed057a47d241bc5a90ba217146358c7300a6160c1f68d2e9063481403a46498332065450a825d01aa2f6a316c017067a0d3c128857d0f9e2034320933b033206540ec872d0e8e20d431680d516d518b600b87cf01ce4cec0cc819501aa0cf41a7825101de21422d9d34101dd005e19e834f04a215f43e7880d267613ec281850d0a121f240138bb116ce16348a587290c7620dc00b8e091765005e2f4864117621634013914b22261f0c39487130392005400b833d06964ce45e185c5042a2ed43168bb9074e16cc36f86490afe165c5e682b505262a122d9c5b30b6a2f445de83e5178118b65da8bb10392005400b833d069601142cc8ba9056615fc1488649106229bc31686dea67316ac2ed83ef07da2ee45de8bc1008a402487990f117522eb424e82bf1a47013c0b38134906f0cf41a78251033206549a38a14906b097406e8276901b4cec63b8bc9004e076439882f3101a01145cb8c131057143428184fb0a1206640ca882b059220b606a8bf2905705c462a480d9792143427d8431105633323e7c33d069e0944286819709f6066488d84310f9e33344168bc88f9f13ec2868199032e446c218857d0086009c19e834f04a217a4320880d106a2ee45b38ba90b161f3c5d9820b0b52171499c8bc2906b08f43208a1e905f096c50a480d8c82010c0cc81972236203411e882d1706300c073882f19021cd612d85b700a209dc39a81fa905f06640cb911b0422084c64f8cc502ea16ac41787d9240a49d2417c34506960fb465d8cbf21e243cc2e88655096a0bba416c23d105710244a2480d8c8217a40218199032e446c0138bb916ce2ea42c587cf1766084c5e185ab26711f3e0cc819504b616dc02881fb0e721cf43e782f30c622f0406a8ba70876)) (q (ReplayFast.packedGroup 6 0x2fac12c8c8a90ff319412c8bda905b08e4634409394fe41aa003c00701251f3e286850309f614240cc81951059101e03a9169018107be028920101810336066840703de2f0c6898b8f0f9e21fc8808c8b00a2030439b9113220a34c40228043198a0b2c639487f819a07bc5c78bc301ce101c689834f032e0cf40cc934117d6097454d911b049631cc11c80ef10fd2a6e06681ef171e1f3c203934117862fac6898c0d198a2a6c8808c8a95370e9c03e804d0052072c060873719f21b841f080f1185528ae07788768f9f03340f787cf19c120be0cb80430552060408b47cf819a07bc5c784071a262f0c41781cf0f9e33141f5934915351f3e5e18017069e065c19e8199075e167c88d8423004a092c02287cf240a33e23e7cc0d18e608e419e834b1a2e0aec3e7482f880e03340f78d130b6a2e3c0298bc301ce00a41a78197067a0664645825b03f61cf4179807507d6331488d824b18e6087411c882e83df005c1a7833d0b2a07bc12585dd1a6207842f248a197663244642934917b916ce014802f177107be00b8a2b03de4d5c2d9488998860fac6224735867a0d141cd45b3880e005c51581ef0b2a22842d99341067a0d145ff88890e6a31be2e185dc8e6b0cf41a28bb10e6a113a5b7c2170bc922869a080ef110b2dbc442888104ca2282442c26104d222125b7c87f16de22325ffd3450b8a082c10a839a973743e430a4b818a9e4b9c3d74b6f84de221a515c5950846185c2b991a283df101c5cb8b6703de2df42db934116d601f406e8057224610ec8888b8683df101c00b859516ce07bc30c86150ae62e0c202803504164d041098b6b16f201f406e82390b2620ae9369141012907be5c18b970b2a13ec284882b18ce2df412d8b81042e07bc1208b9b16de12642358a2a97032e045d186bb173646442e08699173d20ae5cb919116f216a42e285c316fa2e1c12d805f0596228c0fd44079056101a5d8ccdd07d632fa3a2c02d00522ec2203c0170e8a4cfc0668bc3171e331401480e7080e31cc165873105e62f047468a9a97830fac3b98ce0880f2e3c2d08407220616a42e485cb1f5e322c03a86f1268220d244dc043266520d631d87b317d51d1600b80cd069e0cf4125874510562f0c2d0840719f2039c014877319c2014c88185a91a62171c2e580431a36322c60691a900ea30ac3788d2f22a212748ed482ba276005a3a2c0cd002e44ec5c744078332065c88d8773080e450c5c74407880e0fac8a18ce0880f450c66240cd802e0d3c0cb833d0332033420384f12236092c99f44f18ee616b41f783ed09e116b65c383e91705101e0668017080e16b41f783ed0e8a2f045d88bb9177a00b42cf842325420f249a08ba9090a4d4c5d38bcd009a41a40b1816722dd1d1601487f90e8a31dc6668fe308464a843988c1305e620aa3a2d3410c86226c3a28c6f106a2fa244dc64318d220d45f147458c864d0489080450e8a2ffc5eb883584723f8c37a88348e8b4d042ea874504722f6c441c25d236a248a3a2c64301ce00a43a2870122263f8c9388bda8e8b039c01486f30e8a307441a827717b240249a247f981ce00a4286850309f614248fa8cbb19d2337411c8fe30b3e448421180450792190c3968731180e12143a382f319da09dc60e869704b6309c6789197190916b62038b67172e2de432182391fc61cb43a3883526822daa203c0cd0b5a2e5c3219341080e2daa2d6c199032e446c1f78ccd0c864d046668be3080f09744b240cd832e06649a780cd223616b401480e7080e220c3fc805300ea0bcc3e2889a953f48448d08be2913706543a98c552422310a441c407269e03342d68199032e446c0e683b1004a010c4418c0911362a7a441c199032a4b1c4414a9f9a02484465f4831809a013c5f4865517b11fe607380290332065c88d819519d232ec90885870f861f1487582f3243a49d403a846302c601440278d49190a309c603815702ea2a7a203c0cd080e4d3c2d680e70052005c3b991030b963214028934100ea485c5f344f18ee632ea203d34f019a16b407380290332065c88d85af00a601d4378915123b612742038cbf032e06542348cd50d3616e464f91751845101e9a780cd0b5a039c01485af0ff6014c03a86f122a2476c29986f30e0243ac00b85ed0c3e16842c3921d22aa146422a8405080e185c1189271031e13c22d6c199032e446c00b85f917822ee401785ad17921dcc8d58831177a16bc02987f923b516b600b8643235616b2418c02f0ee646ac63d8bbc819b4d3c00b85f9069e0cf412580cd0c8620c45d88bc9005a1dcc5de85af00a646ac03a86f122a2476c63d933f177131ee02985af031e1fec03a85330de64d048758ba7086a48f2418c0cd0c864d3c63d907100a649ec4184c7b832a1dcc3a98c54819b4d3c2ea8017019a00a40738c7b20e229548dad101043931ee2d780531c7601d463782f30f8a176c8da85810b0a31a463d93558846481624283c8819b2f045d88589005a03349aa91ab81ae1bbc9a940cd8ee62f2444185ab01ae176c90280cca0e31754286850309f614248fa927b1e3e0144026804f19d232145f38c2720e246ac1718222a6b332ec71d8c68906306543a98c3c819b033403a8163009e45ba2d6c8310762065c0cc81cd0b42446c0128bb9004e010c5d485ad019a30740b1916fa3d2) (q (ReplayFast.packedGroup 6 0x12c2d88d4900ea1bc431d81fd22a21bcc03080b3001e005c0c78ce918620ea43fd83d90a66127c097912124a63332203c0cd009635245e18c8b1a2600a42034435819a003c3fc88750c3e3382117cbc3175a2ecc5e883ed0f55007603f801d045e33845f38bbd002e187c74686f10c76473c64280cd001e2e4c5de8be7002e33a421a861f87de2f1c65d4435802e3a3417987c52422448465d422f802e007403f80cd0096003c6a4874507da16bc5ef8067086a00a403a87fb0de61bc417990eb22a21f144fc822f17e2448454f422f80ce2f6430f822e93f303340338017087608bc5c98c30845f012c2dc822f03ee325c00780172242440c666422f83ee325c00b85a1001e007c1a585090b0e455490e840508c62e9c4fc821103e60aac911822f267234ea5d3cc97002e1a7464d49f9a20632ba21ac5af07da005c0c78ba713f21bcc37890eb22a245f41ec8435087244842d9923d17712f7e066800f002e2f7c89085b297bf033403685af07da012c6a480170a1a140c27d8509032a01d4378863b22a20f6424e8c1117ba03048bf8bf3057e056c5ef921917e92f7e03a86f10c7601ec5f4817f17bd30461f680cd0096352403a86f10c760fb48e7863911412ebe2028a2b8b0e45523a2c0cd0096003c6a4801717862fac014887500ea1bc431d87451856019c64587b58b7a1eca3a2cbeb1786033403f812300da005c00788752692344c2e5887c803b01fc066804b1a92005c3a287f900ea1bcc889801d19c231ec3c98c6a803b03343da821d040635240258745002e01fc3fc80750de2454400e887d105e38ec93d8643179121f68818016803b033410e820300ce35240258745002e01fc3fc80750de245443799113003a31cc5e18beb18560b2c94293490b7233142c88d131a361eb63d68d168ff345c4066800f10ea33845de83ef19764cfc3fc487587da0fac8908cc4905f2f6c8d08c76905b10ec3fd47b59a9228ac8b88d4901de21d4132887c80ff0334035807f043a0194025800f002e481c89087b5191631945d9882d19011ed6066804b0f6a344c63b8bc9199a20b61f7927a8f6b1d148b880cd00963524060873d05e601d4608825f142a20b41f78cd480ff0334032806b00d2012c6a48017175e08849038bc7105e01fc5f88beb17ba48bc5f1407f93f21bc4179863b0f8a2fbc3da807f1a252fbe6458c9124223202417c017178e16cc6088bef07de41c46408c23105e1ed4601873d05e630725f7cc110b662f0c6158c8b153601f45f74c1197d60fbc5f14bef801a33e4378882f183a30324fcc0011d1a27e25d7c0cd00ca01ac6a48baf268a28aa5e3c42322292ebe90380169727172c88141f1807e07c2537c0451f5d27e65d7816b17591efe3978d4883e3168412381f08e5f10a48c4457d8c5e2ca22b2d18d107d11360cb819919e1005e00b800f089a33242be856517de01940308ce5172630bc1f68d0f19fa0a3c2cc91f923962f1c1e78c111a4e1efc014846301e2059c63a85e38b220a5439745658bc6323c2be844d1992005c007834f067a0d2c2b28c2f00d22e4c67283ed1a1e33f414791f92396304469387bf18ea094c15d829504b24cec53747bfa3f20a3c1a7833d0f7e094492347bf869e0cf41a5821704a20adc8b34565889a3324834819518a215942f1844d1992005c00789f9051e1efc2d3821c98a34944628506981ae46d45e380db18a115962f18c8f032a09642b289d48bc715f42268cc9002e012c031806b00ce2fbc6728b93185e0fb46878cfd051e16642e291f923962f1c6088d27005203640b385e3042641a463a444d832a11345c983eb005e339467e801700ca2fbc070801700d230bc00f800f22ea323c8d28c5100121f8e2dd87e2a32f085c940511b84b205bc16182c922d207e200bd11b002d45962d19204a237465c687834f032e0cf40cc8195172631443a983ef1992446c020842522c9471e451914aa36b01042129188a3570d3c19e8199015202b401f824ca32f2e4c8888ce5032a03341478cc907d611328bac1970332073c0358024a2cb093405747098b2600ec8b2914a8acb0674628412d82de0002006c1cb0e1218ec0fd81f9017e1594096800ca2df13541ef51418a7a068289cc00f01a9448e2c185daa203018c06a50f982d607ba838c3ef197d41ae03592789f5f065c8e34b718a7a4ac484191388deb3f8c13bc6f504ed2d9e0668faf16d6018c5b8804b1a922e4c5b3823d0c722df45cb8b9f8c822e1a5b8cb71019a3ebc5b5806500c62df40308595173e2e5c12d90d920e12e7e89d8b70970f096c8ff80c096e303347d78b6b00c62df46a48b6720d6096c5cb8b8f00c22dc4032800f069e0cf45c38251172608f4322894e970f2e1c87c85ed0f5618dc2e38b9ea0d72dac0318b7d171e01945c385bd00c2012c00781fb0e721cf431d87470ef21f048358b9320e243e41ec849d22422e0c9088469172d43e689085aca0e32dc45be8b870a060d141a58509173e0bd426784a1059a2afa835c23d0c8a09da7d7c0cd1f5e019c5b880b31a920654077925116e93ebe0598b7d04b2352407788529a93352407580e916cd35265d780e716e9340665f8cf907d23372678c56f0ae2009266acbc3047231ca416c82d17711ae608086b898f7143428184fb0a122ef411c91f497ff30fc12d8c549537) (ReplayFast.packedGroup 6 0x4d045f5804d019601cc0f786f119161c4c2e890f321e2195424e82bf026a30aa065c16302ce47a461540c5803a03140658cc5005e04bc645823719c2063c1f185bd00a201d420388350de1063e062812f1916014400e80cb198a00bc00b822f031e01d463986f30b4207c412381f521d6088415482ab181a48d468b4237818a04bc6458051003a032c662802f002e066411b800f00ca08bc0c78beb00ea31cc37986f1048e43ac31d80af23a2101490f42378762031400e8197033208dc639827b839a00fc0124237825e075410e892a825f031400e80cb198a065409783b122ea01ac01e803f181a31cc2c98433046e09ec654804f185619240bf8cf88867035c07086ef17d509ee062801d0196331409783b122ea00fc6398593007a3034035802f002e01d438486f3046243ac8aa9235080a345c2ce807926a104be00b819919c209ec0978c7284f7014c0658cc5031e00f4606827b07c703ac626427b8b26014c0178017032a01d411b86f30de232a4875911322a2487491a81db08c6345c67c828d0b3a19dc3268d1b0b7230ac0bf8648831f032c6628593005e005c0cc822f00ea1c24379823121d6178405740cb802e065c0cc83af008210bc05791890462091c06b8c73005a032c64581cf22ea0094670804b00c6019c03a8beb18561bcc378911322a2452c8d085b90b22344c68d8c970f59032e01680d700a201d437986f1222618ec8a5855f0f6603b45f540c5803a005c06283b1031e009c017802d005645d421680ca831f031400b9207003a03140c7827b07620f8c8ba8041007a00fc66686430866035c07086ef17c50f8e00e80c5031e09ec00b842d1902127c0288be301c201d49a283e284f7005c214800f009601ac032918901ae448403a8c81242e2f8a0c7c0c5003a005c0cc83b7031e09ec007804b00ca10a4903872f015e035c118824700ea1c2443f83e284f7031400b9207031e161c1db801d093e4d1413d804d07c610d6070807487c71bc4179863b0f8a470c5f7427b97ba10d40288466831f03141d8801d00d645d401e827b01ae03840c786ef17ad063e1f180d7076245d401f85d100d6161c0708435086e16ac32187c30f8a479c88982f3031e01dc377883084f7007406283b122ea00fc01e85d10b0e005c13d85ed2422440c60945ed818a00742c385ed0de643ac889921d00d60ec48ba803f0b0e063c83590f104460c5c45e45ed8ba201ac03a9341106110de90884358a1a140c27d8509093e2fca13dc00f0f861f14875911305e6487403a8001009e058c0c78bf923d230220c7c18f04f510ce0ca8c691806162466685ab0bb61f0c3e2911305e644f40008c1d193e058c3248c22831f04040ed40cb98d2300c2d081f1048e07d41548220818b007406280cb004e00bc0168017033210a405782470865032e00b80cb031e08be06b872e831f032c00b822f0852014c03a86f3222643ac00b8091033202bc11882470f26063c219d12118d108be00b819908521cbc07680af17ce08c4123804d18d601d439587928197005c2f680cb085208ba065c03f007a010400780910a1a140c27d85090462027c06590eb22261e4c8fa8c69031e03ac61e40cb8196065c0ca86f30eea01d403b80e101d6058c62285af07b21274377815917ae059c5ec40cb83320654029804d01962f9a117c03f007a01040488195015a035c11786f300ea00040298051009e058c65d8c0718d632146138587046e1924651422f802e444c1178c0318d216240ed8617052a1674668422fa1d6005c0c78c07246a33b42ce8616831f063c02985af00ea1fec37891510c420f62062c01d018a035c00b850d0a0613ec28480e1045e10cc5f9872f001e1bba219c5af002e190c2198429231202b40138041007e08c4634858924b510ce2d780530122063c01792110f861f04875915122fa0f6421b8433247908be00b8ce908521cbc8da80ad004e00fc65d823118d6484488b8792818b00740cb8195045e073c062861f19d216ac32184352422161c3e187c521d60bcc90e80750002118c025804f02c6309c0ab82e3194605d48e68c06886b005c0cb819919760ebc0208025086a012c696461f8122005c0c7819900a616bc3fd80750de61bc417990eb222645443e283d90c3e1f3c3108ccd0e8a10bc3c987f9846202ba310c5330b0e18848aa47cf8a6602440c78041007e333463b8587252218861fb86208c3f005c321843b242238ec30f8041007e4d6230fc4290332187c07680a8818b073c00b81970332009c001802f005a1d143218435018a187c0318025075e4d6403fc24700fd10d6286850309f614240cc91f5086a32ea3a2c199199a10d463b461f83322f8c21a8bda893f03b43774435885e091c0574407801e4d02117c22f00a200742038435001e009c03a92170f9d10d62038051002e0664214872f015e03b41238bf118ee00b490b8074880f014400b81990c8603045c3873d04620bcc03a802700fd08be00e80170332321464886431c763194097c247007e01fe21480ae803b005c0668d49001e012c03f801d00c618e421a812f176600a403a82f30f8a44845f7412f819a00740318639002e01fc21a840700c2012c6a485b1025e16cc014802b177a2eb41178bc917524d2c8b58585176a477c5e6412f819a012c6a480750de218ec8e1825b019a))))) (q (q (q (ReplayFast.packedGroup 6 0x14f41c2819e992f0db433685270d8532461c29140991f0f1c08a90f68bbf165c33885750bbd1fa627284a48eab1d543f44c8b8b421852642c6850d9932062b9861498f7115c0ae4c778a4a446263ac00f019d31ce32690d50ce131be22b842d093131ae95684a298d3117c2874c67a27e19c25eec53d070a421c83f8bdc98cb0acc2d282b698ab200c840871282af01840ab4c518ffa21ba622c543035d310e2a18153035d30fe2e6868c987b173c3464c31871242fa617c50709f2124a615c4eb0f2e11c2611c6d90ecd1d1629b874497531b6487645f58a7217d2151c3490546093227dc6a906d62ea412684fb05561b0a437c37b10dd0a6e1b5829b18450e7e1c4839e984f2f6431a4bf58b822fd43464bdf870a14f45ef9092965b19fc5964c2384860d5260ec1ab00c24232609c6d1074130461a4824a981b18bc7b84c098b821a32603c4610a1d300e29b83850f7e04c45ef4bf9870639d25fac56d0bbd2d763178b5c97730e045dc46218ea20b4a0f5c1eb0c412fce009815c977318945dc908321252fc609382d097df05440d44beb86ba1ad25f4c1df049d2f9e1b68d66824342a40904be38a724baa5d3c041092520160bf81aa820f2e9c4024103a376132a002c107000a040a5efd083033d2f763e89063033d2f6e27a85050861074e0e98bbc97b31ab41158354977314f45dc4255827a095209bc1371ddd10fe1ea843e97af196c94a4bd18ce20ada5e6d33503552f2601e811897870d2419d82b4978306ac855815c977b0a140124bb9816a06825c7cb8f05752ed61aa90b9045615fa5d4c36b17512ece0d5908d00c2033a5d8c02102b92eb60f4824e9753093414d8354974f1d941ca4b97826214dc0cf4b938bfe4c2a5c7c34904a52e0e1bf90bc906314a44184b7d80a2446a5bcc5b122452dae1c192e08b2314ac85344f1836213c224fc591093d1ae61b086b896cf00ac60e4b2786d62c9a16cc0f905b12a7e02b91d08103064c04047d18a7a1f423dfc37f0f7d2a6e01d929093f3017c94648ad80d247a2450c03924691a4625c8690911301a48044883876246922dcc05d0b7121fe1c4916c8c6310ec32085b504ba17a431846179fb61a5c34d8fd8854b168430b40f5854a03d22f0c5a30bc121f6023924690eb0da49864835808e459a418c6a90846105445690ec905f0e24994482d8a82135c2ae47f9a22a10b412547d1870a1b223e7c36d022619b415b47bf8a6a4b0a3d6c52f0a911d16897819e8e5f0d0c19b824c8e2714dc094819e8e1307042a646ef8a92449c3644651a11a1d4a324c3490672077c126462186d6341c15a461f86ba4b5a1d2c6110749185e01f824703e90cc620d842b0a1d0b562ce933885a70b5419882d2841f083c0d540f581ea19422f6c0512385178602292408b6700ec2c9921c84f7065c0cc827a8b5b12d434744cd8b3a13322afc6bb0a1b156c36844f1836a218a24fc29503b510de2cf9354880f2b0c3118aba80ff018406a401d803a005c03f840701962e3a203c407003a2d9c00b842d170601fc1d88199085203b45b5843722ea02bc5be8231048e473c5bc87370076444c3c94437803a101c5b380ed16d6175403f800f007e1dcc4418b96880f00745b3801700fe032c5c784290e5e02b45ba800f004e00fc118877326822de43c98b9716d61cb4321825d01c63db203fc01d002e065403f8b67085a16b49a6407f80fe00745c7422f80be08ba11bc05f0fa101fe00b859525c6005c2ca914300fe003c025801d002e06645b38b9716fa10b40608b830e6e10a488980af0462091c5bc818f8076164c8a5407f802e063c00b85951a62177200ec017003a101c00b801d2276005c11b849f086e13c42af850d04b601fa2afcc8507d6448464044f1a2422ec203fc017046e127c21b850d003a065c890807f0abe13c41f58c8500a203040f7873702c6444c444817102ee301c65187bd022e2dbc676828d18d6163c0ed455f81ae1efa278c55f26820184278455f99762f8c21d895c8a1b33a41f59121199913c66408c43199a43e4611449f802e00742ca8c6f0a0613c427d850d0a12005c00e8237224232ec24f8bbd00fe3524066804b00ea1bcc88982cb23ea1bc431d8595227633a40608c671909127e00b819908521cbc07680af01ae2f9c123804d18d600b403a86f321d60664384849f252113c600b823709e201fe016802f033244842d9807f18d113c60298237002e0664278855f224210a439780ed015e035c118824700ea1bc48a8882f0e122f8c8d08ccc8abf00742df887c803f007c8c044f1802e007489d81950ea6014c6a480750de218ec2ca84f125c60f4c4509345251913c60298d4900ea1bc431d80cd00c631540608c3e893f10143fc4437803a032c00b43e38b6a0f8a219c1bb115d101e2e2919087c703844164237802e063c00e422f8b7a43a20c7c00f019a165421491910ae6185c04f8429089504d62c9926a825f2154080883e8197170c8c840c5842a4a0200ec017003a031421680cb07da0fbc2148cbb025e003c01f84f1199a4d044418be2825f0ec400b819922ea1cbc0578c8101da08c412385b117c631a43d9802d11461e4a065c0c5003a005c2168199198a0fac67083b10852032c8ba872f015e03b41238a9b043a248a065ccf907d63384017800f007a10cc5e08c0d1a26) (ReplayFast.packedGroup 6 0xb143d58b23182a189461947db990e33ac1628c7e8afb1f6c60f8c93058e12842be8c148fb701ec162873d0ef21f6c6198c7f84b6305633f8abe8fb70b1425092f1165e1f6c3118c1523f2340a61bc347069a0bac63f8c21194a32c416684a126b920f641c8cf71077336c1f58ba4858707341a6834705d608842cd8c090d5a1aac9a4857f0a02141c1d884cf069a0d1c17582c3107a20ec5d08cf307d6335a41dc83b058a0b34610483d96fe321c1f58c82907719fc41d4839867e0d1c354839b0da50b0e28085070762133c1a6834705d620e441e8685196e32641618c3698131aac604535f891219c29aec25b157d4d6e21988c5123606cc4cb535999721a6c6a553578b9a0af29aac68522f14d4e34d8cf28d63195c2fc86b0a6a31a6c653534f8ad21a2a9a4c6ad0d5607341d785a70afd32563568c95194248448bd8cb0992b0ec4356850b0d560d4c28084f9039a3254838857f0b924d249a6c69b19ad4d26908869b1a794cee6929211199532562d085a5267616c434e8c94a6771f6434e8d288abf157c66d422f84b608ba99ccce3198e0fac5c853378b0e1614669526b86d249aa999c23b229549c628f92709c4b08ec712530d8aaa34aa985c5a32115083e171820ea5e3017425083da8f5b0de428b87aca5d718941e0515d8a62145c8ae52e783561d4a970c541071206aa961c02f0b1648720eec59303b9327e1558c9e984f0dac61352b1a562407a260c4c1065d1ce654f876d0e061ce2958cdfb07d63ffa906c02924194a560168074a523014403a51798b7a45e25a9cfc907d637422a5c5310a96449c3e84aa7954e18145a9528d8a7e2d32940c525092107760ee83c29947006c65152798146093a510c603144149c624884fd0ab92f361c48bcca4db049c1be819ea4d71b3c35f508b8a3e13448455209a66e184c35692089a3709fc68d4beb86364c423d6c35d0f5a1bbc3d887b70fe21d945f5869907292c2614183111611497e3f08beaa4a70d9c39352518a8a113a3f3c30910a91e8e3d187e6a49f170c1ef524da24e1532305c60b0cd21b0a923c54524831b641d2475b844e1d6c5b547f58a561522330ca0b0cc21fd20d1c385034548f633f84a8a46f0e0c377471383661c4a87bc37d21ed04de085813697c70e0c5f1482d8a3e20b224fc037093d48d61a7801d0bf20cf4128423380be08ca917c523249d01560309236801b015400647958a6a1e521b8c37f06e12d161bc8b4483d7165c0f5521f920a06d445842b5856a1e141594fb99f72399c12d8e80a433006400780aea1970424865471386ee1c4a717c0671c5d43d61c683549c2f01a487a4d4d8ba215fa2fbcd4d1aae039c70b422d845a17da7e8cdcd07d2373a7e5cfcb07d63f42360c6c10795477e7fa8ddb23be37c28bed17d0931485e28284f7092948161b686c2a4030d0419b82b4a3ff03dc08c51f586f20f028f4c08906a9474626f849289e31514278474384b61d0a7fad1d11fea0fac80a51e7a3a2376c8efc3e91bc947461f683ef1fd1473628a851315b9470e2d0861aa197117c86551b5a36a2504133893aa36b09b41318956a34b44541e486e30b460ae28d0c5970b360ad23a1c5b70e85464e2cc83cea3130c6436a4b8f870e43c2360c047171d13c636084f10a8a1b0442644f189e220fa8c0c68113090a8e1b582a28ddf14bc3774c07850a0d341438c06a2fb445415c517581420092865c28524bd120624090ca976b0dac5da5171925206ec482516b8a2e144c4e3516786d6464a219c43322ce243c219c1c10865459e0da88baa2bf167c1e4515b850a0aea8a0c10f0091353607080dd1a991bb6066850e833f14c4376819ea27b0614154818a91af235c18088d8971f0dac0208045171d44be1a4833b057542e62ba8460977b42e45de83549e67097412c8f329f73097412c8fb8a24715d42b486708ec3187c1ae876098cb14c41bb915c97a331945e8511b8602211288cc30311292ec600c8bb0a22f006c007811ea1ef14dc09881a28fd31fa486e50f396d643245c950e9a1921ada5b0c27f20d52c662d2867296272c4c5b08b189627197458950c1a2be055a63ac01118e9418e29c80b920c51e0e29c86230f0533561138cd4a17b0c541d150ab826233425e6c543179932161bf8c848e3b1c7422150738a8646da589c65b162541a63009068a0e317348ad4bf18ea22fc2835c22706be1bea5f8c68117e141a632e86b297e309fc17d8bf0a0c718bc2214c55870a315473a50098c72174a1d2c36f07493f6e2d086129fb30f1c0244faf89c64b6a7b6c2fb05a12d8632f8b609d1b0de48394d6781ae113a6a4d3290d1d34c61ac8ce09a5b0e1c9784c858a6a32125aec361172502960f080a5049d2bd65ae8af50c462b9a5aec62516b9349e1c490c09a3704ac6684d1787120d9c1d04ce186f23382687c75f1a0f41fc73a4cfd8d1e174a678c38706260e72676c5c30afd075632b81d499d341fc5b54c438716310a672c64d265e1a32670c3070729029e01e80a699ab0dec312853506e133461bf8685232a1efa5cdc59d17350a5e2cd81f283ab075414b4ccd8b36093a5cbc37d172d33262b48672998b011c9264cbb8b2e19ca657c251049a327e01f9266965b1a045964bf386f2433a055cc9f17e602aa654c58903b5328e0078118993f006400780aa9937)) (q (ReplayFast.packedGroup 6 0x84415285ad1072351a2d6c05301021aac35485a50b5a0ac432c857d0de643ac33884630bd519660ba816f18162fec348869b182d16b635586a916310a962038cd3054a058c0ba816f19823014612848922190a962038cd307da16bc02982a50b5a476a152c77b0ef21be43e2807724ea1f640158bbb1996301415882a48b5b127404083ed0b5a30949a686ab0b9e0ba434a45ad893a1aac2dc920b19ad101e0408211080d1436355920a880f1a7463f408181023224354850d19390fe6355842e83cb1aac61f417d87d22282040c1e50f8218ec0be8081080e23845ce869717422e341fc82bf05ce46b45b943f98d5616b48668b8924ae2e620f2c17d01021aa40f28b85171a2e942ad918902f107960be8081080e07945ce8b8d0d561a5c5d08ba507f20fa45c4842f8b9a12d434543f98d561aa49088b990da60c4c86641e591c205f2040c17d11c2101c040863b0f8207941f683f90f661cf41798051241a1ab43549337085e1a5c5e786591a5110be20380810c761f040f283ed00a205f41fc84670f661cf4179920d0ef245e424e842f0daa1a3c2e3830f26760a945e546d58d5a1aa40048bd30cb3091c645442f8d5a18cc9198d3c87f3101c040873d05e618ec3e081e507da1de48bc849d00a248343d9817926920f4c203817d042e0c3c0ef842f0d1e1a5c2e9933f00110796040863b0f82101c0be81e507f233041f792110f66340c66f920719fd17ae2c383ef23b90fe635586a9107a2f1c2d38351067e13e42838ecb0e8212541288afa83cb101c0be81cd11c207941d780470b4e4d2489083f90bd61f6c2e386588bd719142f5825b12c90fe6356850b06a6140427c8d2919ce41c412bc697001107960be88e101021cf4179873721d60144203933703ca00bc1f791dd0afa01d4231816309c2156c0758c6283cb1aa465e8cd30d2e336c66b855b0b5a0c4c36a408180a2101c0be808107de0fb447083f903ca1b8465e80c104ad1b861d785b100a207f415f86ab039a03042f587db219a1966677869719e517ae356850b06a6140427c8d3719d641c434b8d3c87f303040bc8cbd04af1f6c6674179906a04960238351067e23ca040c17d0d561aa441e84070f5617ac3e282f3024a00bc040929101d63162092c05102fa101c3d587c505e648343e091510182473c2d881fd057e333c5f28bbb0106049437b8c2500c21f6c65e9179019e127406b911d00ea00ac6024125999e1ab497f8cd6810305f420387ab00a217ac3e282f3241a1f0c87587c1266e17b412b80c1239e16c40fe82bf06f6072c17b869716020e9c0178a2b23ba22842be92910cb203ac36f83f90102200c36340818e2e02040bc81250dc117ae99b8051018216c40fe82bf0f66176c3ab8697160200bc1d385ed04d6095c02880c10b6207f40e592910de60bcc8758a2b0bd64772580c6ab19ae433466747578c7234da2f5c6590eae0fe42f58c5091c31aac354883c885f169c35686a90556077c6948bcf085e186a41ec2ab16311eae02880c10f561f14179920d0c72169c3a08bca8f5701440609349008e101c0be82170f661eac2e391211a491eae3d9805101824d2441e85c90f5520f65e38d248f6719145bc47aba0124d22203c17d042e07345c88c8d080e2f4441e83af008e4d242d485c90b8e338c68e87ab185a2c0439e87b317da23848714b0180a22c0241ec17d042e2e44663802f17a2101c64690e30e7a0bcc41e50e380a21ab48718d1d0b7607f431e85c919c64d543bd86f91079438e35692fe97a3101c0be8217172232340288d1501821cf41798bd1198e00bc41e4bd1991a014468a80c10e7a2c06179920d05822f1257dc2a910692386030802900562f148ce8c0e880f05f410b8c8d11c24ce467d87db1a2a096c6468347069a0f844418c2d05ea3474166840691c305f410b8b9106a20cfc2d38ecb11c233ec0bf84870e822f1c6078bc51a22094411e8c4f02e222ca470d3490b4e0ebc0be8217191a2e44356850b06a614041a384f9069a07346168afb19c60b0c83885c9106a0bd468e8d1505520c74166825b181e059c4704afb9d96011c10b8b9106a21aac19f8cfb058244842438bc504a2303c5d580e7106a059c8d4830f03de34748668d1491e70b048908250907b4a441cec0eb189d0b0e2d382c30e822f12161c351067e02445e3825082fb088463f82c3067e14041a3834d0a0e07342cd8ced101a1704176883d1602131441c839d15f623cc355833f0d520d34269817d17a12c0641c8b0116422c6e33f8d4a96031a046a548f3a1c623cc18088f695f72bec58d82fd160120f60e6859b19da20f47658839008e0d4419f834d1a1a47e42429121051e0adc1288834a60714f498153638cfe46ce8d99178a46716f402f86ab0d1648cc3464ced8d5a1aac1d88ceca6c305d42be535d8d5a142c1a9850109f2335c65e83b120e14d4634e8d04975700a40158baaa5e3169c35586a9143148962e38b989967170c1104c998d521a5c9a88cb3090a448a63fc839197130de354850d26a108be12d822f15af188c56b4b238d32346467d8a19890a19c23edc6ad22f515f61f78a18866b0fb41f78cbc858b33ec1f68b8c85870d341a382eb0a02141c1108c09058616a42df85c3099e0b1441c8d4a858b0cd41a3834d05d630dc3ed857d107a0b149128c1e858b) (q (ReplayFast.packedGroup 6 0x5bc03b4583851a19ca2b3c5410ab9157e1de8da101c239421dec0eb01c6357a1d3c66d16110d4e1b186010a2e1ada19ac5111a910b0e2499149092907fe2c6933283e345c449a417987460e6c1b486d0824b29ac2ec8a52818700ec90e40058a4649aa000c001024a0012040c6eb0ab9001e0288b9e800b0014061833519bd00160408007000a000452a40078c8a030c0bc8cbd000e339a01ac69719dd001e5c4800103e22efc01a82c319c6001435680e7000e484467581ff268e10146438a2b22c64a42003c00103e22efc01a80050f861f14875870105e60ef403a8231000d05e600280010d5a1aac0e683b102f20d4c6638d1103e216845e286910afe00d464685a90b92345412d8b9101ce014494343538d5a45ec1a983a6877b0014000930f0abe009c5d743a78186073466585a1077a4d721a9c3b1000a1ab428583530a0213e40e68567267648442d0869120e2325469e88e1074d159e3e0863b07621ab428583530a0213e40e685671a4a16843489071192634f437b8c3307c2340a2b3c0050002190c52a455f8d5a1aa48e141ff8d5a1aa47ed40c3818607fc2f4855f0d3a329a2afc5e903fe030c2af80c30c79157e34e8cb883ff17a40ff85870b064cdc660855f1995101e029802b02ea01da0ffc4070186001400086ab0d5207fc2d29047025a19c42318cdb1972306401c921d0ee21be42b38ba48d274b9c631456780a64d82061c6d511c2030c0ffc12d1a8d030e36a8567018604b46a5417d8d56173c93940c38daa0b0c00286ad0d5604b406186930b5e05f4345868d093a12e415f82e50dc218d40ff46e19906300460f88a100ba47120bec6d5025a173c64e85c70daa238400282c3025a030c34981ff057e1a3c24e817d22f107fe36a88e1025a1b840ff417d82fa1dd2370c17d0e6d07fe02f86d50b5e04b400286e103fd05f6875817c8dc310bc6a04693998e303c45087690c76454437085a90b9e171c6468d1500be45e489b849d0d261a3a370c6ab0d161a3424e82e522f23232061c0050002030c15481810ad20c94172923319391b562b382c307a6001400086ab0a02141c67d8cc11a1216bc4708d050daa302c06185690d16463c34646d587a61aac28385010fd6322402f88a10ed218ec8a8913722f21274234868f1a061a4e15f862f03fd1966009800f05c60572203cd050b4a101a2b3c5e90d26159c34b812d0cb1159e2b385e88d270b0c690867b093623849ac417d9a8e336c0be8c188187010c061465991c234122f4c2c30b5b33ec0968d208acf19ec61b93588937348434b8d46880f000435586a9208e101a217c62f0c4a2d1a203cc2f0ce10cd60968cf6800b0b0c002412d8ab604b20f1c0510c8203ac5c3412d8d521b42002c1e3025a000499c8b9119c621f466291151d9608c4146840508c60b141608487178a303c5d58c4f01ca05c404c80050e221c12152c33517120fa45c241e383c60fb41f482a483c704b45c483ef03c632f2161c0010bc904b60968179080e331c0bc8001058621f2203c12d03c61aac66083bd085e335a1dec69b0d2e32844708cd2874f1a5c69b439d8bd218fc30342a583c62e120f3c6971739078e0008125824a21f2096c08107de07340f1869116fe1aac35683b10afe172428084f90a160d4c8388ba1171a00041a3834d07c22dcc17a82cd173204b45bf41e381020fbc2d285a10ad2161c1d382bd24c6012c034806b16e62dfc5c68b95173a2db42d887db173217a412f81e307f22e820f1c1cb0c960b342b3873f03fd02060408179839a166c6764081800233ec1fc8d1d07c230b4040849b191a0b343ed8d15025b096c511408187f20d1c1a691bb05e9000604091bb00020a9404082131712338c1f78cdf02f232f2000c1e30cb2020410982a5025a338c1088ca5077a16b467580012421078e09682a50d260ef2096c3bd0102084410981cd0d221694096839d01d6316434e8c40825b0734040869103ce078c2d285d10cb20ef410882130daa04b404082130422073434885a50ba21b54280834725ce313a096c06b025a3084027840724221dcc658412d8d3a30d409682f30f8a48443b98d368dab195467d9351194d196636a82a50102084410981cd197a328466386910b4a196236ac2a50102084410981cd0b4e4d2434885cf194a4d4c671469381d6311a000c7c505e600040bb8c468d231ab435583b11a99196634e8cd2854b0a941dec081042220e45d241798102084419f834d02f23b2a152c3d301020844109833f069a0a941de93391d9633ec0bcc485090e0adc0bc463d867e0d1c2ad839b0d2516b63569346877b020410982a50d5a0ef42d485b50c7a34521dec081042608441528cab00a60ef42d285a71a32331c34c802f1a3a33ec286849d0972476c8e48c2c877b02041098211054a32ac02983d30d56140428385ad198e00bc1de8d190d323474286849d23b61dec37c80770fd612e40b78c2c877b00bc0408213042232ac35686ab0d522c6433881df0562118c607817500ee1bcc87592c3077a3444202861a8b5b0204109821119561aac35493490b9e2c8c68e42a581020a949a485cf0b5a1a7434d8d0925e2350a2d6c081054a4d242e78211193232da152c08104220a9463f4407805e1f0c3e290eb05e628ac03a840501ae039c0708bb7233e2f82152c4070102) (ReplayFast.packedGroup 6 0x463e802d0b5e16240d793630d0607948ed91532295079611885d509360fb40008c7d005a16bc2c483a903921aa4341867d23b61dd488987bb03b617f41468b9b1a6506be3548681164903163408a868157005467b807b05c60ebc1f685af000231f42ea86ab015617a424d86430c8a350416a8d3281570fb40008c7d00a649ec5ea802d0b5e1f0c3e087c522264544179879323b601d4118823b093a035c6998bb1085202aa00ac3af035e352c03d86ad0d560d1c1a68d0d03ca08dc69085c323d616648fc8c3b018a007c2bf8c19193a0bd43f98015174a0b341e7816709a6201a11bcd0d03ca000463e858904be306411b872d0f9606bc6a587db1a820b1c212829117a90b1e2ea916509350a460008c7d0b1210142118d33047e0e7212fc00118fa079468691d5090e15a42cf86e31a66101412f8bd5006608fc0ec82bd0e5a2fdc381876c84bf07949078d0c846f000463e80370d561aa40ed849f051a0b846a3420580f614041a3817f0d25079668681e5040a0f8461d42058a020d1c091869283cb336c0f28d2107de2e92100c0dd0de907960008c7d19b600ec68685c323d630ec5d2928f23222fdc69987ab0e620bcc164816b18c506be1fc8d0c80f701ec65c81af1812352c34c8d47169234320d7ccb900021aac19f86a9069a348434e93591a1a351c3468c730ad2122203dc1af03ca33dc741807b1a424d6425a8d0c80f706bc0f28cf70ba201ec1a3834d1a1a0f9432a82ee83cb0ebc0d781cf1972000463e86ad06a21aac19f834d03ca34842e2857f0b2e16642ca91a11a8e20ec699824d052608ec53e41e587a606bc65c800118fa2e9401686ab0a020d1c1a6850707da16240f28c3b05de168437991130fd60a440ed41e5835e0ba49ac41af857e32e40008c7d174a00b41a3834d193a0bb417583e719ee45fc39b91130016351c68682910972076c8eb85891a4101ee65c800118fa2e940168347069a01ec15f81e5035e3274175815500d233dc8bf87372226002c6a38d0d23ae0a446548d20835f01ec0008c7d174a00b435686ab0a020d1c031820100d6019c1028bf7035e33dc00f82371a420fb42d78651144e277405a88230ff508de65c800118fa0cfc1a685970b3246846a3883b052628d20f2c347069a0bb403382ee80f732e45d286ad0d561404283807b00d6019c67b8c3b03ca352c26782c709422904590820310760fb400f85991a4107963558c3c80f701ec6a5823703ca33da11bc07b1a96327465c86ad0b7a08dc39e89f924d230ec0308bf704be4bfc6a04237993a16f403d8d4b1972000463e8ba5005a1aac3b78d0d046e351c00587290c7627e49348c3b00c212e45fb869504be171c6a042378d5231cc8e58c0908c6336c2f58d2080f732740258cb9000231f45d2802d0d5a01ec39b91130016351c605806100d22fdc67b8bbb046e2c346a09185043d302e65c800118fa2e940168c9d009601ec39b91130016351c39e82f3187616840b78073177633dc03280e117ed2eee41d91cb1a192d2600086ab067e1aa41a68597177632ea244ce6d09120aca148c00118fa1aa414682930522351c94c8c18961b0d1c1a6867b05da453244bcb49112e2c325e8c45709a21242390c3af04a20934041872086770d2419d82b28deb08e437a4b45875e02748ba4a3394663b646cd81671d3928ce74a8d7102ca361a46aca3311b20c1c46a4a3386120c2c51946918d22249213dc3af04f60332414c013235d209e48381b51165208e5f190832249206e33f8b4490230a0c5ee480f8f321e1a3cac65b0a361e521cac359060a0e521d8c8e116d50ebe1d888230a5e209c40883af19d21eba1d7c3b11046151c5e8880f0762208c28b851510360ebc4144be5870e2f92602c30d223d30062978b6a97f70e0c9754bed91c24bba407c80f104e09944084be5861a4a2a5f0c67f20992f4e893913097a30ec492888228eb70e0c3ad47118a2e1fdc1a943b18e22156c1d84b7386a22dca1d8c7110aaa1c442a883b0979f43248994bc5871606aa3d3c7a7214d2efe1a090be97774d7c159470b86ca1c2a5c3cde3170e37ba5dbc3671a4d2ebe2c3803b21bd2eae874909297232e445d590610d323f825d5c6970d3a3f9a5c8cfe520de1a6c82f4b8787d2380a5bccb7900390fee26a83fb0d1d2de63228c4c96e700041264b6d80020d4419f824c968f0d745c948338e2642244194b2387aa10f2209c41307292c6696d87b096131ebc2a64b018fee437257dc1170931288e5118fcb1ba529561c48c1294a70c641d1464986f21922385c30d0e15288e7e883ed07de3f1a40cc3eb1b4519261ac8d0f19c10ece1a08178875f0ecc1d78611014643822bbc649164d15be141830d070e0baa1e0c38307810ec640c90a918c20ebc66c83b119ea06542bb856f0ea60fa42ee8d1e91e71a2c58d481990320ec467b83af107523868938546907b09fc85547d98a7e131a388c71110311ece1c490568f5708ec0c74757847238c2388c3af07621d5c3888ff483bb00ec0ee4757875e0ec42bb856f23ce17746f847179e823d341f58da08e2315dc2b785dc8e0b0a0c1b592e48def1f5c32346e186ca0e8236ac46b07850b760da88c685af0b7416b46b78ad24962348c1011261036606c80728b43013c2d0463d8c76454491881fc8bd316242ed45a1805a)))) (q (q (ReplayFast.packedGroup 6 0x4aac3b64a13862a1a3a4eec3cd079e1086210841508e6143a479c2ab24cd2296009800f02b921ee0cb8205246920ee4588905036624a241cc535247917ae26985ea875f149c1d748338a5e4bda36ac0390da920ae028920c904f0bec68d42ed89a20bb2405c3871809201e28f8bd0874f0db41d3460b8a52182a0d1c53d0345107e032934085ab107c16a47f385fa4b223f5cc1d1781048635481208fb70da491747c586be33521b8c53506e11b068af86c086970d2c6034793837631923b6c35f20d11cfe18192c08537000414d443f8a6610fa381c033250907ae2ca81ea8deb411c12746eb8a2e24e2209c4130a9110d621a87ae8d5b0dbc3088a128d570bf434e46378c6e3a4412c8fc48d3b09fc66845798c5e3dca2b8c0331055073640585790ae2073c0e6869c8d333ccc34c469d8bba087234cce4d04b6395234ac46125351a4e2a081aa8cfb146c32d925e8c27184c710823d04763872332c6830d4519866fd8f1502ce3b0a328c7f1263118fe31780bd260918de12e825b1cd5186e0b98d6882bf057c6e881731ae9057e0af81711d5d185630a816b02e23a5a30acd7502ca362a2b0c1910a760fdc2b04613847a08e479345fd84fe3db22f5c66d24c102a600c800f015117a61c493148b8f04c417e868306fa42822c1c019001e160a2dcc28306220ada2dac6eb220e16b61ea901c8b5714cc1ea84448b0f04a40cf45838a82095406481a88aff4b841f2887e8a1b18bc3c745018a8245b416381aa89f306cc419449b86da1afa244c453092910d6843912483fb00b402891c703f910be02680df02ee01ca1fcc063019d025611e809487cb020c01e82c6875f19b46378c96873b013421a434d80ca441a06cd1cf22d20b22014c04d00520362177c5130a910bb629f912885d704e40a18b4485c3168c36142d58bde021c20142c7875e423a162c3af17990a961d78bb483a70ebc0e94291875e2ef212ac3af04a908de1d79334845f0ebc87d420d875e1992102c3af25bd05f61d79186825b0ebc89a40c3875e15fa012c3af004901768828573080500d628d8660802b005441c803500ba16b201ac05d002a000401a80c3043a04b431c8a2702fa0834649417d80020144117825b18f2315c93d80eb179603b443d412d825a0fb46448cdf0fb605f468141e780a24a52061c0c300ba00d43ed800116fe08745cc817d8c86096c51840c5904e2532061c01501862e2402e812d0589030e01a80c316fe2e2433f86812365030e0008b7f16f62e845c4858924664d2c912403582fa46ec01a8ba103ce05f45d0800116f614041a38b7725ce194417192831732190c78f8b69018a030c2168b84818b00041a8833f049a08140624035a37605f401a8237068e140497382e30ca24a0c07580150d521b44354855b1a06190c3698235114908de00a812d189500d61f682a519be33cc11b803483cf0a945c6823703cd097e2ad84de846f1aac35485a3143108be285850109f2141c12c9342840b00045bd823b172907960008351067e092c2168b7281872e640008b7b0076161c35686a90b5648445d787c3080a43ac88980c3031e076c118861b0b3a197c5ce41af8c8a162c01d823b24b501ee32f81da80bb419400a80010d5a0d4419f805d0b8606bc096928f0bba165412681e51a0631c46448cff0abe014403d41e580022dfc5bd8b99172a096c320823b14f506be2e1863680f708ec5cf405d802a04b43569185002a017403d85e50d5214046818507098a0bdc36980ab03ae370418c831f035d075e0eb862f0c462bc20ebcae50c4a2d6a0d7c3d5035e096c64441af91ce2aec68d8ab2815710bc56b8ad080f7321c0008c6d0d5a0d4419f86a9171200b4028807b19ce163411d914b0e5218ec060918519d501ee2ca86150c2610a4125405d8a02141c60481af05ce04b426340158156348400a807b0a02141c0eb817d181206bc64e82e700ba131a0ebc0ab1a42005403d85010a0e079410284c5193a017600a8cf700be01740558d21000231f45d2883b005a16648fc874118322f5411c81d70e5218ec06086391a81075e0008c7d0d561aa424f81d70b06351a0f2cd4b00ba02ac690801519ee01ec0f28c3b1a1a08bc10a8c9d174a20ec8d49215183108be05585e51a4107960f2805d0156348400a8cf700f6000463e8351067e0d3441d85991a1a05fc8fd92150e82351c60c82bb17aa092c14a8239150107960558d21093a2c6c0d7c6ab0b821a2a02ec05d093a06bc64e850d163506be0558d2100ba06bc6a085bf093a1aac47941af802a08bc67b405d8156348400a8cf700f606bc0f28d410b6a01743bd873f040a495c64e420d8c5e293a102c5010a0e081202ed17907b2327402e820d1875079605581e51a410816106817d099d07962df86ad0c6d06be0558d21002a33dc03d800118fa294410a8c9d174a16f402f9179005a1dec39f86f903f64a441358b4a815734345d2807b015605f464e801519ee16bc0008c7d0a020d1c01683ed246615a42e38d41035e476c24e868f05ce1a4a0d7c00118fa1ab435487750ef2444c3e287930bd208c431f86151a6502ae00a8cf70b5e000463e8d4b174a00b402983ed015630ec2dc87750ef61de488986f90f8a1e4c03a82710bd102ae00a8cf7174a0fb41028d4b015632740d782bf26c506be00a8cf707da) (ReplayFast.packedGroup 6 0x16bc7af83d90afa12740b184df0ab63de2006cdab012a3cd40158f4900623cec02a83eb1ea60034794859b232d01560188f3b012a3cd402a80931e52166c10b8e0922ae3dc202ac0951e6a033c39e82f30e6e43ac04a8f3500623cec0158f490482085c75288a11eea327c4158e228063025479a805100563d240178c5b01263ca402a80310e6e1cf487582f30ef201dc7af816302ea05bc7528ee301e647ac8858f531eea45e489b858f0a6645548ee83f70a3211943d3405580563d2401780951e6a0fac7a98f5f23d64a3c0658ee28063025479a805100563d2401780310ed21dc48a886f900ee01d47af816302de035c0788ee323d63d4c8bc849d00a900c60188f5301ba4a4c77140dd80623d4c04a8f3500563d24017928f01972df472c403181263ca404a8f3500a200ac7a4802f18ba317c3d4917f1dc60afc065877b0df2037403b80751ebe3a940b180d7008603cc8858f750b1e4774231811d05420abc01880f181c23962018c06100624302065c0951e6a27e43d49179226e032c004913b1819032e299802b1e9200bc62d858b2586455422a85190f3d024e049809580563d242e285e5042608546d58f291e7600bc04a83eb1ea63d7c8f5928f1dc639640b782c90de6444c00590991ee902560788ea500563d242f282131e52164c6d582151e76073c04a8f5300a61c0c71180cb0de6444c08240cb80563d24017839d0b42032a082c02b1e9217941098f290b2636ac04a8f5300a61c0c711802f03fe063c0048231085247dc51a8f7107c6396204ac02b1e9217946d5802f042a3cec1098f29020a1bcc87591130b6607fc0c7800b08c6002411880951ee904160158f491b5600bc1ce81fa81e300ac7a485e51b5600bc10a8f3b04263ca40ba81350e620bcc1648e59059603761f58406812b46f47bc402b805602547b391f91ebd033e0068f2881973b8c1f28e58812b00ac04a8f291d96121c7af409580561e147ba8585008a02546d5802d1ebe121c37192bd080a00240ff864504761cb488987cb0f86181c2b185da812b024c6d583ed0195024e0068f348063033c0d291e88057025479480311cb2317462f802b1ea63b2c88a8f5f08fe1054695834c805736ac0498f671d4a00ac04a8f29178e00243e380e70582388a04ac0311cb2024c6d5800d1e6a3d9c04a8f5307da014c93d8e23010603b41fc4095801a18b479a4031812a00246d580e101263d9c0188f291d4a00dc0ff873105e619140068f3516ce38ec7718f5311123d7a04ac0311e52003479a80931ece3a9401b809504ba3dc42e585890b3e10b471180dd00fa3f8c11c85710e62101417983cd001e082c87f8dab04462d9c1718ee2812b36ac02680e101e200242168e23040249ec04a864307da003c7b887731ea503c632280d983fe08ec13b40cba3763d4a04ac58901ba01f410082390ae219142029173001100c675285a7012a00c43a08e22812b36ac2d3804701263d9c7528c5d18be038404a817502ce3cec7718f5f01963cd48e7873d05e64a441f689dd1ea612c436e40cb85c608440338206812b036479a80e1222a46ec7a987c708460022049cea5019639640498f531b5600ac070927d1e6a0034794804722223b2c03484631dc6059c0788b7d16ce3cec37982170e1e488414b409381963964752828f1c4600c40828f35012a44540498f28812b041479a828f1c4601f406e8599080a108c00480950dfe1c1c3e687310c623dc48ab821303b23ca2082c28f1c4616f40068f29178e44540048405047a1ce2065cea503ce01840318ee31b563cd40068f29005603c40b3804b001e3b2c23180cb1e76085c8f082970b7e0a347b88105251203020f3cea503ce3ca413c8f350466085c6d58f3b019700ac065828f1c46039c0f782808467079c794804704f23cd48888f5300be497411882331ee20a3c8908e23001236ac0738b9e846716fc8f041e79d4a003479a828f251e388c7a98093847200dc6d580e700a632b410a8f3b0196024a0d7c0f10bc5032e0ba8f5f23f23a92006cdab03ce3d4c01682331e9206bc7b385c31ebe19549478ee31cb2032c070800d1c4506be1198f490b2601440f38f530b620fbc0d784670012481c7b8423380a2079c7a982331ece109c06091cf1ee2495472c4427805a1cdc8898fe303fe388c216800885974a3c7a941fba51e3962065c25903ce3d4c0fd81ff00120b2c0658f66859701442d883ef0bda18ec3e040cb83ce032c7a941fb84b2014462e8c5f0e5218ec06081fb1ee216a47af8a1907be34ac98684270891003601d8259059601f400687288467079c7a9928f1cb20a3c6d58e2301de00b411c8233050320dc7b842338b6e491439c41e780be08cc0f38dab07d63d247af828f1c4608e407388371ee203045cf87370012444c21b82811ee9079e6d5823300be18f4711870301ce16340f3800922763dc231ec02d04660a3c7a485930c7a1bc43948769073a452c54d8e590462101451a463d80be18ec06086391ee108ce02f8f670b1218f46d58703046518f67b383ed1b5508ce71185890b7a017c62d8dab005a1f0431d87b51cb203b404180cf00c23b8c31e823300ed1f0601685890de21ca43e08075229609c42ed41e783ce45a47044a3581da02b2513c00f220d2866043841922551f8628b865d0fc243723b6c3090cba)) (q (ReplayFast.packedGroup 6 0x17e43234b7b83ce09425bbc3830c5e238436548a99152189444544018c4a2cea116c4010459277e00e89df24690e76429882310b905562e184c4803f0d9c141839d17b205f40aa801f25152dce30b903c96d314545fd4b6786ce34b2119c38904651fe688a87f90499110e296844296cb05f41254b5b8b3a0aea1edc5bd07b52d5e97788f4969f0c7c11049df8bf246aa05cc0b913bd2d2e100818c9693188c4734b458b2a333237ac6110dea42ca59ec389105e4cc4192839a966315b486a4b258042045a590c5cd0eed2c6e8b987850d852c668dd8cb3101b08844068218961b0384727423386ce150c3d98c1d0356052c63a817d04652c1672b80e11b512c0e0b78d6a8cf319e46d04af989e613fc21841d18ad2074256bd2a5049d2b468789199099510d621a854e8bd7149c2f54a9b86d64292058d1b101611b061e485a30d81207e045850e8cdf19bc40f4a8788ae131403491b6950b170c2654a818d022552213d3311301099e13389648243109c09044cf857a133a53ec5171335290628989929477099c4914a359d96093a40ac36f09ea117435f881521d915f60a085430afa469a40cca3514760fa440c4a3b9e9e0fbc6cf4a359e7e3d0c1f68d9c9457065c6344a27808a0612097c12f10bd286632e888e9407446c42348f1861644620fec5bb0b2607f2477c5a5043923b60458402854323b415048a197b2100a150c2a1114123b615088ec829b05540a6802491db0c2c18388ec914323c41848af891132cf4582865b160521ee5e1824a90570c0c51d48258c46110a343c4f524c9007e3448687003d20861bc839488e3196c23842c7858e2e1a40fc3c5250120763128b4e902f008422f929a8fc305143f048158c1a19da409c4030af615cc3464811868630740be480f828a2d5a404c27910ad1fde2ec87528fc304ec01247c7a5de1a043f947c397a62f8a3e0c681232a4bba19dc3690e4d0ae619d8b6505711eee0ef90ad049e1aec5e147b597ba1eba353c65f0d4d00368eb800c8ca7194c07d84608f53183430480c28f4f189c22147a18d022c72381c70313951e7e3408b2e8f231a04520477b8a5e2fb2310c6210ffd1de629085530b091dd613c8abe85df0d8c1774759a0fe2fcc4dc473997e6280a390cbe3137116de2db83ce85830b043dd46df85821b7a38ec68116511c3e2ec86a48e0f272c430870384d6258237fcf4b0de3156c7a046558a5a26e231ec861132a099c4b043a98752418a316c3090fc104160828b308c0f02cc091922a8bdb4bec10380672455178e5f28e2f1015176e96b90c925dd14ee29d8627017a1c7489245cb8a5e0fdc89280bd0c5e1d622dbc01308c1136e26d8f608b6718bc74644138616104a177d2d721ce0bba2d8c62f23e9158e31191f488cf0e0405e915c820b1a3c0824465870e0c34408443f8b460f22214c2c52119109e2f790ec87572c642a443a98dd220045f143338baa1a92160c81d0582207c412846508521ba41c2880106662024998868110250cce1d588210a5e1b243e8837f10124cc440942c58192031c012414f8192053a160c3a905820b1487287ff0665101e33f85b28667209433f90c710390b06160833308cd0eae1d58407103e20241c284668757158c2d8840710fe4b840598123103e109c3d086e9080e207c40b83ab087e20722d9c3090d4516c62038535103d0eb62ec869e85830eb41d483ab0a6a0b022d7c6cf074916a614091650d79158e2b188148b4f148c367855c880f20942d384071039169e4049331102620741bf84648103148404040958a7e02522d0c201004a0f1c249458b8cda42ca2c2c0150a1d160e1ef91070ad2003c1e6457f879a201a2bed357098d15c61e583c9001e498a0d2c2bf0349158e2b188248817102c407846c8ac70de4232881c8a03289c1e541a58d1e0692233c3ad0752119a23fc67f18d639d2233c67f1cea14d46354465a19e1c7c2144437870617d2214c53907520eac311843c884f0eb41d4867f0955103631185f4880f14f41d483ab2122188c3c84391872210321f2c3e505890b0637e82c087cb43943ff92e885831e7416043e38a862d321cec36522ed0bae17580b9016a281a175cae9016e27ca0fec2cd03f90b2e01f8024858f0b1c80383eb204d0b1e1f783ed1fe50b1627284e3058319fc25142af8c5e17d2150c30106060bf447742978a461b0a140c42322bd09e628b92dd25dd09de09f932d0306031c064820084bb25ac45e8101134107e612c805703f107360e6887a84ab07342c14241839a0baa11cc1cd0a0108de0e6857e84670734390422f839a2d12109c1cd058d08360e682c48417073412a4121839a0482102c1cd046d08060e6822e83f7073410641e7839a0812096c1cd0259030e0e680c2804b073401241d3836a49b202dc05b23b106be02388f2806f00dc0d741cf8a2e14b458041a58d0600aa09ac36d0ced01f603e8570823b354c11f8e0a820b1a0401540f18a2e1fdc50540dd8cfe00aa067c61f0fde41fc97c40cba5964ba204ac45709a21322049c043092d01de29486c280eb19fc5aa8e74806307a40e9402b801a3d9c0158f4900620fbc6d54055a3760882018c00d1ece00ac7a48dab005e00c48758a2b080a3d7c5428f7880631f0c3ba86f300563d246d5802f001a3d9c908839d1ee2396492a8f5300a6) (q (ReplayFast.packedGroup 6 0x4b42478cc5167a2f6c8e8448f8626029410b8211041a441c67e443782c6138415ccebf1bea05c47ad42138236010c247821321c213fc0d5429b91ee091414286ad045242cc30892790b4a028c57a86390f1e058c15c843701de02cc06a807f0036003c08b81f306260a6c24290e107ea261c4ba8ae706fe17d4502443791ee091414283af8d5a0d0c1b7839a857323dc12286ad0452028c57a86390f1e058c08d80ef00fe138414dc6151eb50a1647b9241048b0ae40ca89f10f1e058c47b836f18420e2468b839b050e18e494f8a4315ea09142f684370cda325c14d82bb06920a14125809f075e0b143478681145e3f0c12c8e8e848b23dc1b78c2105720e241cd89f1253e1e3c0b18d17050e0654354829d086e325c0868115048a1ece16280ee886f290c57a8a6514d6297c21b80b30f6629a252fca5f255a3212480c09f17590ae64f889010572294c49a42b9920227c447b878f02c624d4143c36f03be0c643dd82b9013e2c8c142828696470c645f3834320f10a1e14381189203246c3c78b2302c64d6c4804287992e19b43dd8b2703ce0a1c3d4820325a92c8e4f8929f0f1e058c9ad8b7d123527c64ba89f118421e3c6258b230f6602cc4c389b1139e258c4dd837b0f05312e3c789f1130e209c4e44c41914a19d2591cb23139d27c647b8c2106de27c261fc00f022d3086610899698672e1c2874c21939e09a44b1418789b2061a479c18b055a061209cc1430272079a3c7c78f089223cc4624c13855605e2479c8f70d5a08a41a186110146093c859836f0e4e492c86188f3035e03bc00790e10bca035427f8125105e2014596868f207d2fc61c28c4097a3086497182229753149c610478f91ee49043c74ba7a656432c1624b7d92c6208c4dd4a5f8a6a304a1b8c62f0e3d089e1af822706e1296690c80af04022e9a144c28902163bba47bc8f7139d10de4658a2f14b210dc52f4b7b96f605dc0b68d9096f737540b58ef696ab1a042ec8b549647232c48d8ae7870a424c4c38bf10ffd2b063f986c893e334b449a48f791ee2532481c223043219ac971490196e2261a3a6c32d0e9923f61b68ba891f720d4980843091ef09944b1471f990a1bee38f8b22844b15f499541d58e961bec11281d491eb19fc9648bf886670ccc11043718c5e0dc2475c0c7104a060a471c31704ed1e3e3c789b09197188c4dd486f81361f840c5478f8f1e265a3a4c4550e9232123c7c0bb139e21bc3c748bf81661e0a3c7c3790db209a44f8863915ce188c3c780b3265a4cac560868f25a521be1bc8963188226ea0eac36f03a91e9e05e87a6904b042408780248f1b179416340cb8cba0d84065432b915e04c445c40bb918e209405d88c511c622fc467887f016617a40cd849d11961e3419585391726239c3f7907f10dd1f4e3e98c4e904b02ec46288eb033621fc2f480b3118e209445f878d919e232c195878c904b14d429c890086570cac619478d972643cc3f7878d104923ae46388e3917e22bc4678385187e22d2465c8cf120610dc475447188aa11c21ecc7ef20fe23d205dc8bf181602ec42388f90752238a05dcc0b118a232c5e88c4b0336035c0e3872322a2238c47e8625070623e41fb8be30f1e14e440080b301761ba43eb843d11ee12745bd83d916f923de47d8b2311ed2dee8b681ad24260d0c0a8814b16f5302e60588c69897231c62588ba989f17643234c4b917e312c45a4b838cae2e0a625c3750c4a22bc61fcc3f1181311e32b92a89883189461fc3f7187d1ac60ef831920f21cbc3589200964714cc1fb8b22987f02f42fa4c378cfe230a61ac1e7049d30ce3c788c0820f041c97a4c0f972e18946074c2f85060aea5e8cbd1118d30b613788b2984b00ac8588f5c98430dbc3618c97195d307e1518cae98330dbc30685970d852d6e123821c91b309cc46c4b498bb22e0a465c8c51196305a47acbe31181233e3128b48919722fc4638b5b116a22bc1c1862510fe2304059878e90df233c48092e102a621bc47a4825919621fc47380b30a7220925adc8b50a76230221bc3f7086d175e56b834916b50f662eb85d907b1305e46388bb181709a445a46ef8a5e0dfc3428c0b09ca1bba3a2c37d0d061d12605c7bf0256302a08ec11d1b79304e0958685214d303e8408803190922168da888483ab09340ea86c289b7151426d4aa7954e2d8a606c97302022702605c68525e530260958683094918b633f862c980f2384602c7bf17f225525fdc68f01b92fde5fc895697db19fc91b45878702161a2edc62317bd0d8e1b185da97ab0fdc1bf840c9687180c5a144138a5e0de42094bd1916609bc45d4bcd8652235479e4bcb836a24225bbc52d16ed1b1629788e10d892ef65de87ee978f180c9574b6187062d82177c52d05dd2076317881c97831dec4f64bbda0fe2f8c48a4bbba43203ba546c5ff0c062a325dac54508912ebe3d7907f174b2424848895c9637188c4ae49ef8c4627ba410c0451635205622b88148f830e0c286467986fe1f020afc15f0cf1069624e81a48dab0704410458f8b1e1b52332c3030cc9161e0da8586973b145c5ce4ba1817a4cf25cec35d082507ee1b681fb0d7d2e6e28a895a97032e045644b998a2a244a5c4c52d13dd2e1e114822b0805024e04f824f222a024a5c2c967226624ea5bfcbf312c916c628a85b096fb) (ReplayFast.packedGroup 6 0x7c18683810e8a0e1c14181eb063614ac3da47458f361394289874513051c663d7907f17f20c320c3c31b030d0f064c583c113991bd64bd83c113291bbe1e0893e8d63145c4a8458784de21e20f5c28d03d5119601584650f21136e232870688cf17fc208426d84da287a0b4c1691605119624e8bfa886710cc21ac6410c8640e2219d0430c8a40ea1b1c457191d0a1e00f87d106ea07ac143843306c64a7c45c863f11810d8e457828788664a7c21981b5093a056c347890d0cfe04ac1818ef90632487a0f5c1eb253e0d8c00f87d106ea0a1c45743c18e322e5a1b1c01f03d60dd462a929f0dde2432151c51317d907ae00f87d106ea07ac1518a65119a23fc23388f885470a8c3f485870a2e290a151ca7d0b0e243a143c8c7181e22e20f5c01f093a151436c8286803f007c0f587d106ea24641b181b50546230c4e58c010ffa1fc41e087ad139a1ac449943c1a17e0d0418d83a3164624ca1d7c26513950d8e3e88375003e0d8c1d789190f5a10d21d7c919176a162c0eb8b7d07810d8e3e8801f0547272c132894a850f1d9c26d401f803e10145da41d3920e247c48b83631219007e0f587d115ea007c18d85310a8a074c4d9909510061e2c98885eb226226b20e9c9f524a20c6c29885eb03a60ebc4a487c3128d074e2f58265137a27142898b768343208c4de401f95ea1f4400f81b505ba425440186250a62230405e8788803f07ac57a92510fa2007c28b83810a624cf42a480bd0f5e41fc23281d2803f2c9c0d080bd137e2ed40519235070214c435483a52166162c30886ad050e1bd433582a316fa49e448083430a92067c15587af024641fc07e801f03a72d5c0e9909516552c9e0d080bd164d06862988381034242044018a54971314bc1d84af58fa20dd45c48af503e12e265cd8bb51712162c4834b9b84ca24725c4c52f122a1f0c48b4a078c5e18945034435886a26e25bec513104626da584c0bd128d2bd628b891e941b144c48b47ad8a2e27323c9c5170a2628320f5c7d106ea1e4c0f581bb123a09a40f541f196ee24520f5c54508662bd40f8831d25aa077c11181eb25c51e4e3e88b090f262df413487ad13a52df63e88b719336119c4c8479396121f445b88b7d0f252e0628989c48f2726f45c080bd136614543c94b81937a02f43c9851304c227142c5894e96fb09a43e84b718fa22c244c8871922492c261ba87d1121e1fa6134891c8fa3254c186c30d0fa21fa41b285170e4e1dec4aa49f58a8a2faa3f4c37513ea1f443d689568fa30c341ba87e912ce24242988b0912aa0e9c419895f0fa227b44b047d18a62051c5f2867b17a61f42584c31b0a8a2c241d9c3b30f9d2c26419877a8fd30dd43f489f5921206ec4ab48338a26257a3f4c37513ea24244b389570a621fa45cd85490f5e41fc41989608fd32c6c2a287e88e8b04c43a249f586ea24244b38965061a27d42f591cd06ea14c45d7854893eb151418685eb0fd2259458d8a4117010c36186895293db2384974430d86ea27b445a8bcb121227d41c38283061a2f7458447b58f6a15224facb7112a927b61ba92510a8a2df436d935b12ae22d44f6853106ee2e744b349ed93ea0c2c79e8b89173a0dcc4f6830f13a92df65da8b7d014618445f4892296fb255c58dc93b04de259243ecb1b0d890dd643e837512a6255c1c4907912452d2e7658bc2967b15d4664487d976a14bc43e9251167a028c4b78be30c5e200c07780b30f112cf649e826512ed2b9e45b81bf10a90bbe4cd899112820bbc4c94a6b8f4241b4200c62f08011e8633f87a08f131e2c3c4907b0a8d29565f18a6a90fb0dd49288bb515ce0e242a28a5510fa0e2483c892104ca24da593c9bd04ca251a52ac3650a8a2952573cbb50a8a2b9c3f48af5933209944a04ae78a5e266c28b83b113312a6e18192ec94d730044de487da166184460992788a5b14b42a347f5863221f21bac37512a60dd413489768cfb19fc5354413860219f21bad25106ea2ed420988eb12aa2574296838f0a8a4bbc401878b0fea259c611913112bd1fd697788030f1614b428b854688271fd445a81c1071e1514611895f0a26104c1ad87e912751fd645a81c10fe90dd61ba9250883709a449b4375871e151436c837511d6106c215c68f0c7210ac307c6390d1e46040eb906c885719fc836862f0c4a26f220dc38f032a2e9c2a1932911f6043c1a083370686134c50281e90576106c04f86c12281106e0f480a10fd22a6c8a0860f0856106c63348eba65a0c4409f814f11d50dd61ba8bb494d718943624a698cfe1e7a1bac375071e151436c83a514090dd61ba8a6584d2231a1bac375038214bc5ce8a4384d2274a502c26904c2253a4f8cc050e4123f63908bcf135d23ee5d3810f11ef05040c247f58f5a259a33ec6830cf91fa6294861111f91e6e3fa8d070f5d164634287bf255a16423c7c03d01dd1a8e2698b4a8c5709fc1bd906b248518a632e86a30fba1f7c3cd87f10fd117b61c08d888b4314942d0424184820a2411742c18c5218ac16041ed83da23ea247cde91bfe0fa46ef4437867248b214dc013001e0582142c045079909160089138842723dc1b782450c2242cc14292790d5a0d0c10982ab0735084e47b8245050a1ab4114822b06860dbc05186110a522bd431c927921661e3c0b1829b249603bc0648213086e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x88c10c85c521fe018c07785dd0c1648621d8c2af06d234b40788121030e171c5cc852f07622f022e3c3690c1607d40f8c011001e00fc96341d382422412078c1d31292074c2e385f503e214c40e980f112a117d60e985c7055e0da415781d30cbe1f1c49f8d2d1241171e0c3893c8afb43246004525a0fe42444a344c7940e27ba221c7ef141d06e648e81b910c908f6221823d1c49110e3ab8f9483a7110c15785450da24ad40e98531098d074e15784430a8a1b4409090bd03a5131e49b87111271110e1578369098e110c15789c50cbe1f1c289c9891a5a24da221c1f1098e0abc1b484430a26260c69689308a270d7c298819104fe1d6c4af4443855e0da428984431a5a2e2449144438cbe1f1c22144c7830e25dc4b88513098d07c60908a0d03e22422263c52f07621f42221c26512a910ae3028b4286e7051c84f41ed832204c40f64353870a1032198c823133d0abe31082af02420d4a17cc5c70eaa0902157c42b0c420e144cc853106e604840c385450766264415784e70c4620043a985f50dd2067421e83d50662134c36c82f91e2a051c4bd442b8c4210aa13bc19904ed10ae090890e86e71884090837287670ecc15743af8242061c485435386a615321b9c52f1482151c1a9c7af20fe0aba198c91903762652157c9911332424448742778a4a143c1ff85a084c3134c22b85430282131c8dc85cd032a1aa463b83fd025a4a042be8331188a0cdc03b424185fa1a0c3874121824249420bcc17f02f107b617e86830c55048612081ed02420abc3078276848307b41ba8121055e09843288bf70482301213bc94b11fa25820f6c121055e183c0f6827706a60dcc12086f486e72a2455f8265165d0d4e09082af0c1e09dc0f6838f130a4cb4059894b13720d4c4b0427784ee07b409082af06e64cb41208991016625041a9895686e7255449f8265131109de090826186f214ac130851511c239d2130c94504c2256a120c31504ed07b6157860f03da252c1d78960844f048c14441ed8f7e1ff43f88241057e1274347812106ea07b41b9842b044e2e12215c121048207b41ba82bf093a1a3c1b48d270c721eb44914373936a0da4693892c83db0afc0f6898e85f325a4144c2fd04fe19e2120c12106e61a143df87ff10021d44374837504fe0be416782411276096c12c894708862512120c38f057e1bbc0f6c5150ca90486157818706ea07b4090860f04821dd413c879116510906157818703da0484295849d0a2e238438c41ed8a4a426c996814f027e238c27f80c704820a240f6802504023f62090c2af024210ac4e6860f89a61e4a215c12112ce0dd424e868f0f2e089e4cd89bf12a2262c33f82fd044e24e418f8cb482431e6c15785450c7210ac3d88121105e0da4693893282431b64090860e8f6310ac31c83750a8a1274347860f06d2349c49387ad926e1a143128d390f8a2482307c68f0db229aa215c2af0a8a0e3c36c842b0c1e04863548525032a0482215c545071e1b6424e842a826f0ce409b479b855e151458d879b0f5a20bc1b48d2714591eb63548525032a2b3436c81208f372c6c2a2879b06d2349c491479b893a1a3c31c86d915922b3c33f93208243150c994814109a6115c26391a718ee0cdc2e681208f2f09844a8479388ae08923c8cbe30ca319443fe4767915218bc311888c8e8b2fec430471993e230144b046f5a65a4cc40598b37159a1f0459c43538f820d4a377c95b06a709844c742af830e0d4c28989490a2625c428989b722d613a41578a41105e0cec4e08833044e260a157c51309ce0de437a89830dde2704157932a8deb139c99682af81660abc41946ef89d2089c41946c58c461b1233ec80910cd19562958c0686a719f4377865514aa1ff43f886f5138a25241a989c68deb29543fe87f106ea282c4a8826513a51956417833b0caa23844f846ef905e25844b2867f10f91ac683f86b08cab14ac32a46b1a5de255233ec6211282266413289568c43281458d42a394aa2dfc4ae428788362c6a0c3c28d050e0a341ba81870546144c28b86210d6219f44fa831b177e1f3a33ec5450cf91ac6146830d0546144c4a48265170118862a2838f0376188233ecc2314f9188648f8c23122d0a8e151828d06e9187e14d921921fa02ba2c8c6210f7d152634086a488e31b4495a43c18c4624ba151c2a3123a0a34186867d003d0ece401878b0a5a26421c0c1310b210bbe14682868547067c0f5c53113d9067e146801e830f061c1468375061a2e6c4834187833e061c151828d061a29f413086b0833f0a341868381267a02f40c382a3128e09845b84187851a07ac151801f093a061c28b8fc10781061e14681eb0636061c18683810226067c091818285470a340f5818705460e9c186801f093a1bd413086ee854707ac0c3854506360eca0c3c28d06ea007c29582a3030e1e4c38c8548830f0a8c8b58187051a0c34151801f0a5615243d887f108e20984177447192a2252430f8940830f0a340f582a322d60c341c0801f0a5612742a28549033e1ec409181310f2e061c07f8fc1131611c44c142a3851a007c1ba8745061a0a8c48b4745851a0c343a287670a26290413089488ecf0a343a2830d07024cf405e876704c226423b3c28d061a0e04584933c8e8b0a34186838106da007c3a28d2d0ece144c4984767851a) (ReplayFast.packedGroup 6 0x1abc0789331029d069645a83d90349053e316870681e319f442a40bd80ca01a491540038922000a052c401098d028e20387dd0fbe41fc3a582990d91000e051886713360eac00181af137e0f944bc80a5139a4cc41828227131502961d58003038606ba051c14f24a20ecc05e8375014602944c480f1139502961d980bd014618e41ba800305de02944aa896101e3089c18240a598021ff431280a501e226143479181129634e45b040f1860a048c13280f0814b0e245da800306d2151430886ad073649e41148325042e029410684df0865028e1ba80a3104e070c4c040bd8766000c17783ab05ba0e942528c010ffe1b9c05e81b5121a0bec1d5868107631fdc35240bd80060eac16e84a51802200c3c588af076202f41a984e70a5912968a783aa87670da469683b3266224cc0e1892e87670eac1b48d2d0006487a0a7c52f1332216400188bb07ca25a40a7897b12ae129460087fd076625045b084e90a8d053e1d5854500064d6c998814f132a26444c6910707aa151436c84df203d0f9600182ee8767491c5da43ab89ca0ecc1f283750756259a272c4910766214c1f283b30d5e13941d983e50a9a25843d793310d6113960e1895c898f2b3c3118ac8894b1ebc3db907f0eca2f8c36a899087b3145c1b0865d07b21ad2248c0d724a111c6001925087cb0ecc4b2924d17490ece9268a548763000c46043ab8a2e14bc1d543afa102200c73a43a5916e06d4485439590ba02f442943818b8a0bc21bec67f23010cce135827114290c161c49276835f06bc46441a7a20e1b7403281a6859f082c0d442af8202264a13bd10703d7019407741cf89de10f20e1c6390386073c0518375093a000c2a282af03d6259c368862704ed0abe24e868f055e189c33f84df20990abe413895483d718e40e180030a8a053c0f58627055e0da4696849d09be441c80c83d512550abe24e80030a8a1b6413bc4df209d07ae4ab83691a5a248a0e7c0a303820dd41bc83950ec61e2c38441c381460dd44de862d01460dd40e189d31332209c1b48512838714ac1828359038216cc4b240a386ea000c0e186af0a2e028a0e1c1c30a56127400188c7117630dc46086c50c46431c27287ff100643943c486070949070e5da800311920e3c46385450db20e9461641b980060bbc48541af836a247a0d2c2ef116d028e05188c8833f281c26389f2830f22fc99540a38a562c02031c527092a2084248401f94460e4c40c400380c6000c92980a31312007c4e985450da20e8c13c831b12ed028e00f80630006494c051818712aa262c2be9318830f028c13c801f0006151436892b51271028e00f80030a8a1b4495a83a30636249200fc0630006494c00f80a313121a040d2837f25de00ac4e587ff100620bc3a89081123a32440e180b304fe0bf416781f712ca436c34c40a3803e018c00192530372028c28a8b691502152a00fc0630006494c0e7801f13120df434092ef0ffe1d44373818712ee09fc17e82cf126e07dc18f8332830f42fc18d819f06820e043e789c4803f007c0318003039e494c0518515030e2fc43bd8980830f0e144aa818703a5028e0318003014614c4929895b135625fc40e80bd10921e24401401f8fa2018c00180a3039e494c0d78bf112de007c28a81ea835f1f444b689ab12fe18fc0cf40a3814642cc3089279035e0aac92541cf80c6000c0dc891d176e24da0dcc063000606e40318003051a2ed40d7c0a3216614a430883a524f21ab431c924b072e08a418f9267035e1794077800f0862035427f8805086506e61ba890b217e0d0415789048007073c4ab899900062da4600898f100606e43c5899114fa153a0e7c277039e259400185450dae26f431c857884ef073c00181b9136625942d889bc839f09dc28b81cf04ee14540dc81ec84ef000c2b1826912b9070e4bb8063038626cc3e885cb1379070e2c581c317022e844de400380062ed20e9c78312b906ee13b85a0800710140e980030a2e0ecc00181bb06bf247413489088007101400143498d0a164216ec2dd12390c3630a8e9e85f314cc58742af9646294a151c349183d0a2629a931a83870a341864099893a16d204bc197102d000e031819b0146074c35780d70462058c2a286d70c720a244cc81c31322255c39286270e0238fc04c8003012d0a260e9837506c2145c32e86b50fde41fc15141d383a6263c4d981ed84d2256a0e9c1b9039f259c4e98269133506e69238062830f06741444121a1b2132a031c063024225440c3893d039e251a090c1b900c6253c09089070a9a14943d741b980c60abc4a78369128e018c1578121120e14c40c3893d2122188c4018789033a1c9c078c289127d018e92882af0a8a074c23881d3055e0c7c0dc80f1030e0da42938d2d00c620d41d782f912ee26244e581ed12c90be61af82f926110ebe2698457031a226c24842f984ca258417c895486bf09943e841d383a606e40c3892506be24dc37589390c020f045d541d3855e06e4078818706d2149c97e85e503a624dc495892f0bb2188c8488f93100208ec37b41d389a624ac497893303d60f541f241b9824224740dc854d0f5e41fc2978b6b121106e609081d3121209940dc41d383a60abc2a2847103a6151436882af217a0ebc09089e304f227620e9c121123a03c4157836903a60c7c69683b100c7)) (q (ReplayFast.packedGroup 6 0x197417e894b266224fc1bf86810bfa1fcc3648faf0e9d0bf629a867f0c510ade2d8890705fa20bc15b42fd929609f42d889070a26144449f827f051a16d4668812325c225040ea91b510a1070e95f87be806b144c2ad827d0a26253c01a92b31296250c2da85d90b8e01d41bc8940806b09f414685b1120e144c4a480352662135449f88b302361a0432f81011dae339476a40359292253c13e894b0a6a0bf44598101129614d413e85b1120e144c0e18035128217a44a842fd84fa16c448385130a2224fc4a182fd0cbe2d222e3c5b1120e144c970812304fa4acc4a585e90b6a14d433f862912a109f613e82b78c42250213ec93d04fa4a7c49f427d8a2616c4483893d0b8e252c33f853510fe4b84030812307120dfc3df87ff0ea2439437390a71292147c13e90bf116509f615f836502c6302439f866502ba114c13e8657021a0aec15b87f50931171e2d889070a2621fc0598541032a4cc449f837f0b8e252428f8457002a253c28783f5081a251a2e3c5b1120e4cc449f882f11660e242e386e08b971a041bf865b15362f5c3a687dc8b8f144c3678951156e14e44a345b58b62241c289830905fa22cc288893e8b6713548f145b18b6221444a7826b127503f609d810b01f916c64a785b1128a251c5f8893a8b63111c289441ba55a0a221d7c67f08350dde1bb83af0e25149e2938601094916862b48c808b2315f453d860515bd15f630085ff14e505d651981750c3636020bac1751d2a3a4a2bcc9450c0226d22b1c94f178e26ca2a7d14517fa2dd40b38c1a86731a3c6eb42918cfe16b2018c36b06aa0a44018809f067115367aa8dad07d63d2a2a5c1e7004a093c140804886730ce4608454787be3a0c659440b8a32102a001c0031195084e00182128177000c05d4125800604922a2c003162514ce00188d28a63000c44f452f800627220e2c0030389071e00181c68a5b000c48d452b80062d02294c0031189149e00189e88a4b000c5494517800628ba28ac0031439144e001894c89e3000c4d244ef800626c2274c00313851396001886289bf000c49a44c7800626ea252c0031421128e81d92a7033d124659890d888e3448c84c44278006261c29f84d1084e25ec23885a7131511c64c08003084e25ec4c38491121a21fc05984710006261c223895512fe0e0c3c144918006261c2388447130225fc2ff897d2122188c3e9447190ae09ac4aa442784d2255220dc62307aa0ec2203c999036624721f2cdad02ce3a9a1ecc99b0366247a1d9c3850c4619fc1d8c5330d9a1ffc40090e50dd2073c25143aba09e11a482a43a5901a17921bac33724910dc6001898686b3000c4e843078006258a182c1d50603000c4cb401f803e1d4a17dc6dd220e08c688b818483ab08c40ea42dd8d1e16b2118c2310c41089e4e28413131107560ea822705ba0bec4e682fb06021d643f74301800627245ae8447135d0bee183835906f219fc73a87fd0ffe1fc4373870f1352197435986450d410b76001897503aa089c4b983791cea1ff43f8897906ba2e4c17d4227844e0a6600189ce84f3000c4ba422792ee07544e583070da60de433f85351036271426b930720aa3f7432e868f062e29b20eac22700060754109827909ae25dc14c830112e50a6612a8511220e1a3c16e83790cfe39d43ff86e7053216b44b5427992e6000c1098279060325dc00183791cea200437485350426254c4b7890b0f4e0bee223896c84f3095428891070d1e09e458b82dd84d22ad213cc63906f219fc73a87ff21ca1b9c13c82990c4640c41ea826915610a665838afd06021c3a13ccb11162a2c2c9628afe83ab07540018213088e09e44e589190a7a0b7213cc30704f20de433f86491cea1ffc37383b105310bbe0e9895a8533000c1bc8e7510064204183821309ae247441e89bd1312259420d85ed0246427a13cc2790532268a16ec1d72126200437489b912c21e9c4d7429984f2272c2ec82dd0532188c4dc4299860e0a6484942dd8bb20c1c5048739257e1a9a13cc30706f219fc29a86491cea206c3ff86e7076227120eac1d504f2272c16e89cb0bb20c1c1bc82ef219e0a663ff86e70d4e270213cc30706f219fc29a8e7510361ffc37389c50e1e09a456941d58006084c29184d70c72095488385110d1e09e40eb829905ba0bbc0ea91811a710bbe1348ae483ab1764183837906b2433c3fe88010fae09a43238abf0bf209fc0ea42dd84d22b5214cc68f0f3e413213cc30706f219fc73a87ff0dce09e4134828b8e1e256213cc67f137a16b44d34227927a089c00184470425089e0018213044e14441bc830704f219fc73a87ff0dce0a2c134870f14e10a2e5508a9d152e2a2c1b88a7a84f32aac1348a78844f0de411389e713d619fc73a83070ffe1b9c38789e4844f252c183867f0c924ba43a987ff129e1b9c38741c39036252a0e0c00315062ab45058aa4837f2dcc32b87a50c2e40fa0dcc425205906d60da8a670cba28da0dac65b0cbe28e20d7cf171d1206747b241a580062cb201ac4550069053e14590f481e309fc17e871a80070eac00181c108e2302a001c00308e20eac0d281b501e2053c1ba81b8829f053c0d2862d035e2584998827912a906be13c93190fde41fc3908be3084d053e1d581a517960eac0da8bbd263103c61d581a505de2b9c27883ab037e) (ReplayFast.packedGroup 6 0x66c067829909ae07541d38113192e19b424b844722e60a6c0c24191827a231a0a5c9c5134e0de429a814b0321064e20d8e748323115423f41798d060b720a5c3d51379033e4e98299093a0e3c46381d502960bdc067414b871e12740ea814b0622033e98980cf1389052e1c7849d03aa14dc0c88989044e04c4341851f0226135c22389bd134e26cc17c851d07ee1e7492f86fd0cae122209ec13d06ee247209ec29902960e2c349813d02460de473a92ad1071052e4c48379025619fc73a87ff134e439417c89bc827b26f41ea89a6820f0de4083413786120bf2092c53f09aa169a05ec5230935027610986d08007084c36886390006027410980f91a2e0e8c05e9033024a417409b9067027a085c7d0823b006904f609e8516826f16848c8412587da384205ec0bd220a44442d0905d0c8a419a055d00f20ba0fbc70840a184de00d2047c08f015602761808269060d023e05584490156023c109812501420274105813724550496055808f042603bc0928137858a20bc1c486d109b204dc1d0412581f202ac31c8003105e0e240d3808f024a0f1c26c41258712084c0bc81ab15f204948c885a12336345a092c48f024a0fb41f59002824b408c1f78fee811f02ac109808f105e1b5c0018639209d023e055808f04261b44092413d84ca1452092d2b5217a0e8c50981250295023e05583050156084c36b80f911d6064c0d2818d213a062c079810f027a1b7410582c5045e4ac4047878516950696055844883270c74092868f029706942f290608157052c01381c3088e0954288802700b203e420086390156441c0c984d70d1e1e8482d9031221e40341f58e0e8387135406341938c72009c02c84010a22095488380f90d1e064c5f08b3883271a3c148868f056e2c7207cc0f909e2052e134805881f313c4013898c818f4cc412a932b028223ec11280c715a2117c01288f70316010c190821d251e124426540ab804e176402c82691319009e02c802701562edc0c940ab829617640e28389004e41e42f492e10386310407c861d0c7202ac44b820681f34b8443f80c9038a070c0ae80f90712031c02c8541032a147c00a81930fd60d9c22388a0838718e40a585d90712009c83c85e900b2070c44b861d02361894103c25d1d9d052e1c4802720f221fc06380c925c2081c417814b041a070c08d823903c2152a11cc19300b1070e00a81c2840f01641c18625038a009c0c9838920f221fc06380c925c2065468b8367176e0e6c16c8bd905ee310400a86390a82111c05d840300ea1fac28f8557181a3afa0f6cdff02e23b1a0e2c059004e34b41b38192804f01640e28625004d07162ec892a804f4b840e280270a82426c49986390bca3d946ff824102ee3f7c17381ec804f071431c85e510fe031c970838900b21a3c01388a50472189410382891eca3b1c6ff817111b90a262ec8a50840f179433f81ed0056383c76885d902e2236a0f6c67f20b5009e0e2887f0192081c1c481a70c72031c05992e100b2035c1058027088e1a3c2f28625070607b43c18a57075e0a2a0f6c1ed1f8640c482d8e0f0b7a17643fd41ed8cfe1c720e2c389266221fc063820d105e17942f492e10a82065422380ed038a15642ad8015038607b4144839b037e0d9430e4289802a18e42f280b307320c9414484030a1e12f414591df22be10ca145ca4d147a2f5452742898c7215ac14481e915ad0a2630c843283db12fc409850e838b4cc4417923f22c20e8a0c9c265006902fe8af8a3480b302fc0c9801500b2070e28f887f018e03242a081952662115c223850f080601742bd85730d1a0bb202cc0bf0712069c02c895d12c218e44ac83d50c46156c80c4059832602fc2f4838900b2111c9598d170176069c30c86e103862bac56c8af30cfe071457041c38c7215f4833902f03ae02ac32183d514ea1db45594193817e21fc05981c3088e016405d895d032607b45ea8adc83db14e455b419392aa064c9988960838702fc2f489668327064c4af40bf80b207b405f8379038623a447383af11c9070e4b083790616070c03a41ed958a02fc566867f088e2b1c56481c58c461bec86340bf838a4cc40f68acb09a202fa0f6c059038a090499881ed09a22af45718ad305fe2d545f941eda66207b42138abc83db257c223837908ae25744ac82ef0a722fcc05981ed0ffe06b44b386e700c6195c34083ac838b01640e28241888e02ea0e2c95703262584998895505fe25745f986810ffe1b9c14541c38bb225620c9c95d0a82070c0c981aa83870e2c0e1862314be25520e1c0591169064e091867f05124ab486341878606172a05fcab90d0218e4052904d158a12442ec903a80b3111c4ad851112aa18e44ae837f00b2061c45f887e80b30fdc29c862306fe070c28c81630336035c5f98783100202cc374932b087a01644b087490326314c0e2870d017d061e311837f0482061c56642418e3e2b120e1c95903862b8c4ac81c30a222af41bf83af15da4cac22380b30f062b720e1c2550a22135c30791070d1e070c55d8abf182a16b20e1c639056e2b9434081c30e1e090417b909d15650ade3408623209909f626a88fa83db09f43fe87f103d909f61bc90cf04f907b65a381ec84fb0d744ae90f3135500d613e8513006a16c448385410c4225042d3895125c2048c15b88b30b6a))) (q (q (ReplayFast.packedGroup 6 0xd140e69235003a17e412684fb193e085c99786771a020f7c326918a80eb084c22386a909fa14142848075091610fa03ac22b0452084c1e3836f058e193c27e80310cae0bdc096808123be1c5c2ea85e51832436410b867705da0934127845b013e204403a831703aa08ba03ac213025a111c03a80ba845708a410983c706de0b1c3278031025a111c35491bb054a19dc1df829f04550a9622b847d05471b740bac18502e90a7e1e38c1911dd08ae8dd864f0a1213f41908329054632bc1a1822b06621b7423e81848457142428291e5097a0bd2114c213078e0dbc163864f0a1213f4018812d0102111c354866d0d820a7c15682ab0cd609341278343045208ac07682a522da0b5c2f291df06620f7404b854a85af18e418e82fd0176089c0ad84bd0e2e0b7416acebf02e237d2163c4fd0062084c1e382898d76157209ecaf1027a2b3a117c639014a1e84826420385aa100c04580ee80630f1c1b782130ab643b42fc801d0c1a111c8b28551025a0204354863900620d0c1148b87038a0214240913f076a03bc8f781ab01aa15ec032846109aa02ec101822f07063842117c2891b4d080e05d82dd0a9900c61e3836f0426156c87685f9003a1834304844722ca154409686a90062135404b82c7013e03b416a824703ce1ef4287913f061a4c3403688150f520b5c101829f045d0b1e1e3836f0426156c87685f9003a18242a884470d52092c07782ab102a23b42874031810200c4125827716de0b1a018c5f9003a03b416a80310352143c108c481227e0ed2018c5f9003a026c16a850f090244fc26e84610cee006c188838d006104b61098447078e0dbc11a86cf10ea136498a860d06861fe4096809f05aa091c108831f01570f042f280810c7202aa251c6390945084698a8387068a0d0400286cf0bd2020405d82110aba14fc0ad8227055a045c267c01b220e4ac2159cf1102d637d2108c0050d9e020435485510a1e120489f91ff09ba19dc98682b30f1904b61b78213000a136498a8343070e21d430486390d9e17a4223824b01de0aac2bd824524ce0c7c10b82110176045c0ab82270aa204b42688815265e3394267412d8d1e09dc26e85d3025916e62ec80808b6b079c5b245b1a65e44120d0c965034224722d0c1df17a115fe0cf812903ad15f618b85e48af7008400d80d489b3084c36783a284bb0f0417c4115822a136203ac25d06f201d2112d173044a0f322bcc2130a25155e1e385230a25000600091151d96105463b43d587aa02022a1c67f10c10b6616c88d689d723c450144a9a3be02021dcc3b90101129e25484eb094d14ee1bf8ac087c7054c62183e326ae41ca051c3090cfe14d405144e386fe138a29bc457241114c63228f6882f30e3c0bc44e386061a0454d93070fbe138c61544ffa0a64104278c69720a9110e76a8ed70d2e3b221abc53d070a421c83f8c9b0d924ba4091867b012a18f2198d1070032006c34a4175844e02ea0b4ca3302ea05b40b440f989fe1572040c08112221d4c198408189e202044d480f90bd242ea040d2cd131a0d5c4888389010225ac83c892a81034b344c684f106ae244497081230102268c22188bd0a221aac4be4443a59a2634278835712224b840918081026e268a1abc0811346066c3a98357180625f21abc19b0ea602044d192cd131a13c41c292e918aa1ff4401907f117a1fc484083151936048c1ab89a109ae062a1abc081134619fc01584550d5e118c3ca844325ae43bc07f896b06ae16e2198c33112b10ad676582b481030204298885b12221d4c3dc89a68a634b344c684f1046a13c4223899d010224443a989590a76267a040d2cd131a14dc29880808a6f4b344c684f1266225f441788bd25c2048c2688187134114c6278802704690206278853f0102112a083c5350cfe0c2c083452b8366213228bc3cd26160f2a28ac51304261b4495a84de8a27359c2724401880225da26cc66d225d119e28e84670eba2d1a265c4d5030900c60e68030894b1a041b8435584c600d2046c08d06a903262a180c917dd126e1c781d485ff0bfc295441b883602ea247c613006912265e3857888ff05ac6bc44658236120c95b44558ada4d3a20dc11b02bd100632e865f16c50f1e2918212875f4c0c84843ad875a0ebc5108a5a875f18042ff8a1a875b26cc50f860514d90e9e00184a4864b0c942bf438382e205ac74d43779afe05946ca42af855e25a21b5c76110cd0c96403804521150b861e4915f05c10ace18c82b2861b155425943058c3a046c09788911d6105be7828fcf02de379217fc0031ace14c20f4c36b120207a42eb824a85fb0c3c38242f994c236144f0420d841a26ca11cc23912250bbe48a81b3132103e607c89a685bb067c0d980a484ab20ec12a42d9861620aa162c36b185d0a0e15d8283064d0ade46a8bcd1d6605c46ec428b9dbe0a2c6d24291915a153a145c1671d410a2677081671d4509764ca88f512ad01d60d98075123109563478464847306cc4c7422f864e0aca113c615061a36840b38eda844b168c14b420d8c4a188c56d420b8aea16da103c2c52425070e0e18a46838b0d3c61941c39492292c4ed8bf1144906960ea888883231354067c999019e272a0bcc60f03a9033e0c882990296135c067849d123a26f428882551312441c0bc89a6819f04f40a5849d071e) (ReplayFast.packedGroup 6 0x21c05482ca864b1a3c22b853f0a3e143c0928b31217e39b4403841506490fb685b8f5c87d700ac79c869b1ead0fa629f812d08950f1e84583c181ae136a1c1c3330a2a0ccc1c184d507820ccc3818a1301b90f0607583c10bca0a742ad8e0287830ccc18f8382877726640db891c86a3021c1a8438d871a36746d1822b1b3d0ece13882730a490ec648a81b71321039e0748da101ce387a074c0eb01d2353a17fc2ff06670ccc1d3c99904d6255a199c27301550bfe17f851101ae20bc61892e10e0e048c1d38355066609c401a433392ee1aac5614263866628c41318a1e874f0bfc970812301ae20bc3838389186214445db836707360bdc491826b12ee1a7452242ff853209cc28a82fe84db09b41388273142d09b61368a4a871b0e347a182431e9d0e3612582551e7d0e0e2ad83a286ef28ec4944357863a17921a8c41908050cd612283cc866314fc63b430d813a113a17ec00f079d0bd61ab875e85e319fc38342e182d63da2082c68f1c2205ac06e810485b71b3c52942d784260e9c14c42c787aa0eca161c53f0aa60eaa159c62307610aae26a849a855316e443242a58d0e2cca151c51f05850a7e2dc80ce81f313dc07c429d8b7224da144ca4b10f209ac512408187e60202133c3f1010101be037808084ab0fbc040425187760202125c3ed0101090e1f5808084570fa4040412d89a604b2114c38306ed07161a881c4844b0acc7ad420d837a14aa05fd02d017d064e1bc819283f7155c0fd41d5897e194a013c027000502f605e857880b3016400141d38aae48120e6c09f10dd06ee00d8c3e830720a433a417d888a13b4220416f84de09a450a4169949617fc523414f92ee15dc54a4135a1da04d435e412d88ae2a1c8db813b0375031e089831b031902e605d84d7221d02ae1338998810b37940bb8fce80eb01d405c89d480eb02d405b8a2880e301c404040638b560202024c41918ed00c68c6852b10b100861098049004200c409680630a8e46ec1a686dd065e484c0c582f104a9018e1e3836f0426111c018804900c22084010812d0102477c60c90d90bca17742d08bd10b8a16fc0f0807500c602ec33a816f05e20a845a9406383aa0292030c18d02be02ea024c0210062084c22383c706de1aa42ad855121da1afc2fc8609003a080c2878481227e0ed423080f7030605a405d40218062084c22383c706de1aa429f80210ab6135426890ed0d7e02ec2fc8609003a025c101830d02d2442c08c809f0546092c1a186928043084c29f8031088e0f1c1b786a90042115c03181c5053e19b43fc804916320a2465740498102131486c91de80430f1c109836f088e0b8429f80810d520124010801b012e28ac2b5857300ba17748ef4049842614fc1e3855d006204b43548061018e06340c58049054605143f0886f039a207c07740618062084c223836f0176106c0af8119013e010c48086bb10f50126109853f078e15741b7844705c200c40968081018e06340c582a3097a047c43791df0f761792018c12d0426020422383c706de1aa401886c30d7e17e4304860d0aa6156c00e82030a1e02141708115027e11743d48049018e01840c284bd028a477c0f385e501de085c1228b6480c30204151811f063a0aa42f291df07ba16d2024c55b088e045409f8553010202ec0248119029e027c3c782a3049618e40598343035612f403a80a5041a0de405592d08093020411384bd23be1c5c2f2914300ea085c0e980ef04960124030817c83a7026c04f820505b904fe85c822a822b03dc07d8174810b084c1b783c700621afc2a986c30bf2007435484470c12080c287855b0c1a04b4192845b08b202143fc8497022a053c09f824a829f0aa493f413f8c72027c07681e7022e0a7409f82df00ce056c7dc8228827f081c1c6830f05b6179441d8c24822b1fe42fc801d0102044c0ea811102f6081c0a7924f069a26642ec84a2810b0f1c1b780310d86084c35f84470c1a0c942ad812d01020d0c042824301de09dc059822522e6208408a82450d26074c05d808f03aa04fc19a8a69167e16b459d41d38c72111c0e982b8845301640674225888e0c942ad8081016618e403a81d3814a08341bc80cf015709a40e94075a03237d41f58ff8806304b41098081088e0f1c1b786a9006201d414f82290cc619b4128853f0a82154c87680ab010a03bc13b8245044a4ac2055c5530a8214fc04084470ff2124c15184cf01550a8e122878e815714fc22387f90aa61504281811703aa053c8dd8277249e091c4cc821d0155053e04091df0bca0c5c0a7425180ea0a7c114866d0062084c22383c706de1aa40e287f9092609442fc86090d76007495c850f08060044592425180ea0f1c018829f0452084c223836f0d5207143fc84930cda04b40408ba904a2093410b809b013e477c15183df220e1b7419791d30ae6006c20181170a1e427c0ea87a1014a34ea151c2a30ae60f7404b80248547441400d8a87022e0dcc3bb429f8426111c1e3836f0d5218342d290ed049a154c0e24229878e084c1b7844705c200c4114853f0a8208ac99782ad054602048ef87170bca0c7417e80bb02b61852115c0810bba0f7c8ef4229878e084c223807500621aa40e282290a1e1574109844706de1aec128824d01360aac1df84028453084c22383c70d5207141b782e10102)) (q (ReplayFast.packedGroup 6 0x180c2ff840515522a341ad88070c461a0420d41c9a4de10140828319002a165c2ca81d30da6165400b85990ad615a41cb924f220a006482484032619041608284050ad207249478441094e1292262c5590b09129e2ca8b6d168a11242ca80170b32165c2b58569100e44149498351222e4c340b281850175110620281c9094e0414220848a894f4a3c2b48021094b2eec88241c9820a122c1dc84050b3216542cb81c90c061294109802110ea201c547826914ed12962458405020a0724220c5ff077216642cb8449100e271a0e4c5990b2a129c224418f8426156c91d4105891608542ca85970ad20414109923b031e156c1ef8348831f15a42b6868b0c0617ec0c785970b2a084c91d855b21a21904826418f8b2e1654109923b0b361904220818f0ab643447cb418f8b76084c2c081c9031e1ca436f864b0ab6434482544418ad20f7c86884a4820b122c2cc8595020a1b4c26285ff13361b4c2ea864104d215ac2b4863508822bca262d24f072d129e1a483a98ab60e5a1a4c3491be504162028449063e122c013831302b6101405d85990b2a493c2b4856b0c6a04141d484a702d615fc70244a79b1e090c78441058bfe1904112855b020a3c82252cdc704863eca245c299046a0ee4067848b0531128e18e849a891716642cb848a89233e3c1218dba8917201c4e244899b6212246e6414f8476053a244c39304760a4c0a78977240241e223fc995036624621adc35b16a2180c5514471850a1234234c56905a60064882428385060ca222aca4b03662782222c243204d110633f841ba0ba41b422a90d887e719fc83043f18dba06121f7c4a922e60ef21f6ca171496180c52341c787da39c2099c19d02661c8c0e343ed9ac2090c73c43eb9dfa3c1c1218d8c87d31b7425443c78cfe39d495f869e826304c43418f191e0209546c943c585021aec95143c1a2d200a21ded039202e092c6f943af9bda09547f843a99b4a3d141218f50874b36b47a5839b84863d521cbce0b205e090c80540f1967e27f459d8b1f159e03c44bb422f8d1e08ba1bdcdf306eb3fdc12a903886e31b8c1aa435b8c0217fc54c435993662d7c3028aa0811b023428743559be60d4e7fb83498486405a196d025200a090c70043078aea15a435b81348603196c271414b829618e40528b3b07aa40c216bc32305423f5a169c56b078a100a145c563091200d20b2c28b05a605c40b28d8e85a711fc74c42d186b600d2080c10112150b2e8c6885884ff245c0d9899284e3031c28f852104e20f2481691a50ad203bc15e81a284e309fc063852104f202ec94f8557266209c41ec82390ab2101c8208fff0bfe190c1159049209e481c80f427184e2031a13fc27f061e179213fc0c70a4209e405d851f09e613d40af8ca322221f64262868905d20e9213cc0c709aa051c188818a84e315647b042338ade0f9c40541a389e613d40d14209848637620d1d18f0989031e0638301060e09a414c40fd87aa129a063c0c705ee0c341d140c783461394063852d07120c1c26f907904f20d5416584e506e2145468b8529104e14bc07e8233233613ba0d1c0c70a5a0e2416582d706a60822063c2cb06e20b4413f82790af20d64196853d03364aec3fe87f125ae13a41a481a304e214a426980c683470b2c1b883070a7a4aec40190810ffe1d4425282d304b2068a1a4c2cb06e214f495d880321020c1c29781310692096487b42d18a7a066c1658371060e0dec25292bb0ffe1d4416882710a2a14a21a9d07909bd0d1e1158dce85970c1c26f838706260b2c1328298865709941834325826e059405142cba18a00d2138c371024e14b210dc5b90d49032e46088c70a52032c12088c304364b8413882c7108109061208528819714a405d8447006a20fc294821b25c202ec2d78707118e22bc05b8353075e0cac46484e701960e1c4589079116d086e461821b1181098e0ad8bb10712009c2a08bb284370f5436e821b04be231c311901908d230dc80e421b8dba0f5446386230c7240ca104c4a5098e0dc413c865d0a7214ea07ec4c707520c1a06ec2ff01ba06f449440dd91b2237a054c9930772263a024ce6f04aa090c73e91111ced0006024800107060ef2024c2ff01ae0342000c0490706000418f80a907da00aa054c491063e1a3c4079199044100066b38049063e1cd41d186cf070602a4015868f166231cc32687770a7e39b428f8457187a170408984930002086a054cd6700920c7c1d186cf0706035c33d80dd015203f419f836507d2187207ec31f101e14fc1d186cf07360d1c1f4912304461694338845d220a131206ec0d705e102a618f83a30d9e203c238911105d901266b38383009200ac06e8125015203f41f585df07d903f66b3812505fe035c18d861d0595037602480dd0e0502a61318d670a3e0d9c024838301ae0f0429f809508ae04ec07e839b06860d141a3850f025a02a207ec0d71ace01241e082ff01a2115c04a851f070605ec2fb83c70926168c3a040498412359c1c180d704c61a3c59890db17ea049407e804921de0c942f3831b072e06d47bb432585fe035c85f82cb836a034458240498d1e049429f851f2566115c024850b16da1de490440fd97fe2de451840498d1e115c959851f024a14fc287832506820d0c1cb80fd0152012420b837481530d9c904924b049a) (q (ReplayFast.packedGroup 6 0xc03b804f000e038c02b8039251e08542cd85990b2e15a42b68db51f323dec017924f220a4a4c403801b001e3ba4909819d0fc605ac7cd808103de0c5c8668f96810304641138ea908d6234203bc00300be013c00380e300ae00e410a859b0b32165c2c084e50426041436d838f063201dc7cc841b222101de272821300761eac11d872d0e621d1c3b782750786096423185451f75000e027800701c6015c01c928f042a47ac03b802f009a000c3d5809d0e62058c3b782950ad2059c0d4816b0ab63bd40ee90d11e41000e02b8077005e00e48f5804f000e038c94782150b36000c2ad92131efe07748688fa08007015c03b802f007247ac027800701c608542cd80031efe3bac3f188831f45000e003804f01c6139414c80030426166c2ca84490db649e418f832b018901de01c91eb009e001c071859b0b2a01dc6de8d830ab611240ce829909ca49e410980030a4d01de2ea803907a602043c087e50efa1fc48f5805705ee1eac394863b00ee156c2458d9500b61a9203bc0570f561cc43b7823b0076013c00380e30b3616542c084e5042604141e1846309c20c7427792790381001e0278057007208542cd80070182365c6cc87ab114601da060c0070b3603041868f2a8183013c070804d00ae00bc00387ab013a1ca439881630c761dbc02780570072085403b8f370ab60a5203bc5690ada2a7c0fc85bb057e1ccc0154007809e00e410a859b0ad636840708f251e5e08ec003917b1eb5017e6fd859b1f3a013c10a80e11f7a00e42b5823b000e45ec827404f80724a3c0278e510072013c0e4807700be4a3c10a859b1c96393411d80070181072694785951ca5013e02b8077005e017c01c928f042a16540278e691cfe47ac72387e311060022027c05700ee00bc02f8039251e08542cd81c91cba399c3d591eb0e623904179804f02d601ca0eec05103b9072603b805100ae00bc02f8039251e166c9279293039212c406081a903bb096c32081ef0e8606cc4f941c99cc239140b5809c818300e4949807700ae4a3c2cd888321a2398c7248e8f047607f203bc05700724a3c10a859b0b2a165c2b48d5b1ab2358c6b287ab0e521cc431d876f220a1104025858f018207746aa405f80724a3c06b805f01d62804227855b1abd017e01c928f1aae015c0178039251e166c2ca8e4b1ca6157c3d583830e621dbc14a855b1cb5015e01c928f0b32015c03b805700724a3c10a859b0b32165402f8e5f1ce639947278051013a05ac9498e4280bf015c01c82150b3616642ca856b00be3d147918f2d0476001c8bd8f4680bf015c02f8039042a166c2cc859503923e147d3802d07a617541338ff70efe156c8f587d505323bfc87c86468393015c026805f007208542cd85990ad20724016809d03fe058c0b587290c76097c1f38e17096e3ff47d285bb153d097e7768efb153e097c2dd84b51e0107267c1855b23d60a642728ee70426000c0b5819d0db60c7c299409d805a29fc0ff405780724a3c10a859b0b3216542b58db11b7e37746ae8d9d0476015c0718b9f22f6377a02fc5991bc600e4947859900be01de0758b0c80bf017c10a859b0b323eac7c3823b000e072202fc5990b2a402a01cc599066601dc2ad805f0072376a02fc333007216642ca805f1fee156c22783330ab6027202fc3330b2a16642cd803900be01dc2ad86f11f0603ac11d800721a23fe203bc5950b2e0a641a4807704260da41b783b309c90d263688333807216646f185950b3200e480580390b3616647c385950b3200e402f802d03fe1ca431d8e0903934344807405f842a3e9c7d582151f4a156c14c864121a63ea201cc2150b2a00e4121805f03923ec419990d31f650cce32082990ab63ed20e4c05f0072090c2cd834921a60ccc2ad8f91206607247aa43498692434419943498b2a017c2cc83a8866700e4028805f005e090c2cd85950532114437987371c1240a41a487310ede0a540b1831f066601ca228c29900be00e401782430b3616542cb90eb22260d248158f8b052a127c0c08eb686931eac3208f8c80bf00e412182150b3616541a48fad1f121eac394863b1c12434c80c403980be37942cd805f1b6616546f387ab0e621dbc01d803903020a542ad8dee852b1604228405f807208542cd85950b020a5402f8dc31b5e37140c0803b0f561cc43b78451091708542ad8dca88a31384231844f020a0f0a14ac7690e5200e42cd85950b02110414a803b0f56076c1e18df3051a118c90142959b6e36d414a90d31b710a5632082990ab636f202fc59b00be00e431d80c121a236e40eec03b0b2a16048688df51c0a06043d587310ede11041e1846309c2156c7084039842a166c2ca8597052a00e40ee84911b92381c0ff8deb0e5218ec06090d11c190a566b98d6f1ada35e402f803b03fe1ca431d80c121a235ea0eec45108d6166c2ca8db31bce0a5411d844103b911462358039042a166c2c0844107861da43b8863b0dca127c6d7805f018243446dc4441880a041422543db80be0f6a0b3c4b107bd00de2358167006d106e22782130db60c7c18c85450376125a1add23b031e113a186c55b061901de109807708a1078e8f2832e839308ec0f14105a4de041418c85970b2a074c24583b903921b4c2ca859703a617fc18782150b321754868835b168a03b431b896686b7) (ReplayFast.packedGroup 6 0x31a13cc4d7018d09d628f80c684e31504063426d8d9e031a133c447018d097e2ae80c684b31564063423d8aaa031a11dc553018d08ce29080c682ef031c22384a907de0a04950842d0026089c03080ef105205dc0ab42158d6e00840e842038bde080a109c5d5086508262b483ce83fb000442741f993f617fc4fe40578542015a0fbc5c903bb07ac88241c9870e41f439341c39b423d341218f40838336546d6816d1bb1068e0329108830308641108043263905de17382ec8147275c4f183610cba028a082c3150da5040e1dd886481d709b401a858710c900de06380eb0896041426a814703160c5407580370da642cc44240eb820a13540a3844702060254075928c820713542238147030a1b8c0a3814f09aa04142238037031606142548311062a040c88b91050d121b4c21b829700421ada082c14702ee053c06384d52566111c59982a509961b8c1388689222e04120a7c5e5062e000c0a7417782ee4acc2894177828e031c26a8b33054a132c0c581a304f21a2488b910482070b94081416f89aa031a0a7c0510702177204ec6e3079a0b4c24640518bca000c86c4037818e00dc98b809d029d00de01b80510da5053e06384d5028e23cc30e405180a2031c26a8147030a0dcc47985e50f0a445c9978105a20a12a2028c0c7006e014429f852308961aec0a38457012a198c334868901860ff431c87c880a3031c26a853f006e051c2238051012a2d34075c09d0d124d5c071d10501de0386369802124310146063803700a2187436780c709aa111c21f80510c3a051c84f8021265e42641df86330a2212a415e80e105f24b6474040e182de070a039ca25142a09bc5184051818e13540a388f2806f031c95985b30622038430e402f89ae37bc01780e31fe500be0b18255005e00dc8138fd30bca000c86c85dd206e17147da805123061cf4179838300e500de0c08eb902fe3c2c26b8255204e2dbc2f28f9106660c7401b85dd265e40d2071c1b905023b2c7c88e2d205e08fc127803481c3148c59940c185ea34c204ec4d1028e0c540c540778006179202fc5a51cd9015e7f08fcd04563f4a029cfd304123f32027cfff009e37ea026c51f090e11cc242917c80973a0c1194049a00e1114701403b80b228c201cc5e500061772016c30d2015002e8078007a066090c7084003818e001c8dd80390006166c2cc800b0ab600b401d804923761904025824321a240ca025d0d11c21012637f8fcd1f0e378c0bb809d00a63fca01dc55b0b2a46ec2cc8396805b002c2ad80070b2a46ec2cc83970072219422389b30016156c00380030746165c2ca835b2376166c2cc807b005a102401d8dd91b7a36b41c98293029d00ee03b824301da38b2016c4471366156c1d186ff09123f34024817709ae02ea005c0072376166401680570b2a165c016923b0b32001c8dd803b0006166c1d19271001610140308371009217fc4cd83931fb9012620284010aee2a9c1dc8049047610ac1c98f808093196c557400b800e46ec01c80030b3616642ca859721a6002c94b8864805b001c2cc85950ab200b402480eb0895002e03e83530016190402990188093166c2ca80ed168a08f401a402d8b32001c8dd80c10072000c2cd85950096111c8dd802d1bca357c6ed8db51be61eac39487cd0c6243446fa402da376017c1a981770176062c0338049009a0274016404b8b2e16542cc80c10b360384005804b009a0122070c86521a201f66f986411be9002e01d805f02ee002c016cf8304863e22005c02d14fe002a03dc07b1c2501de01782431cf63f4c7c88f5500161cac21740398b3200e403e80e101ae113c08291bb00ee038c50041059b9639ac06f8f3681c301f406b844f0ab6157a03ec03901ae113c22585210b3216542b482bd00fa0384082855b07f2059e7d682431b8504160708569057a00e40828fb50486372a082c0d7089e16542cc844b0a4203ae03e83f881c3166407080d7089e378c07586fe81c3035c22785990ab61bc40758dda8183368437f82431e99020646788c680fb022c041843080f74044121903480ef36b41cd86fe80bf37447e482431f9d015e6d686ff009f090c80f403b9ff6406c1218df6807307dc003c0030b360862001c595009e000c00380e101c63692003c00700724a4c2b491050b2a000c0278057042a166c2cb85811b8a3edc7798fbf1efa00bc01b8ead030206ec14681db0e620bcc164816b1e61001e2cb85950b3600e402b8003252611042c08007005e00ec8228f1d110600243f18f6a8077015c2c085970b2a166c01c8003252611040278007005e00ec1e187690ee218ec37c8a9f059216ec00488831e1e05ac7ac403b8b2a00e402b8003252615a4882846308d600ec78780771d3100ee02b846b08c616042cb85950b3600e400192930882013c2b49105000e00bc02f803b1f2a3aac03bc1811945017e39487310c760bcc02d82c9001205ac4418f58807700bc2c0807a800f36dc6c78e071be600ec441800900b61cdc875911300f60f0a001c05701021eac394863b0476000c02f80770ab2013c00380e3002a00e494782150b32165c2b585690b02493c88292930882201c909807d01823bc46148e19153e0d442dd91e51e2503060ce80c1018a05ac5c58dc31a9e016c1a891e51bf1031605d84471081030618e82308103))))) (q (q (q (ReplayFast.packedGroup 6 0x744147902d008209e41f741d184ce0744186803b06a907461338397042a013c017919102ef380c1219006825704ac0938918825304ac094890c82930a4405d40e380224c9a070c38b029210a201dc30d007501960ca82a500ca0d341eb8d2a8077112c0bb80e304da074401c861901c200ea0bbc0e304da074401c81770951038e071844a84b70ee47d2825b1ff1038e151821502ee12a415e80e282ef17e488a915f254245cc15381750026003c225803b0546085410e801d220a0b8c0bb80bf18f50b566fc903f04964072153d2a100c105de12c830d04760a041e2920881c30af48dd8b5b01dd00ee186823b0bf2179401d844b042a02fc00e8203220a0f7c217806903d6115c03f818b0636038201dc30d02ee0ec41d6817701760c34950844b042a0bec881803b054e0b521d8c5e50952112c0a8c215057a0f7c882815105490eb62f2830d1be202ec7ab816b02e23c3475d92a1095201a4225821522090bee18682eb042a0af4077842d05f636820bbc44b01761794186823b0bf208541018177003a10bc1ef84bb220a12f45438ca302e90ea641d85b904690e661348876867706dc4ab43179b423d5c17dc25507510bae6d0824b1e990a9e31292d88547085401c403180621592122c2431be908fe678838720f908c60fc8623020508b62c681d9047e1ca4396863b0f9627e431291ec8403039441f41f9876221720fac2990fc212fc0d741f385ca115c22581f1882a0efa0f4c2eb10c907960d7844a83c316e4081412182de04820e9c39510990736127848e838b17cc11641af8466066485a417b82de1aec30c89df02c30a640b04155853200e4028815482f3115c204416980720144542416184ea14da09dc4c3037d01fe0b78145046101ae2c88af6807f00fc0b780bf053200dc8828573042a01ac09d8141097a058461a827505ca01fc0778a5906a20664217407f883e01fc045842e807f05bc05f8037220a15a410a805f03e600fc02180ef11ee09120b0c141027602fc1f3806902c244142b4821500be07c40f941618b620a648dd9105043a15a410a83c9186a058419081be82c30dec10e839b075901ae0b080bf00be06140c580f1220a1734035878f06420da41224161828a0614078911682130dec0bd80bf227a0c6c85782a7021e042415688fb03a60a2c127872f20ea16d4076834f07ba309c369863713aa0584518410b81e202fc0c2818b065e042c18d82ad03a61b4c27f410ba22e441a078c0bf00be06140c580f10226042c8e98321086608d2085c09516420dc2078c6e3050a160c598809480bf03c402f818481e302fc02a817b07ce01a418e80152376441436e821d0ad20a6409d84bd222a09ec1bd8409265e03c40fa801100ba143c2ab828a81e309ec0f081e7004a03bc045842f09fd017e05f818b063a0c7c02f85750ad217242e685d1050a08741bd804303ea0084339806b02160dc4103834d0936266c078816103f101ae17d811f05320454264405f817e44140c5831d017e006400d800f03d601ac10e911507be017c08f416186f6084c32081ae80bf0a6413a845714b20dc48dc802100bd02fe2549115017e088c18e8317063e0584371817b0836126c11741618952445405f821d04460c5c18f831d030a019c0b0808f21fe26642b48179079105862549115043a019c09c84010022010488080ee82730a6c0b083cb022a0a8a05fc4a9017e008409c83f906760be409284312542061209cc0bf095204e41f783bd0022289c0208045050203bc0c6816906420afc03f4169862217ac14d808f019d04e625480bf004217e409c818d02d2325c21f81d282d30c8401b849b07d904e62ab86a90dc61e14410804508f610ac19e823b013a143c045808701dd02fe2549115017e018437192a1213a0ef41d6824f0e5e0734862849b02d2266a05fc4a9088202fc13a820104760e6409c801d07de0ef40888041241203bc0f48457093609140478998827302fc13a81e5222a17e412787410136168c1698139030a11ec24681c5067a1fe209cc5f9049e05ec09c916706410e66100823b0952110405f827503ca0c5411a8399011e18e43fc834f170e07142468457030a0a6c8b984328403110410084a9017e0e0427e827507de0ef40888041254607a494e42018952110405f838109fa44542fc824f01da1d04020809b0b460a8c100817b00da488c27f44418c320a2c1de4431a3fa187c0774393a12e06fa100c2010545031e1c9931f1c51030606080c6805f00bc06340c5818a031a217c4c5018d10ae91d80c6809b013406342c38586031a155c2ab018d106e94680c684fb09f406342a38546031a204d239018d0cc619880c684c7098c06342db85b6031a05cc0b9018d03e607c80c68803145c06343fb88ca031a1fcc5e9018d049609280c6840f081c06341918322031a1e1cb33018d0efe3bc80c687671bfc06343a98de2031a1cdc5a7018d0a5e14b80c6812b02540634381a572031a1b9c567018d0bb617680c6813302640634237846e031a1b8c807018d0dbe1fd80c686d34b840634005800a031a1add30d018d0d4e98a80c6869321fc0634333905a031a195d16f018d0be643a80c685eb45b406342e5a566031a164c7db018d0afe28880c6846b08d406342a5a426031a0d6c1ad018d0a6629f80c6852b1544063429389a2) (ReplayFast.packedGroup 6 0x2a46f281ef02cd02a61218fb91abe027e21d8ae8812340641228ff880fb01040e890191ff2090c03e407f84be0e041da406d80ae00e42df85c30ad201442f2803d008201b4090814f00fe0e0495a800b03a2075c534814a80ff0104133830d022a04fc0c4818b09360c7c117406d80ae00e42e280ed0b8601b415285bf00ce001401e804104ce090403f830d022a0d5411281e705160be416e407f80fe090402b80390b8a03b42e1806d000a00f4284850704ce097c26e84810906116c35e816503ce0a2a03fc24100ae00e42e280ed0b8601b4002803d0a0e099c22b8a2b02d2079c186830705162f240b2406780ae010401c85c303860c341d24057800a00f42848507008203b402b824100fe0c34033838d07c234ac8dd83df220e474c2ba801b0d32118424181650a6208d409e406780fe0c3402b8241000a00f428485070082019c1ad84b3013e0e5a033c07f061a015c1208005007a03b405480fb00a61af40578091017a0bd431c838b02ba019c067863700b102f61338239080e17fc1ec40af81da099c1d182350692098c16f815907420d9c90c40538a12141c029409180fe0c34002804101220e5a054c09100fe0c3402b8241000a00f404f816508ee137204fc04101da0a94024809b846a101a024c6450091024603f830d00ae090401e85090a0e0f841ef91070aea006c2308483045101fe02b8241000a00f402080ed06f6097c254807f0dba474c15282250c8208d416e831680ff01042548267022a115c25e8bc902e901be084807f007d015e002803d0082099c02b825f022a12a48dd806f0122026c23086dd065e05d4085818b08fa10dc14b81048137010425491bb04ce12f401b81750316017c08483208123010425491bb04ce04545a7809108ae12f40ba818b02124142048c0410952099c88386dd0216494c90c406f8ada116422e813e80af0104186806f0aea0cac02b406f82de09e4186804108c2006c8838057805e007e0bb822b0496378a002c03d008203b413380d70076085412f8057003e0e3c1d182350692440c002861906ce01bc0b183c3065605fc1b7838d0016075c0cf85b90262071c1f58625026501be1338619013e085411a80570082090401d861906ce0e841c385090a0e0244172848304c60f7c037409195de00ec2848507076a13748ff835b00dd001601e82670076097c02b801f042a440c0768349074614240208021000a11d489f859d23de0b2418d82db24320904882838d0752071c12e81ec80af099c151401f84ce00ec12f803d0a12141c02080ed003e00841248247013e026c577809103520bd40a880e1059e0ed41a0848109060aec19180568123007c0108267007608542fc803d08a6010404880a907be0e34057838104820bbc1ec8239080e119c28e8561121d02be133821507be00845778247049200ec2fc845308c203dc2668041071a0084048915b015e069403d40af8042099c12082ef07b209fc11c840708fe119c28d86b90ac227da054c01f013e099c01d825f007a1424283804102de0b941ad84b3048247fc037c2290719007e133803b007a03b430c801f04be142428381ad0352084435f405388ea1fb200fc04104ce085490c9105071a00ec12f803d0a12141c00f82e50702120c22d824102b208a200fc03d0a0e17e4133803b04be186410a9219220a01041c6850908a6014c1e1806f0152007c155831106960db40fd85f121e901ce1ea802e80df01041c6826700e601bc4c9801f094624c2039c9b3006a09bc59b8b3507aa16e47f5406f8122103c28c87870f3211b432b80bd093626440c8804101da02441fb85b9038e3fac66184390721014e048826704820bbc13f8239080e14641dc841107ee1e1c20587990cae11bc05e803504de0aba01ec585003a17e42c2805304be0cf41a28199032a0104076826700de00841a98297243202bc01e81750926018403980390bca0554997830f053501ce13d84a923761dcc10e934500e501be0cc826700de02bc369833d069e093439a82350c72084c5b7801d0c82344a037c01d04ce01ba029c585003a0cf4133830d21da014c037c09f0515014e2c2833d061a0d141d0834f0332065413380af049a014c172838100de077c2f2829f10763132037c30d00a60e042c28197067a43b4020806f022e435c15340538b0a0cf41a7819904ce02bc1268197061a43b41a283a100820bec12081190292153c1538b6f076213740a682a100a50ec60ef85e485f70cf41a2830d07420f0c17d81df0bca347c14fc33d068a0e8414f43ad84aa3d2a17dc1a50c3a3512153c585067a0d1418683a1032a010413382410292451c1c682fb080d01be1c08afa8083099c3a0902d222a0104216856b04ea0d44037829508e6161419e834f054e113217dc645003a1612171c195080d01be1478267205a0b8c14882410e8215ac1a8804107de01bc175864503fe0bec00a824b02e233742468eb485f71d04133902d04ea0a3c1718291048201041f7806f05d615ac1a8864503fe08d45c68b8b0a1e115c06741ff846a09c4203406f8082099c14782e307de40b43a08291048244540768df100de39f47c9901503fe1ca43e6863121a240ea171c7410ad60d442b4842d222a40b4882858305320b9422b842f067a0d3c153c24d24310a461338279017d074613386410c86)) (q (ReplayFast.packedGroup 6 0x46ec7db81b91c620a6424e8cff002e08cc20a850f23ca12f40048f0f059a016c39d873d0e2a0bcc69180291d7a39fc0228209057901de00b805500b101be441825680d7441c03583de80db05bc13c832b220e01ae2b482fc80b302ec13c816f0a01015611e8295082a01542c284ad0037441c1ef801b217100b62ea802d06e900fe01f90011bba092c7f6403f807e09541158de6807700ec02c82d480c30ebc115824b1bc1017e071912080b30c3481b830d0496385201dd03f061a4182013d013206e090c70a4021918604ac4c240198b8a00e2009c45702a9001600c800504ce03bc31c8013004200ec186807d04ce006431c8013000a03bc010803b004e00e410a8041861a0e5a01dc04f007601e2013c00501de0084009802709510086010800504ce01bc13b841f0ae623b40204027802601ac01040138c72006400985990b3e10cc1868058802718e400280ef004200641338285079a004400988ed264e15cc013830d0072016603b806d00fd009e90b90990865004e0028267079a003c0668013050a008400c80410b060154030817500be009c047857d0271009e1338285004200141e6800f019a015400980410b06017c0ba90d90c7209d400c815904e2009c02c858504be11e401d80930c4a09a41328be11521017e13381750c72008413a8019052209040ac827104be00ec21a82b880ab09d414a84730b09012602f84a8807f40841218dfc80430084869803f04ce085401c8020807f008401f8049061a099c02a83c9003201e61aa86410121012600c804904ce01541e4807900fb190400540798092099c02a83c9072d0126010803f800a4a3c07740218032008403c804900fa0c3401f807680fb012403c8019007e10ca024c0790032012431c8432809301e4010826700aa0f2400c830d009237f48008243204101e6133821500de099c02a83c90076007a010c26700aa0f2400c808500760854010806f0c8601f2010c2670ed6008403c4085810a02241bd830d007e007a044c6450031021600c8645003201fc186843280ff190c833407780da416202ac01921a2015403b806d0ad201fc82c828100de007a03fc0190c860064868805500ee01b42b49067050201bc03ed00f045640ca036c6450c82417202ad0d10ad20064133830d007600e421940198c72006201fc00503ed0066133807f222a00fc02a806f003201f40428055007e01bc036809b048101f602a807f007e01bc00c800500fa004407780d500fe015401f806f04ce445400c8085926e09c410e8223041e43fa03ec26700fe4454002917303990066036824104ce445411a8005001e0f2c8b9824f00fa006422b847b010a101c030861305ee2a5455589eb05a213e2042c00f00361eca00cc07d04ce003c1e5827500320f3416985a300da090411a8495010a0b8c0ff8584810b00547b0823b1892027203ec267001e01f41e5406d800a099c05f829102de0f241e5856d0ad6004c230806c80ff015401f806f00be0154254406f800a077201fc23504ce26cc0028573007e08f414a830d00de01fc00a808507c246ec13b81eb02de12b404b80cd048201b42c2820711da101c31b92cf1e95021601f823d04ce0c34002829500de015400f407f807e01f61498235019d01ae002829304ee017e186801e807f00fc8dd805504ce173c2b4805f079212a202fd1bb04ce02fc17684a9050a0f340ba865900c100fe02a803f0482099c2b4800501de017c0ca833500d5017e1338573000a03bc4768055007e15a402f85d309520f2414283cd008205d403082e71149017e1338573000a03bc47680b312ca15a411a89b304ee01041e4825b13320de42868b5880830a6413a84570b0900fe1338215000a02fc13b83dd01de00dc01f805f04fa035404490a3050e0102035c235080e019a02ac267007215cc00280ef11da08d402a823d052a01bc18682150b8626cc03e858500fe0e940058397014a031c5b7824f06b218bc035407f861a08f413382150ad215d409a8475031d01f60028267067a007491a90ed051501b614a823d00d901be2b9856907920f34239806d8022003c00a84030dd9015611a803904ce17042e1856900aa0f2417680ce80ab00e42e192d10121010611a8998800b001414a804105320154927823b009d0156002823b052a0152033cda11eae09547a04005800a08f412c804100ce013c034c5c30071019e11e825900ab010401ecdfb208209547ff400584ce00141a880870ae600f4186805507c2220c02e83df0656006c00780950072019c12081190451019e02080579ed20eb46d64055800a00f418683510ae6010401c801f803e409c7f982551bdd00f61a88573008200f401c84a8807b03e41a885730ad6099c7cf8203010e010402e91bb07be01a499280c902ea43641bd8317007a015405d803701e2017c0374055844a190411a82dc807b010418b818b00aa09045bd8641046a1152002c06700ae001401e85090a0e010407680390b8616fc2e2806d01f601f4120807f061a12cc05783970c6e002c320813c80ff03b401c85c50b7e17942e1804104ce035c1aa80910c82027c4d9825101523ee404280d9042e3e2203ec03d00da03b402b80390b8a16fc2e18575000a01040b1807f061a01f405e809f81223fa47378fb9013d02f6020809104ce26cc07680d704a2) (q (ReplayFast.packedGroup 6 0x40b780050c7a01b4012802f00860f5415f8a3f14c629742098a48809b003c036801e801f00040b780050c7a01b402b82790bca00e402880030aea1714007867f004d003e14a823d232601340078d2e80db0f8402bc05700a2434c0b7800100da001431e867f00e606541188d3a80e700040b780050c7a19fc02b80390aea01a42f2800300a209e411e830d052a112c013804d8b6e0132036c057000a053c0b7807680af0c34039807500da015a03ac073061a00960128dac80e700040b780050c7a0a5402182bf054a06ac33f868f069a0cdc1a18061000a09e40008ecb050206e4129888480870c34000816f0c7a07e403980010c7a078419783f2804b3da41258f5480030004186807d0745006614a84170b0900060008025169e006403a40258086006618a83a30476006418a818d253e01140c580f3023e11ec0a180250e4e0cfc00281e48087000402180051d0602143834019800212a40218e8300320c548f883e703910066021800109523a0c5a780748003021c000831500320722000c043000a021c869809f0002150c826408780861a3c2e08043062a1c9c0c6818b06ce0ba48f9929f0301010e0b780ad0086179418f816f02aa00e42e2845f0026086469a818c8087010c03ec315063e01d6000807c808700540b78299031a062c0a28043012e0d944128011046606bc1e184bd010e12a41a082b48087010c0b7818b031a049430e80f3023e011409d84a8808701d40b7818b031a03cc00a81250532010c08880a88087187408f8045008612a48dd821f036a0a7481e408782de06340c58145104a043c1b28147002a023404381f5072502360cc8299095212f42618259037e03d4046407582de062c0a3818d010e12a426181bf01ea12f40a28015053209d408981110d460664057808d06ce01d4991822280eb0b940b7818b028a1a8c04384a9098606fc00a829904ea066425e800502f6071428788ed1d0a20bc03a884e815f05bc0c58087095200140a38b8f044207f2043c16f0316051c0c68005002a049414c85e1008a06fc2f387e1097e02bc0cc827502c212340e288ed010e38cc71380db13fe213a057c04516620f42056c09f253e00040028c3101a218e40e98e80813f4b44311862512b9025e04f80970022108c64b409f822609e40c6831b0da6027a054c1f5025902961758f56813f029413c8005022609d41e183330e0e02a418d83f1013d02a613c909c813f027c7b040a584f20d5c84e409f800a07840fc83d520290276369825e813716e44de409784f2044c0bc818d030a0c742f283e8812b24540d8885c812719741b08324811f26440de885c81130014426403f88ae055401f40858d1e19fc16a407f82de23da03cc36b10bd0186030832c80ef0e0c3a2402182520082037ca6f00dd019e1388bc480bf31d40d4404d882a161201fc293009a05e401f845704ea0a642c28417083206ec149817906e212a48dd8005220a173459e809505f219d4021806700620f8c191821f049e03aa01fc3710cce115c1498275021a19bc1b1829902aa12a401f8585009b2e2c67c8255197d00fe1fe83ff01860f74012403b89ba005e01f807d04f20a4c03f80cb00e2005c01d816d0bca0c3402683e1003d01362f2829d1b1900ee01f807d04f20a4c03f80cb0362241403e8279052601fc0658071009a01e413c8293019601c400b83e10bca017c01d921b00ed01fe002807d007e09e406e803080fb0014427407984e20da40d5838b064e0b6419c4077868e373202fce012436374a026c00505260bc2020c1b1123100fe0028279052600fc020802b0a8601c433f88dc8083005c149922911060e3201fc30d1b59005e18682790526005c0658487000a0a5400a8011084217945d180710552451a00bc48708e6121413c800504ea0a5402080bb222a00fc194832705060b1419e80170b0a017c056811d0069010600a829504f2001421081950062318201fc48704f202ec02682b6802f01c442740098012001403b8041077a00fc225801700fa00142128079118e01fc12582011c6d01fe2dc902080f305bc3838079204238ac07282a880f3092c1ea8e3701ca2172037c015047a0a548df8045090e10544ee85850ada01bc07b816f08c1005e03e823d052a005c0b1817100f246fc243841500de161203ecf5104963d8a03ccec504963ada020c00900f201041aa407980ee01e403e8f5901ca001441b807d0ece410a03ec599002e0a5411e807d02c605bc13c80b9082a00e4105858480fb47e4186807700f200147b78ecd01ca224a03cc28f1c620c3471e40779be60c34705406f808a47fa016c00522b1002600483b700d20dec1868e0b04aa0c3482c4009802200240378069005a40e2037c00900d24002035c29319450046002844a801300446ee80091be5017626080330b9a0cbc03b9105001e1002019c233082a078a004c05d096e00248df816500b1002602e82931d9636dc2c484b71b1e12d400484ad05322e5400b841d1aa246ec0198dc500b61cdc88981db051a1a5c70391cb0b610176035848500de381a016c01700a90046016805d002101de23886e280bb001403882a8802301dc0088e831f6e1b741978583069a3c3c00484251cfe016c1e08e30802301dc67f8017053201e413a84570a1e105423483cd0022003c02e40798ae2) (ReplayFast.packedGroup 6 0x219444e8623006e00c4009908502d202cc2dc92a6802700140918153005d003601e8005070e2194009886100ae19fc035839b0b724a7c036800d00ce30740d3812300de22ac4bc8309004101be002803d10ca16e4119825f0cfe04dc44783d50132014480a406d800a21942dc8385058e0f1c50c88aa801b0014430867f10e621a4049865d001a3d72035c01300320c4c02dc30d0745004e0028865002616e418680050526000438580090972046c0978ec9007217942e2805a802700f4119825f000a000441f800504da21942dc929f00d6004c0028313109d004e00280011faa004c182406b800a1f9a029c4b90011008607e87a30435007600481230bb5001e002800710b200144328053004200042dc806b003a009e013802a803b001443280511dba007431190db1ec901ae091806b0d0200ac02884b907ce0292035c00510ca21ac2ed889880a700140008865032a0da43a2803f0b72009c015805103aa0f9c7b481f10719001e0038053000a215c002834907120fe41b48001032a21940358263000a00541bf8123016600041198865007e01b420683f5096601ba036c00500d901be000907700dd01b6455806d109501be002811b025e18744488ec0807f001401f406b800a217400282f710ca2124034c7ff0dce0014037886480a70014003823310ca22540348053113a212429c87ff10024394374806b009e221c17b82650da622042dc8b83216501ae00288650c4614e4091814100d62182034c005112a219444e88490ffe1b9c002889500e6219201fc29303e600fa003c005000e01a444a407389d601be2dc854880d30014443886510da425440190810ffe1b9c44e82650bda22040938063108d001e0028865000200843b38639000e16e481d801302d21794034800323620f3c0484007800a18e43b3806f061a1054004900f07c2001a037c021002a08cc18680091a7e12ca036c187114d01ae342806587aa073c2554063807a0014119800f04be00040f086d30d0242cc32b869e80c300141ce884c804300142a1802080bb058c16b405b862608fa02cc0010bc50156000808080a7003c1b9404f801e062a023c275093101160918066808300141bc8078807b0014020804710ca011401e800104e2010c0274047800a0114138803d0532015c0008095225a188c023404f8cfe0a541614047852a08ec0238041800a011414c803d00ae09c40208860809b0df40104047853219fc1d54045852a08ec7b0403d800a09c401e884d121e09cc48e403d800a18e413880d1007a1d9c1ca823b1d2100f6002863904e203440228047016a189472a8005053218f402380450c4a09c401e81f8808f0cec02280d312b9011600282990c7a09c408181e919224204401804525f22b3a022c005053209c408181e9192242044018bf90c7900f605b8385219e200437480628077003c26e4033800a217a014c00f02b60022010c02900ae000401040298002056c3478f13061a011a013c005244d00961bb800510ca0e64144400b88ae0a4c03885b902aa37c2004c0470012003c0128569001601bc3a08033118e009c014883700d201442e288cf1da63f14819906d23523842014c00f118e0014701803d1ed1009e004800f001601bc01985b9118d002e004823d000a003c00a8047004e002c2ea801f00ca01141a6841f03460d6a005c009001e009c4638025047a001400a800b003e3da42e4806500864172005c009001e009c463806921a6233c0054027804a15a42ba8009008e00cc014804d00d2014486985c5074a009c005816b1bc607046f78dcb16de47bc25081cb059a016c6de807b00761cdc2c9864b058100a60048033004a15a42ba80470baa013c00f81c10b9a47bc0148e14804b002414a800f008e00e4012801f057a06a4022803307be01ac882404f84aa05ac1d9404d85c2380a022c8c70b72380c7b48e8b01be06740624025801200e4002800f00de00cc05d88c7084a009401e85b91c0500f62dc82011c7100960128c6100a900ce023822907c900a634b8e12801300540238045007a00cc6858dfb2082092c80f804d20aa004420a8423084a46ec0048e351f7a016c39b873d22260bcc0ec80291f3a3a1c7658331069901366fd824b203e342c00a805c8067011401e86610f0a00f400280151a1637ec82990410496407c225803309e10116002805307a6013c02c8661008a464c20d804d0e0d0166029800502d20164026c04d00a2415202cc63d00af0004065405380d2407a023c0531e36011c0348f0a808f014c78d8011080a30e461d8d950bca090c0018f151e060a5414791a30846434c4ee8e1b0b8a002479080471dea08b4775405380a63c2c1258d9480a7365461c82551e2a3c0c029805500b208a47724053801e01bc12a8f02809b128478a400d801a3d5a021c8cf0c46025201dd17f23820f6a017cbdf10d900764258899024e21c200cc03b001f00141868019001e015c13c816f005e014c00e804d0085014e14a8557050220c420a8053085501360b78057057e1a3c1f08019000205bc31e867f00c100be00c8057001e155c13c816f0b52007402182bf07c20df43478060803b0f841c64019801e00e42ba85570bca000c13c830d026a17e402b83b50896007400c400f80021b4c002844b00ae05fc13c800f009a3b2c1118279001e)))) (q (q (ReplayFast.packedGroup 5 0x66c0d0801b004a003a02fc30d1b41008e45a800112ad003e01188c10002003a011c01b004626f2007c991001e26f2011c02312b9010e021805e809f15ec0ab4043801e013a005c4bd007a0812003c00b000d00160028042807b00f40d7406581ce001a031c0e9000d018617f800680bf0e9c003405d800a029a027c0ab000d01161dd8006808301c40034037807a0fea01ac03d084100ce0028c7480630014383402f807a2772013c55f000d0096069800680472ee40034021807a1faa00ec005007a2eca00dc1b1000d004e0db8006801f09cc003400d84d6001e008803d001a001c1c78233013a00f40028865003a188c354801b032a004c0068007071e0084011800f0166423431c838b04de00d42c5805c801f00141bc838f001e103431e83f50661008e002886504d2210a010c005002621940038bf310021ba43ff90e50a72188c15f826106fa2184032800f024602cc152401b803a004c0108005109a00140038865003609bc01a858b10a9006e0028865000e2fcc3ff86e7071e006c060826f058e00d431e8063006e109a00dc005071e00c406040138026006c0118061000a00944328007071e15940fc8bf30ffe1b9c002803700c6215a012c007000a02844324023800e006c03080050419008601e800d000e0e3c119809c803700140099331001a006c003838f10ca23c42dc80211eae01440134021800a21941c780328037001401e8013001a001c1c793310082050400d807f00be008c08f831d0049006e0a0804e802700144308865003a004c163884c80270014430800710ca0de43b386390a6a1b2c40086e9002609a44454013807a00144308535002a0654006823307aa10f41fa850f00364062007c3d517e6188c40086e902f900360038013004200bc002838f001e2194006863d266213ac0208033811e00cc42b4041800a0e3c275886510962114019c06917e50036019800d000a0e3c432808f0c46297c0c9804510ad00be0028021000e0e3c4328293005e2184033808e804300340028007004221942dc830b10ba09bc5f980350ffe311c859402f800a0a4c430800f000e212c1ea800500822192010c005001e001c432802105262184017884b00cf0f54020c67f06f20aca017c005000e0084017835d0526041c430402f800a219a010c005001e20fc003830b00810076002885c80270014007883f000a022400381b310ba0014432830d00390036002800f107d001e0028007001a004c430867f0a6a219444e8623218e0b1c3ff880110da4394374806702460192009c00726620014003800d113a00dc432886d00260c34165801c80270014003800d10da) (ReplayFast.packedGroup 4 0x82004c01b0012010c18980170082370414e8df08037001c00d80428013010c00380090037016c0af4009808600241fc801b0c3a0da4003831305ce007c34885e50885007e30e80070d2206d41868ec080374a7c021400980864a7c004804300360c4c00689048037003448b8007003601046b8401b801a0402004c043253e0034184890a800f006c00f80430012001c0124009801a006c00f8043122e4a7c006801f0086002413680ff123e0c044864025a53e013200dc1630236007c00d80078526058c0208007005a368200dc00d001200c4021801f009a09b407f801b16ce028a00dc16300ba006c03240238712007200fc043003608dc032401b861a00260218163003600240ca83490712005401b808b0039002600d8163003e060c004401f8036058c172811a8037007c02183650036006401d848706320e7c011805100b20132011c04306ca006418c839f0092012c014401f801a010c1b28023055a0e7c4828023055a1e14158801b0526240c8918039003e0f84004402380360a4c021836502c6008c1cf802500a200e42e2880b01620022012c0531721008e02180410632179414e8e02803701046fd401386be243a007c05f1b59003600d8045001e0034011400f808a003c0098024808b006c0cd88c7000201140d0401b8036)) (q (ReplayFast.packedGroup 3 0xc0068001115d00161a488ae8007010c00283490036003c01d834d0006012400a8195006a0042001c00f00120df401c85750036003c00c800300a2007400280150076005c02183690012058c452804107f20654003802b02e6375c18c8673005e011a00ec00f00820024003801d00a20df46be401d808600140078031000e0d241a680411ae60f5404d8d76801f010c0028369003612bc00a8389002200f400e4005801a00240b1800f005a2434181837f0d02086c3ee907f000a1b1a007c041001d006e00d8007044e00240b1804f004d006e02183490082368403180830045005e13a8043071200240b1850508ae) (q (ReplayFast.packedGroup 1 0x2ec02b8005002a0da4257803d004500160068003000200140018057000e000405d819506d200fc00a88c70c7200cc02a800b0122108c8c98432800f) (ReplayFast.packedGroup 0 0x100c20012000c0010006305a002c00d0026000600180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32267 : (runProg 6 (evenMask 217) (s32267,get4 s32267 0) p32267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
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
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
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
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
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
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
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
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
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
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s32267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,Z7754,(R u1 Z3 1)⟩,⟨Z970,(R Z5281 u120 120),Z970,Z970⟩,⟨(R u109 Z1917 109),Z6184,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2749,(R Z6872 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z218,Z4802,Z218,Z218⟩,⟨Z1278,Z5437,Z1278,Z1278⟩,⟨Z2174,Z6410,Z2174,Z2174⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7154 u44 44),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z475,(R Z5030 u103 103),Z475,Z475⟩,⟨(R u60 Z1420 60),(R Z5598 u100 100),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2320 109),(R Z6638 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3373,Z7360,Z3373,Z3373⟩⟩,⟨⟨Z607,(R (R (R Z5130 u14 14) u78 78) u103 103),Z607,Z607⟩,⟨(R u29 Z1567 29),(R Z5986 u68 68),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2522,(R (R Z6764 u68 68) u80 80),Z2522,Z2522⟩,⟨Z3656,Z7512,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4171 u14 14) u78 78),Z7782,(R u65 Z28 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z5325 u20 20),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u104 Z1961 104),Z6252,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u63 Z2792 63),(R Z6941 u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z286,(R Z4855 u120 120),Z286,Z286⟩,⟨Z1341,(R (R Z5484 u103 103) u120 120),Z1341,Z1341⟩,⟨Z2209,Z6496,Z2209,Z2209⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7197 u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5073 u14 14) u20 20) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1461 u124 124),(R Z5666 u100 100),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2357 109),(R Z6672 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R Z7394 u64 64),Z3467,Z3467⟩⟩,⟨⟨Z748,(R (R (R Z5150 u14 14) u78 78) u100 100),Z748,Z748⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6024 u68 68),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R (R Z6786 u44 44) u68 68) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3721,(R Z7563 u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4734,(R (R Z7822 u44 44) u64 64),(R u65 Z68 65)⟩,⟨Z1120,(R Z5357 u20 20),Z1120,Z1120⟩,⟨(R Z2000 u40 40),(R Z6308 u80 80),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u24 Z2844 24),Z7055,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z323,(R (R (R Z4913 u14 14) u78 78) u103 103),Z323,Z323⟩,⟨Z1363,(R Z5527 u87 87),Z1363,Z1363⟩,⟨Z2232,(R Z6544 u44 44),Z2232,Z2232⟩,⟨Z3208,(R Z7275 u44 44),Z3208,Z3208⟩⟩,⟨⟨Z545,(R (R Z5091 u14 14) u78 78),Z545,Z545⟩,⟨(R u93 Z1489 93),(R Z5743 u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R Z6700 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3528,(R (R Z7446 u44 44) u80 80),Z3528,Z3528⟩⟩,⟨⟨Z796,(R (R Z5172 u14 14) u78 78),Z796,Z796⟩,⟨Z1736,(R Z6074 u44 44),Z1736,Z1736⟩,⟨(R u113 Z2603 113),(R Z6809 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3793,Z7625,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4762 u14 14) u78 78),(R Z7842 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1203 24),(R (R (R Z5393 u20 20) u103 103) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2133,(R (R Z6346 u64 64) u80 80),Z2133,Z2133⟩,⟨Z2965,(R Z7088 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z359 24),(R Z4967 u87 87),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1393,(R Z5557 u87 87),Z1393,Z1393⟩,⟨(R (R Z2294 u100 100) u124 124),Z6578,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3319,(R Z7303 u80 80),Z3319,Z3319⟩⟩,⟨⟨Z564,(R (R (R Z5109 u14 14) u78 78) u87 87),Z564,Z564⟩,⟨(R u29 Z1507 29),Z5845,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2492 49),(R Z6742 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3615,(R (R (R Z7473 u44 44) u64 64) u80 80),Z3615,Z3615⟩⟩,⟨⟨Z921,(R (R Z5204 u20 20) u120 120),Z921,Z921⟩,⟨(R (R Z1813 u100 100) u103 103),Z6128,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z6846 u68 68),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,⟨Z3860,(R Z7722 u64 64),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4123 u14 14) u78 78),Z7761,(R u1 Z12 1)⟩,⟨(R Z984 u87 87),Z5292,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1943,(R Z6206 u44 44),Z1943,Z1943⟩,⟨Z2769,(R Z6876 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4816 u87 87) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1292 93),Z5448,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,(R Z6424 u44 44),Z2178,Z2178⟩,⟨Z3045,Z7159,Z3045,Z3045⟩⟩,⟨⟨Z488,(R (R (R Z5059 u14 14) u78 78) u87 87),Z488,Z488⟩,⟨(R u60 Z1429 60),(R Z5610 u100 100),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2324 109),(R Z6648 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3382,Z7365,Z3382,Z3382⟩⟩,⟨⟨(R Z615 u68 68),(R (R (R Z5134 u14 14) u78 78) u120 120),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨(R u93 Z1582 93),(R Z5996 u68 68),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2526 49),(R Z6770 u68 68),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3675,(R Z7532 u44 44),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4184 u14 14) u78 78),Z7787,(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z5332 u20 20) u87 87) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1966 104),(R Z6266 u44 44),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u63 Z2801 63),(R Z6991 u64 64),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4879 u103 103) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1347,Z5492,Z1347,Z1347⟩,⟨(R Z2214 u44 44),Z6510,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7208 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z519,(R (R (R Z5077 u14 14) u20 20) u78 78),Z519,Z519⟩,⟨(R Z1465 u124 124),(R Z5681 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2363 109),Z6680,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R Z7409 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5155 u14 14) u78 78) u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6034,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R (R Z6790 u68 68) u80 80),Z2575,Z2575⟩,⟨Z3738,Z7593,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4741 u100 100),(R (R Z7826 u44 44) u64 64),(R Z87 u68 68)⟩,⟨Z1141,(R (R Z5365 u20 20) u103 103),Z1141,Z1141⟩,⟨(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R Z6322 u44 44) u80 80),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u103 103) 104) u120 120)⟩,⟨Z2893,Z7064,Z2893,Z2893⟩⟩,⟨⟨Z331,(R (R Z4919 u14 14) u78 78),Z331,Z331⟩,⟨Z1374,(R (R Z5534 u87 87) u103 103),Z1374,Z1374⟩,⟨Z2238,Z6550,Z2238,Z2238⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7282 u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z550,(R (R Z5095 u14 14) u78 78),Z550,Z550⟩,⟨(R u93 Z1493 93),(R Z5772 u100 100),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u44 44) u64 64),(R Z6710 u64 64),(R (R Z2458 u44 44) u64 64),(R (R Z2458 u44 44) u64 64)⟩,⟨Z3555,(R Z7451 u80 80),Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5178 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1759 u100 100),Z6086,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2613 113),(R Z6815 u68 68),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3803,(R Z7690 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4771,Z7846,(R u65 Z129 65)⟩,⟨(R u24 Z1210 24),(R Z5403 u20 20),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2154,Z6362,Z2154,Z2154⟩,⟨Z2989,Z7102,Z2989,Z2989⟩⟩,⟨⟨(R u24 Z367 24),(R Z4973 u87 87),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1406,(R (R (R Z5562 u87 87) u103 103) u120 120),Z1406,Z1406⟩,⟨(R u45 Z2301 45),Z6586,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3335,(R Z7313 u44 44),Z3335,Z3335⟩⟩,⟨⟨Z568,(R (R Z5116 u14 14) u78 78),Z568,Z568⟩,⟨(R u93 Z1530 93),(R Z5956 u68 68),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z6748 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3632,(R (R Z7478 u64 64) u80 80),Z3632,Z3632⟩⟩,⟨⟨Z926,Z5217,Z926,Z926⟩,⟨Z1821,(R Z6142 u44 44),Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R Z6852 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3864,(R Z7734 u44 44),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4136 u14 14) u78 78) u87 87),(R Z7767 u64 64),(R u65 Z20 65)⟩,⟨Z1017,Z5305,Z1017,Z1017⟩,⟨(R Z1948 u40 40),Z6214,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2780,(R (R Z6880 u64 64) u68 68),Z2780,Z2780⟩⟩,⟨⟨Z247,Z4831,Z247,Z247⟩,⟨Z1321,Z5458,Z1321,Z1321⟩,⟨Z2183,Z6434,Z2183,Z2183⟩,⟨(R Z3049 u124 124),(R Z7169 u64 64),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z500,(R (R (R Z5063 u14 14) u78 78) u100 100),Z500,Z500⟩,⟨Z1442,(R (R Z5628 u103 103) u120 120),Z1442,Z1442⟩,⟨Z2329,Z6656,Z2329,Z2329⟩,⟨Z3417,(R Z7379 u44 44),Z3417,Z3417⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u24 Z1611 24),(R Z6008 u68 68),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u49 Z2531 49),(R Z6775 u68 68),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3684,(R Z7538 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4319,Z7792,(R u1 Z40 1)⟩,⟨Z1095,(R (R (R Z5336 u20 20) u87 87) u120 120),Z1095,Z1095⟩,⟨Z1975,Z6278,Z1975,Z1975⟩,⟨Z2810,(R Z7017 u44 44),Z2810,Z2810⟩⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4905 u14 14) u20 20) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1353,(R (R Z5511 u87 87) u100 100),Z1353,Z1353⟩,⟨Z2220,Z6520,Z2220,Z2220⟩,⟨(R (R Z3179 u61 61) u64 64),Z7245,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z531,(R (R (R Z5081 u14 14) u20 20) u78 78),Z531,Z531⟩,⟨(R u29 Z1473 29),Z5696,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z6686 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R Z7418 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z782,(R (R Z5160 u14 14) u78 78),Z782,Z782⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6046,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z6796 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3759,Z7600,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4753 u14 14) u78 78),(R Z7830 u44 44),(R u1 Z91 1)⟩,⟨(R Z1145 u88 88),(R (R Z5376 u20 20) u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u104 (R Z2082 u100 100) 104) u120 120),(R Z6330 u80 80),(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R u104 (R Z2082 u100 100) 104) u120 120)⟩,⟨(R u113 Z2928 113),(R (R Z7075 u44 44) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z350 u87 87) u103 103),Z4930,(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1383,(R (R (R Z5543 u87 87) u100 100) u103 103),Z1383,Z1383⟩,⟨Z2269,Z6558,Z2269,Z2269⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z7288,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z556,(R (R Z5100 u14 14) u78 78),Z556,Z556⟩,⟨(R u93 Z1497 93),(R Z5794 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u104 Z2466 104),(R Z6726 u68 68),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3575,(R Z7456 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5185 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1763,Z6094,Z1763,Z1763⟩,⟨(R u113 Z2617 113),(R (R Z6832 u44 44) u68 68),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3823,Z7699,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z159,(R Z4776 u103 103),Z159,Z159⟩,⟨(R u24 Z1217 24),(R (R Z5421 u87 87) u100 100),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2159 u44 44),(R Z6376 u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2993 u124 124),Z7131,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4991,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R (R Z5573 u87 87) u120 120),Z1410,Z1410⟩,⟨(R (R u45 Z2312 45) u61 61),Z6594,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3351,(R Z7325 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z576,(R (R Z5120 u14 14) u78 78),Z576,Z576⟩,⟨Z1553,(R Z5966 u68 68),Z1553,Z1553⟩,⟨(R u113 Z2510 113),(R Z6753 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3641,(R Z7484 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z932,(R Z5230 u87 87),Z932,Z932⟩,⟨(R (R Z1839 u40 40) u44 44),Z6154,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2714 113),(R (R Z6863 u44 44) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3874,Z7739,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4152 u14 14) u78 78) u100 100),(R Z7778 u44 44),(R u65 Z24 65)⟩,⟨(R (R Z1036 u68 68) u88 88),(R (R Z5317 u20 20) u100 100),(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u104 Z1954 104),(R Z6232 u64 64),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2784 u120 120),(R Z6925 u44 44),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4841 u103 103),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1330,(R Z5473 u103 103),Z1330,Z1330⟩,⟨Z2187,Z6444,Z2187,Z2187⟩,⟨(R u60 Z3056 60),Z7183,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z5067 u14 14) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1450,Z5645,Z1450,Z1450⟩,⟨(R u45 Z2334 45),Z6664,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3460,Z7386,Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1645,(R Z6016 u68 68),Z1645,Z1645⟩,⟨(R u113 Z2551 113),(R (R Z6780 u68 68) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3710,(R Z7549 u44 44),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4476 u100 100),(R Z7818 u44 44),(R u1 Z44 1)⟩,⟨(R u24 Z1107 24),(R Z5350 u20 20),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1995,(R Z6290 u64 64),Z1995,Z1995⟩,⟨(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R Z7026 u64 64),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2837 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z310,(R (R Z4909 u14 14) u78 78),Z310,Z310⟩,⟨Z1357,(R Z5521 u87 87),Z1357,Z1357⟩,⟨Z2225,(R Z6532 u64 64),Z2225,Z2225⟩,⟨(R Z3183 u61 61),(R Z7264 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z541,(R (R (R Z5086 u14 14) u20 20) u78 78),Z541,Z541⟩,⟨(R u93 Z1485 93),(R Z5726 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6693,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3501,(R (R Z7437 u44 44) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z786,(R (R (R Z5166 u14 14) u78 78) u103 103),Z786,Z786⟩,⟨Z1723,Z6062,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R Z6802 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3765,(R Z7614 u44 44),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4757 u14 14) u78 78),(R Z7836 u64 64),(R u1 Z101 1)⟩,⟨(R u24 Z1154 24),(R Z5385 u20 20),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2115 109),(R Z6340 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u60 Z2949 60),(R Z7080 u80 80),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z354,(R Z4941 u20 20),Z354,Z354⟩,⟨Z1389,(R (R Z5549 u87 87) u100 100),Z1389,Z1389⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z6566 u64 64),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7296 u80 80),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z560,(R (R (R (R Z5105 u14 14) u78 78) u87 87) u100 100),Z560,Z560⟩,⟨(R u29 Z1501 29),(R (R Z5819 u103 103) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u104 Z2475 104),(R Z6734 u68 68),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3594,(R (R Z7469 u44 44) u80 80),Z3594,Z3594⟩⟩,⟨⟨(R Z906 u20 20),(R Z5196 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,Z6106,Z1789,Z1789⟩,⟨(R u60 Z2645 60),(R (R Z6838 u64 64) u68 68),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3830,(R Z7715 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4788 u20 20),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u24 (R Z1226 u20 20) 24),(R Z5425 u87 87),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨Z2170,Z6388,Z2170,Z2170⟩,⟨(R Z2998 u124 124),Z7139,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5004 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5587,Z1414,Z1414⟩,⟨(R u109 Z2316 109),(R Z6630 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3359,Z7351,Z3359,Z3359⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z5125 u14 14) u78 78),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5974 u68 68),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2514 113),(R Z6759 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3649,(R (R Z7488 u64 64) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z957 u20 20),(R Z5254 u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u45 Z1879 45),Z6170,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2734,(R (R Z6867 u44 44) u68 68),Z2734,Z2734⟩,⟨Z3880,(R Z7750 u44 44),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z7755,(R u1 Z4 1)⟩,⟨Z972,(R Z5286 u103 103),Z972,Z972⟩,⟨(R Z1920 u103 103),Z6194,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2750,(R (R Z6873 u64 64) u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z221 65),(R Z4803 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1281 93),Z5438,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2175,Z6412,Z2175,Z2175⟩,⟨(R u60 Z3009 60),(R Z7155 u44 44),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z482 u14 14),(R Z5034 u103 103),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u60 Z1423 60),Z5601,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 Z2321 109),(R Z6640 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R Z7361 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z5131 u14 14) u78 78),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5990 u68 68),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2523 49),(R Z6765 u68 68),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3671,(R Z7524 u44 44),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4172 u14 14) u78 78),Z7783,(R u65 Z32 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R (R Z5328 u20 20) u87 87),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u104 Z1962 104),Z6254,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u63 Z2795 63),(R Z6944 u80 80),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z289,(R (R Z4860 u100 100) u103 103),Z289,Z289⟩,⟨Z1342,(R Z5486 u103 103),Z1342,Z1342⟩,⟨(R Z2210 u44 44),Z6498,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),(R Z7198 u80 80),(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z512,(R (R (R (R Z5074 u14 14) u20 20) u78 78) u87 87),Z512,Z512⟩,⟨(R Z1462 u124 124),(R (R Z5668 u100 100) u120 120),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2358 109),Z6674,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3469,(R Z7401 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z750,(R (R (R Z5151 u14 14) u78 78) u100 100),Z750,Z750⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6026 u64 64) u68 68),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2556 113),(R (R Z6787 u68 68) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3722,(R Z7566 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4737 u87 87),(R Z7823 u44 44),(R u65 Z69 65)⟩,⟨Z1128,(R Z5358 u20 20),Z1128,Z1128⟩,⟨(R Z2001 u40 40),(R Z6310 u80 80),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u24 Z2847 24),Z7058,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z324,(R (R Z4915 u14 14) u78 78),Z324,Z324⟩,⟨Z1368,(R (R Z5528 u87 87) u120 120),Z1368,Z1368⟩,⟨Z2235,Z6545,Z2235,Z2235⟩,⟨Z3209,(R (R Z7277 u44 44) u64 64),Z3209,Z3209⟩⟩,⟨⟨Z546,(R (R (R Z5092 u14 14) u78 78) u100 100),Z546,Z546⟩,⟨(R u93 Z1490 93),(R Z5748 u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z6704,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3545,(R Z7447 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R Z798 u14 14),(R (R Z5173 u14 14) u78 78),(R Z798 u14 14),(R Z798 u14 14)⟩,⟨Z1737,Z6078,Z1737,Z1737⟩,⟨(R u113 Z2604 113),(R (R Z6811 u44 44) u68 68),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3794,Z7628,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4763 u14 14) u78 78),Z7843,(R u65 Z126 65)⟩,⟨(R u24 Z1204 24),(R (R Z5395 u20 20) u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2136,(R (R Z6348 u64 64) u80 80),Z2136,Z2136⟩,⟨Z2978,Z7091,Z2978,Z2978⟩⟩,⟨⟨(R u24 Z361 24),(R Z4968 u87 87),(R u24 Z361 24),(R u24 Z361 24)⟩,⟨Z1394,(R (R Z5559 u87 87) u103 103),Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6580,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3320,(R Z7305 u80 80),Z3320,Z3320⟩⟩,⟨⟨Z565,(R (R (R Z5110 u14 14) u78 78) u87 87),Z565,Z565⟩,⟨(R u29 Z1509 29),(R Z5848 u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2495 49),(R Z6743 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3618,(R Z7474 u80 80),Z3618,Z3618⟩⟩,⟨⟨Z922,(R Z5206 u20 20),Z922,Z922⟩,⟨(R (R Z1814 u100 100) u103 103),Z6130,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2678 u100 100) u124 124),(R (R Z6847 u64 64) u68 68),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,⟨Z3861,Z7725,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4126 u14 14) u20 20) u78 78),(R Z7762 u64 64),(R u1 Z13 1)⟩,⟨(R Z985 u87 87),(R Z5294 u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1945 u40 40),(R Z6208 u44 44),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2777,(R (R Z6877 u64 64) u68 68),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4818 u87 87) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1304,(R Z5450 u120 120),Z1304,Z1304⟩,⟨Z2179,Z6426,Z2179,Z2179⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7162 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z489,(R (R Z5060 u14 14) u78 78),Z489,Z489⟩,⟨(R u60 Z1432 60),(R (R Z5613 u100 100) u120 120),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2325 109),(R (R Z6650 u44 44) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3385,(R Z7369 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z5136 u14 14) u78 78),(R (R Z616 u68 68) u80 80),(R (R Z616 u68 68) u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z6002 u44 44) u68 68),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R (R Z6772 u44 44) u68 68),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3677,Z7534,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4196,Z7788,(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z5333 u20 20) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,Z6270,Z1967,Z1967⟩,⟨(R u63 Z2804 63),Z7004,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨Z296,(R Z4881 u103 103),Z296,Z296⟩,⟨Z1348,(R Z5495 u120 120),Z1348,Z1348⟩,⟨Z2215,Z6512,Z2215,Z2215⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7210,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z522,(R (R (R (R Z5078 u14 14) u20 20) u78 78) u100 100),Z522,Z522⟩,⟨(R u29 Z1468 29),(R (R Z5683 u103 103) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6681,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3489,(R (R Z7410 u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z5157 u14 14) u78 78) u103 103),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6036,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z6791 u68 68) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3739,(R Z7596 u64 64),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,(R Z4743 u103 103),(R Z7827 u44 44),Z88⟩,⟨(R Z1142 u88 88),(R (R Z5369 u20 20) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R Z6324 u44 44) u80 80),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u103 103) 104) u120 120)⟩,⟨(R u49 Z2895 49),(R Z7068 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4923 u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1377,(R Z5535 u87 87),Z1377,Z1377⟩,⟨Z2239,Z6552,Z2239,Z2239⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7285,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z551,(R (R Z5096 u14 14) u78 78),Z551,Z551⟩,⟨(R u93 Z1494 93),(R (R Z5775 u100 100) u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u40 40) u64 64),(R Z6712 u64 64),(R (R Z2459 u40 40) u64 64),(R (R Z2459 u40 40) u64 64)⟩,⟨Z3564,(R (R Z7452 u64 64) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1760 u100 100),Z6088,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2614 113),(R (R Z6817 u64 64) u68 68),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3813,Z7691,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4772,(R Z7848 u64 64),(R u65 Z130 65)⟩,⟨(R u24 Z1211 24),(R (R Z5408 u20 20) u120 120),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2156,Z6366,Z2156,Z2156⟩,⟨Z2990,(R Z7106 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u24 Z370 24),(R Z4977 u87 87),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1407,(R (R Z5564 u87 87) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2302 45),Z6588,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R Z7319 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z570,(R (R (R Z5117 u14 14) u78 78) u100 100),Z570,Z570⟩,⟨(R u93 Z1531 93),(R Z5958 u68 68),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),(R (R Z6749 u68 68) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3633,(R Z7480 u80 80),Z3633,Z3633⟩⟩,⟨⟨Z927,(R Z5218 u120 120),Z927,Z927⟩,⟨Z1822,Z6146,Z1822,Z1822⟩,⟨(R Z2705 u61 61),(R Z6853 u68 68),(R Z2705 u61 61),(R Z2705 u61 61)⟩,⟨Z3866,Z7735,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4143 u14 14) u78 78),(R Z7768 u64 64),(R u65 Z21 65)⟩,⟨Z1019,(R Z5308 u120 120),Z1019,Z1019⟩,⟨(R Z1950 u40 40),Z6218,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2781 u120 120),(R (R Z6882 u64 64) u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z268 u14 14),Z4836,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1322,Z5459,Z1322,Z1322⟩,⟨Z2184,Z6436,Z2184,Z2184⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7173 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z501,(R (R Z5064 u14 14) u78 78),Z501,Z501⟩,⟨Z1444,Z5633,Z1444,Z1444⟩,⟨(R u45 Z2330 45),Z6658,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3422,(R Z7381 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5141 u14 14) u78 78),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u24 Z1623 24),(R Z6010 u68 68),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u49 Z2532 49),(R Z6777 u68 68),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3686,(R Z7546 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4336,(R Z7793 u64 64),(R u1 Z41 1)⟩,⟨(R u24 Z1096 24),(R Z5341 u20 20),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1989,Z6280,Z1989,Z1989⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7019 u44 44),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z300,(R (R Z4906 u14 14) u78 78),Z300,Z300⟩,⟨Z1354,(R (R Z5513 u87 87) u103 103),Z1354,Z1354⟩,⟨Z2222,Z6524,Z2222,Z2222⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7247 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z533,(R (R (R Z5082 u14 14) u20 20) u78 78),Z533,Z533⟩,⟨(R u29 Z1475 29),(R (R Z5713 u100 100) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2393 45),(R Z6688 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3496,(R Z7419 u80 80),Z3496,Z3496⟩⟩,⟨⟨Z783,(R (R (R Z5161 u14 14) u78 78) u120 120),Z783,Z783⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z6797 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3762,Z7601,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4754 u14 14) u78 78) u87 87),(R (R Z7831 u44 44) u64 64),(R u1 Z92 1)⟩,⟨Z1146,(R (R Z5377 u20 20) u100 100),Z1146,Z1146⟩,⟨Z2083,(R Z6333 u80 80),Z2083,Z2083⟩,⟨(R u113 Z2933 113),(R Z7077 u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z351 u87 87) u103 103),Z4932,(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1384,(R (R Z5544 u87 87) u100 100),Z1384,Z1384⟩,⟨Z2272,Z6560,Z2272,Z2272⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z7289 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z557,(R (R (R Z5102 u14 14) u78 78) u87 87),Z557,Z557⟩,⟨(R u93 Z1498 93),(R Z5798 u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u104 Z2469 104),(R (R Z6730 u64 64) u68 68),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3578,(R Z7459 u80 80),Z3578,Z3578⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z6096,Z1765,Z1765⟩,⟨Z2626,(R Z6833 u68 68),Z2626,Z2626⟩,⟨Z3826,(R Z7704 u64 64),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4782,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u24 Z1221 24),(R Z5422 u87 87),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2164,Z6378,Z2164,Z2164⟩,⟨(R Z2994 u124 124),Z7132,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4992 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1411,(R Z5575 u87 87),Z1411,Z1411⟩,⟨(R u109 Z2313 109),Z6596,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,Z7327,Z3352,Z3352⟩⟩,⟨⟨Z577,(R (R Z5121 u14 14) u78 78),Z577,Z577⟩,⟨(R u29 Z1554 29),(R Z5968 u68 68),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2511 113),(R Z6755 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3642,(R (R Z7485 u64 64) u80 80),Z3642,Z3642⟩⟩,⟨⟨Z933,(R (R Z5231 u87 87) u120 120),Z933,Z933⟩,⟨(R (R Z1843 u40 40) u44 44),Z6156,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2719 113),(R (R Z6864 u44 44) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3875,(R Z7740 u64 64),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4156 u14 14) u78 78),(R Z7779 u44 44),(R u65 Z25 65)⟩,⟨(R Z1037 u88 88),(R Z5318 u20 20),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1956,(R Z6234 u80 80),Z1956,Z1956⟩,⟨Z2785,(R Z6931 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z276,(R Z4849 u100 100),Z276,Z276⟩,⟨Z1335,Z5474,Z1335,Z1335⟩,⟨Z2188,(R Z6446 u64 64),Z2188,Z2188⟩,⟨(R u60 Z3061 60),(R Z7187 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z5068 u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1451,(R Z5653 u100 100),Z1451,Z1451⟩,⟨(R u45 Z2335 45),Z6666,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3463,(R Z7387 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z724,(R (R Z5146 u14 14) u78 78),Z724,Z724⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6018 u68 68),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z6782 u68 68) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3716,(R Z7550 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4492,(R Z7819 u44 44),(R u1 Z45 1)⟩,⟨(R u24 Z1108 24),(R Z5352 u20 20),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1996,(R Z6292 u64 64),Z1996,Z1996⟩,⟨(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),Z7029,(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127),(R (R (R (R Z2838 u87 87) u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z319,(R (R Z4910 u14 14) u78 78),Z319,Z319⟩,⟨Z1358,(R (R Z5524 u87 87) u103 103),Z1358,Z1358⟩,⟨Z2229,Z6534,Z2229,Z2229⟩,⟨Z3195,(R Z7272 u44 44),Z3195,Z3195⟩⟩,⟨⟨Z542,(R (R (R Z5088 u14 14) u78 78) u87 87),Z542,Z542⟩,⟨(R u93 Z1486 93),(R (R Z5728 u103 103) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),Z6694,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3503,(R Z7442 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z787,(R (R (R Z5167 u14 14) u78 78) u103 103),Z787,Z787⟩,⟨Z1725,Z6064,Z1725,Z1725⟩,⟨(R u49 Z2590 49),(R Z6803 u68 68),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3767,(R Z7615 u44 44),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4758 u14 14) u78 78) u100 100),Z7838,(R u1 Z102 1)⟩,⟨(R u24 Z1155 24),(R Z5388 u20 20),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2116 109),(R Z6341 u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z2958 60),(R (R Z7081 u64 64) u80 80),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z355,(R (R Z4942 u20 20) u100 100),Z355,Z355⟩,⟨Z1390,(R (R Z5551 u87 87) u103 103),Z1390,Z1390⟩,⟨(R Z2291 u124 124),(R Z6568 u64 64),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z7300 u44 44) u80 80),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨Z561,(R (R (R Z5106 u14 14) u78 78) u87 87),Z561,Z561⟩,⟨(R u29 Z1502 29),(R (R Z5824 u103 103) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u104 Z2478 104),(R Z6735 u68 68),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3596,(R (R Z7470 u44 44) u80 80),Z3596,Z3596⟩⟩,⟨⟨(R Z907 u20 20),(R Z5197 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1791,Z6114,Z1791,Z1791⟩,⟨(R Z2651 u20 20),(R (R Z6841 u44 44) u68 68),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3854,(R Z7716 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z4789 u20 20) u100 100),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u24 (R Z1227 u20 20) 24),(R (R Z5427 u87 87) u120 120),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨Z2171,Z6390,Z2171,Z2171⟩,⟨Z2999,(R Z7144 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z447 65),Z5006,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1416,(R Z5588 u100 100),Z1416,Z1416⟩,⟨(R u109 Z2317 109),(R Z6632 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3366,(R Z7355 u44 44),Z3366,Z3366⟩⟩,⟨⟨Z594,(R (R Z5127 u14 14) u78 78),Z594,Z594⟩,⟨(R u29 Z1564 29),(R Z5976 u68 68),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R Z6760 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3651,(R Z7494 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R Z959 u20 20),Z5259,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u45 Z1886 45),Z6172,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2737,(R (R (R Z6868 u44 44) u64 64) u68 68),Z2737,Z2737⟩,⟨Z3881,(R Z7751 u44 44),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z7757,(R u1 Z5 1)⟩,⟨Z982,(R Z5287 u103 103),Z982,Z982⟩,⟨Z1924,Z6196,Z1924,Z1924⟩,⟨Z2754,(R Z6874 u68 68),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z226 65),(R Z4809 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1286 93),(R Z5439 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2176,Z6414,Z2176,Z2176⟩,⟨(R u63 Z3018 63),(R Z7156 u44 44),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z483,(R (R (R Z5057 u14 14) u20 20) u78 78),Z483,Z483⟩,⟨Z1425,Z5606,Z1425,Z1425⟩,⟨(R u109 Z2322 109),(R Z6644 u44 44),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3376,(R Z7363 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z5132 u14 14) u78 78),(R (R Z613 u68 68) u80 80),(R (R Z613 u68 68) u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5992 u68 68),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2524 49),(R Z6766 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3672,Z7526,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4175 u14 14) u78 78) u120 120),Z7785,(R u65 Z34 65)⟩,⟨Z1042,(R (R Z5329 u20 20) u87 87),Z1042,Z1042⟩,⟨(R u104 Z1963 104),Z6256,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u63 Z2796 63),(R Z6952 u44 44),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z292,(R (R Z4864 u100 100) u120 120),Z292,Z292⟩,⟨Z1343,Z5489,Z1343,Z1343⟩,⟨(R Z2212 u44 44),Z6500,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7200 u80 80),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z515,(R (R (R Z5075 u14 14) u20 20) u78 78),Z515,Z515⟩,⟨(R Z1463 u124 124),(R Z5670 u100 100),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2360 109),Z6676,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3470,(R (R Z7404 u44 44) u80 80),Z3470,Z3470⟩⟩,⟨⟨Z767,(R (R (R Z5152 u14 14) u78 78) u100 100),Z767,Z767⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6028 u64 64) u68 68),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2557 113),(R (R Z6788 u68 68) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3735,(R Z7590 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4739,(R Z7824 u44 44),(R u65 Z70 65)⟩,⟨Z1131,(R (R Z5359 u20 20) u120 120),Z1131,Z1131⟩,⟨(R Z2002 u40 40),(R Z6314 u80 80),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u24 Z2853 24),(R Z7061 u44 44),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z325,(R (R Z4916 u14 14) u78 78),Z325,Z325⟩,⟨Z1369,(R (R Z5532 u87 87) u100 100),Z1369,Z1369⟩,⟨Z2236,Z6546,Z2236,Z2236⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7278,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z547,(R (R Z5093 u14 14) u78 78),Z547,Z547⟩,⟨(R u93 Z1491 93),(R (R Z5757 u100 100) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R Z6706 u64 64),Z2435,Z2435⟩,⟨Z3546,(R Z7448 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z799 u14 14),(R (R (R Z5174 u14 14) u78 78) u120 120),(R Z799 u14 14),(R Z799 u14 14)⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z6813 u68 68),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3799,(R Z7629 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4764 u14 14) u78 78) u120 120),Z7844,(R u65 Z127 65)⟩,⟨(R u24 Z1205 24),(R Z5398 u20 20),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2144,Z6350,Z2144,Z2144⟩,⟨Z2979,Z7097,Z2979,Z2979⟩⟩,⟨⟨Z364,(R (R Z4969 u87 87) u100 100),Z364,Z364⟩,⟨Z1395,(R (R Z5560 u87 87) u103 103),Z1395,Z1395⟩,⟨(R u45 Z2298 45),Z6582,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3328,(R (R Z7306 u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨Z566,(R (R (R (R Z5111 u14 14) u78 78) u87 87) u120 120),Z566,Z566⟩,⟨(R u93 Z1527 93),(R Z5858 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R Z6745 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3619,(R Z7475 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z924,(R Z5212 u100 100),Z924,Z924⟩,⟨(R Z1815 u100 100),Z6132,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R Z6849 u44 44) u68 68),(R (R (R Z2679 u100 100) u120 120) u124 124),(R (R (R Z2679 u100 100) u120 120) u124 124)⟩,⟨Z3862,(R Z7731 u64 64),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4130 u14 14) u78 78),Z7764,(R u1 Z18 1)⟩,⟨Z986,Z5296,Z986,Z986⟩,⟨(R Z1946 u40 40),Z6210,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2778,(R Z6878 u68 68),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4822 u87 87) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,Z5452,Z1307,Z1307⟩,⟨Z2180,Z6428,Z2180,Z2180⟩,⟨(R (R Z3047 u124 124) u127 127),Z7165,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z495,(R (R Z5061 u14 14) u78 78),Z495,Z495⟩,⟨Z1440,(R Z5615 u100 100),Z1440,Z1440⟩,⟨(R u109 Z2326 109),(R (R Z6652 u44 44) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3386,(R Z7377 u44 44),Z3386,Z3386⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),(R (R (R Z5138 u14 14) u78 78) u100 100),(R (R Z617 u68 68) u80 80),(R (R Z617 u68 68) u80 80)⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z6004 u44 44) u68 68),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u49 Z2529 49),(R Z6773 u68 68),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3680,Z7535,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4314 u87 87),Z7789,(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),(R (R Z5334 u20 20) u87 87),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1968,Z6272,Z1968,Z1968⟩,⟨(R u63 Z2805 63),(R Z7008 u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z297 u78 78),Z4887,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1349,Z5501,Z1349,Z1349⟩,⟨Z2217,Z6514,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7222,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z524,(R (R (R Z5079 u14 14) u20 20) u78 78),Z524,Z524⟩,⟨(R u29 Z1469 29),Z5693,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2384 45),Z6682,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3491,(R Z7413 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5158 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6038,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),(R (R (R Z6792 u64 64) u68 68) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3756,(R Z7598 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4751 u14 14) u78 78),(R Z7828 u44 44),(R u1 Z89 1)⟩,⟨(R Z1143 u88 88),(R (R Z5373 u20 20) u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u120 120),(R Z6326 u80 80),(R (R u104 (R Z2080 u103 103) 104) u120 120),(R (R u104 (R Z2080 u103 103) 104) u120 120)⟩,⟨(R u113 Z2921 113),(R Z7069 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4926,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1380,(R Z5536 u87 87),Z1380,Z1380⟩,⟨Z2240,Z6554,Z2240,Z2240⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7286 u64 64),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z554,(R (R Z5097 u14 14) u78 78),Z554,Z554⟩,⟨(R u93 Z1495 93),(R (R Z5784 u100 100) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R Z6716 u68 68) u80 80),(R (R (R Z2460 u40 40) u44 44) u64 64),(R (R (R Z2460 u40 40) u44 44) u64 64)⟩,⟨Z3572,(R (R Z7454 u44 44) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5181 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1761 u100 100),Z6090,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2615 113),(R Z6829 u68 68),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3818,(R Z7696 u64 64),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4773,(R Z7851 u64 64),(R Z139 u68 68)⟩,⟨(R u24 Z1215 24),(R (R Z5413 u20 20) u120 120),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2157 u44 44),Z6368,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2991,(R Z7121 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u104 Z383 104),Z4979,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1408,(R Z5566 u87 87),Z1408,Z1408⟩,⟨(R u45 Z2303 45),Z6590,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,Z7322,Z3339,Z3339⟩⟩,⟨⟨Z571,(R (R Z5118 u14 14) u78 78),Z571,Z571⟩,⟨(R u93 Z1533 93),(R Z5960 u68 68),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2508 113),(R Z6750 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3635,(R Z7481 u80 80),Z3635,Z3635⟩⟩,⟨⟨Z930,(R Z5223 u87 87),Z930,Z930⟩,⟨Z1828,Z6148,Z1828,Z1828⟩,⟨(R u113 Z2708 113),(R Z6854 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3868,Z7736,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4147 u14 14) u78 78),(R Z7776 u44 44),(R u65 Z22 65)⟩,⟨Z1024,(R (R Z5313 u20 20) u87 87),Z1024,Z1024⟩,⟨(R u104 Z1951 104),Z6220,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R Z2782 u120 120),(R (R Z6883 u64 64) u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z270,Z4838,Z270,Z270⟩,⟨Z1327,(R Z5460 u120 120),Z1327,Z1327⟩,⟨Z2185,Z6440,Z2185,Z2185⟩,⟨(R Z3051 u127 127),Z7177,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z505,(R (R (R Z5065 u14 14) u78 78) u103 103),Z505,Z505⟩,⟨Z1445,(R Z5634 u120 120),Z1445,Z1445⟩,⟨(R u45 Z2331 45),Z6660,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3427,(R (R Z7382 u44 44) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5142 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1629 u64 64),(R Z6012 u68 68),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2549 113),(R (R Z6778 u64 64) u68 68),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3707,(R Z7547 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u103 103),(R Z7795 u64 64),(R u1 Z42 1)⟩,⟨Z1102,(R (R Z5342 u20 20) u100 100),Z1102,Z1102⟩,⟨Z1990,Z6284,Z1990,Z1990⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R Z7021 u44 44) u64 64),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z308,(R (R (R Z4907 u14 14) u78 78) u87 87),Z308,Z308⟩,⟨Z1355,(R Z5515 u87 87),Z1355,Z1355⟩,⟨Z2223,Z6525,Z2223,Z2223⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7258 u44 44),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z536,(R (R (R Z5083 u14 14) u20 20) u78 78),Z536,Z536⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5717 u103 103),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6690,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3498,(R Z7421 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z784,(R (R Z5163 u14 14) u78 78),Z784,Z784⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6058,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z6799 u44 44) u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3763,(R Z7604 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4755 u14 14) u78 78),(R (R Z7832 u44 44) u64 64),(R u1 Z99 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z5378 u20 20) u100 100) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),(R Z6334 u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,(R Z7078 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),(R Z4939 u20 20),(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1385,(R (R Z5545 u87 87) u100 100),Z1385,Z1385⟩,⟨Z2275,Z6562,Z2275,Z2275⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7291 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z558,(R (R (R Z5103 u14 14) u78 78) u87 87),Z558,Z558⟩,⟨(R u93 Z1499 93),(R Z5803 u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u104 Z2472 104),(R Z6731 u68 68),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3579,(R (R Z7460 u64 64) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z883,(R (R Z5194 u20 20) u87 87),Z883,Z883⟩,⟨Z1770,(R Z6100 u64 64),Z1770,Z1770⟩,⟨Z2628,(R Z6835 u68 68),Z2628,Z2628⟩,⟨Z3828,(R Z7712 u44 44),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4784 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (R Z5423 u87 87) u103 103),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨Z2165,Z6382,Z2165,Z2165⟩,⟨(R Z2995 u124 124),Z7133,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4994 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z5577 u87 87) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2314 109),(R Z6598 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R Z7331 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z579,(R (R Z5122 u14 14) u78 78),Z579,Z579⟩,⟨(R u29 Z1555 29),(R (R Z5970 u68 68) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2512 113),(R (R Z6757 u44 44) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3644,(R Z7486 u80 80),Z3644,Z3644⟩⟩,⟨⟨Z934,(R Z5233 u87 87),Z934,Z934⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨(R u113 Z2726 113),(R (R Z6865 u44 44) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3876,(R Z7748 u44 44),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z7780 u44 44),(R u65 Z26 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z5322 u20 20),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1957,Z6238,Z1957,Z1957⟩,⟨(R Z2786 u120 120),(R Z6932 u80 80),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z277,(R Z4851 u103 103),Z277,Z277⟩,⟨Z1336,(R Z5477 u120 120),Z1336,Z1336⟩,⟨Z2189,(R Z6448 u64 64),Z2189,Z2189⟩,⟨(R u60 Z3067 60),(R Z7191 u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z509,(R (R (R Z5069 u14 14) u78 78) u120 120),Z509,Z509⟩,⟨Z1453,Z5657,Z1453,Z1453⟩,⟨(R u45 Z2337 45),Z6668,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3464,Z7389,Z3464,Z3464⟩⟩,⟨⟨Z729,(R (R (R Z5148 u14 14) u78 78) u100 100),Z729,Z729⟩,⟨(R Z1654 u88 88),(R Z6020 u68 68),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z6783 u68 68) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3718,(R (R Z7551 u44 44) u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4568 u100 100),(R Z7820 u44 44),(R u65 Z66 65)⟩,⟨(R u24 Z1111 24),(R (R Z5353 u20 20) u100 100),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1998 u40 40),(R Z6294 u80 80),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R (R Z2839 u87 87) u103 103) u127 127),(R Z7030 u64 64),(R (R (R Z2839 u87 87) u103 103) u127 127),(R (R (R Z2839 u87 87) u103 103) u127 127)⟩⟩,⟨⟨Z320,(R (R (R Z4911 u14 14) u78 78) u100 100),Z320,Z320⟩,⟨Z1359,(R Z5525 u87 87),Z1359,Z1359⟩,⟨Z2230,Z6536,Z2230,Z2230⟩,⟨Z3205,(R Z7273 u44 44),Z3205,Z3205⟩⟩,⟨⟨Z543,(R (R Z5089 u14 14) u78 78),Z543,Z543⟩,⟨(R u93 Z1487 93),Z5736,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6696,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3505,(R (R Z7443 u64 64) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z794,(R (R (R (R Z5168 u14 14) u78 78) u103 103) u120 120),Z794,Z794⟩,⟨Z1734,Z6066,Z1734,Z1734⟩,⟨(R u49 Z2591 49),(R (R Z6805 u64 64) u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3773,(R (R Z7617 u44 44) u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4760 u14 14) u78 78) u103 103),(R Z7839 u64 64),(R u1 Z103 1)⟩,⟨(R u24 Z1158 24),(R (R Z5390 u20 20) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2121 109),(R Z6342 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2959 60),Z7082,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4946 u20 20),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1391,(R Z5552 u87 87),Z1391,Z1391⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6574 u44 44),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3317,(R Z7301 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z562,(R (R (R (R Z5107 u14 14) u78 78) u87 87) u103 103),Z562,Z562⟩,⟨(R u29 Z1504 29),(R (R Z5828 u103 103) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2484 u80 80),(R Z6738 u68 68),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3613,(R (R Z7471 u44 44) u80 80),Z3613,Z3613⟩⟩,⟨⟨Z908,(R (R Z5198 u20 20) u100 100),Z908,Z908⟩,⟨Z1811,Z6118,Z1811,Z1811⟩,⟨(R (R (R Z2675 u100 100) u120 120) u124 124),(R Z6843 u68 68),(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R (R Z2675 u100 100) u120 120) u124 124)⟩,⟨Z3858,(R (R Z7717 u44 44) u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4795 u20 20) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R Z5433 u100 100),Z1254,Z1254⟩,⟨Z2172,(R Z6400 u64 64),Z2172,Z2172⟩,⟨(R u60 Z3003 60),(R Z7152 u44 44),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z455,(R Z5008 u120 120),Z455,Z455⟩,⟨(R u60 Z1417 60),(R Z5590 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2318 109),(R Z6634 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3368,Z7356,Z3368,Z3368⟩⟩,⟨⟨Z595,(R (R (R Z5128 u14 14) u78 78) u100 100),Z595,Z595⟩,⟨(R u29 Z1565 29),(R Z5978 u68 68),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R Z6762 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3653,Z7496,Z3653,Z3653⟩⟩,⟨⟨(R Z960 u20 20),(R Z5264 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z1905 109),(R Z6174 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R Z6869 u68 68),Z2743,Z2743⟩,⟨Z3882,(R Z7752 u44 44),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4074,(R Z7758 u64 64),(R u1 Z8 1)⟩,⟨(R Z983 u87 87),(R (R Z5288 u103 103) u120 120),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1931,Z6198,Z1931,Z1931⟩,⟨Z2757,(R Z6875 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z227 65),(R Z4815 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1287 93),(R Z5444 u100 100),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2177,Z6416,Z2177,Z2177⟩,⟨Z3041,(R (R Z7157 u44 44) u64 64),Z3041,Z3041⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z5058 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u60 Z1426 60),(R (R Z5609 u100 100) u103 103),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2323 109),(R Z6645 u44 44),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,Z7364,Z3378,Z3378⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z5133 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5994 u68 68),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2525 49),(R Z6768 u68 68),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3674,(R Z7530 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4176 u14 14) u78 78) u120 120),(R Z7786 u64 64),Z35⟩,⟨(R u29 Z1044 29),(R (R (R Z5330 u20 20) u87 87) u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1965 104),Z6258,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2797,(R Z6985 u44 44),Z2797,Z2797⟩⟩,⟨⟨(R Z294 u78 78),(R Z4876 u103 103),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1345,(R Z5490 u120 120),Z1345,Z1345⟩,⟨(R Z2213 u44 44),(R Z6508 u44 44),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R Z7201 u64 64) u80 80),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z518,(R (R (R Z5076 u14 14) u20 20) u78 78),Z518,Z518⟩,⟨(R Z1464 u124 124),(R Z5676 u120 120),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2361 109),Z6678,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3472,(R Z7406 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R (R Z5153 u14 14) u78 78) u100 100) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6030,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z6789 u68 68) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3737,Z7592,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4740,(R Z7825 u44 44),(R u65 Z71 65)⟩,⟨Z1140,(R Z5364 u20 20),Z1140,Z1140⟩,⟨(R u104 Z2071 104),(R Z6316 u80 80),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R (R Z2861 u40 40) u64 64),Z7063,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z328,(R (R (R Z4917 u14 14) u78 78) u120 120),Z328,Z328⟩,⟨Z1370,(R Z5533 u87 87),Z1370,Z1370⟩,⟨Z2237,Z6548,Z2237,Z2237⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7279,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z548,(R (R (R Z5094 u14 14) u78 78) u103 103),Z548,Z548⟩,⟨(R u93 Z1492 93),(R (R (R Z5764 u100 100) u103 103) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6708 u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3547,(R Z7449 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z802,(R (R Z5176 u14 14) u78 78),Z802,Z802⟩,⟨Z1756,Z6082,Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z6814 u68 68),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3800,Z7688,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4766 u14 14) u78 78),(R Z7845 u64 64),(R u65 Z128 65)⟩,⟨(R u24 Z1209 24),(R Z5401 u20 20),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2145,Z6358,Z2145,Z2145⟩,⟨Z2982,(R Z7100 u44 44),Z2982,Z2982⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4971 u87 87) u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1396,(R (R Z5561 u87 87) u103 103),Z1396,Z1396⟩,⟨(R u45 Z2299 45),Z6584,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,Z7310,Z3333,Z3333⟩⟩,⟨⟨Z567,(R (R (R Z5113 u14 14) u78 78) u87 87),Z567,Z567⟩,⟨(R u93 Z1528 93),(R Z5954 u68 68),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),(R (R Z6747 u64 64) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3620,(R Z7477 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z925,Z5216,Z925,Z925⟩,⟨(R Z1817 u103 103),Z6134,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z6851 u68 68),(R (R (R Z2680 u100 100) u120 120) u124 124),(R (R (R Z2680 u100 100) u120 120) u124 124)⟩,⟨Z3863,(R Z7732 u64 64),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4132 u14 14) u78 78),(R Z7765 u64 64),(R u65 Z19 65)⟩,⟨(R Z988 u87 87),(R Z5299 u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1947 u40 40),Z6212,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2779,(R Z6879 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z244,(R Z4830 u103 103),Z244,Z244⟩,⟨Z1309,Z5457,Z1309,Z1309⟩,⟨Z2182,Z6430,Z2182,Z2182⟩,⟨(R (R Z3048 u124 124) u127 127),Z7168,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z499,(R (R Z5062 u14 14) u78 78),Z499,Z499⟩,⟨Z1441,(R Z5621 u120 120),Z1441,Z1441⟩,⟨(R u109 Z2328 109),Z6654,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,(R Z7378 u44 44),Z3413,Z3413⟩⟩,⟨⟨Z618,(R (R Z5139 u14 14) u78 78),Z618,Z618⟩,⟨Z1606,(R Z6006 u68 68),Z1606,Z1606⟩,⟨(R u49 Z2530 49),(R Z6774 u68 68),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3682,Z7536,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4316 u87 87),(R Z7790 u64 64),(R u1 Z39 1)⟩,⟨(R Z1091 u87 87),(R (R Z5335 u20 20) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1969,Z6274,Z1969,Z1969⟩,⟨(R u63 Z2807 63),(R Z7016 u44 44),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4904 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1350,(R Z5504 u120 120),Z1350,Z1350⟩,⟨Z2219,Z6518,Z2219,Z2219⟩,⟨Z3158,(R Z7241 u44 44),Z3158,Z3158⟩⟩,⟨⟨Z528,(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),Z528,Z528⟩,⟨(R u29 Z1471 29),(R Z5694 u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6684,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3493,(R (R Z7416 u44 44) u80 80),Z3493,Z3493⟩⟩,⟨⟨Z776,(R (R Z5159 u14 14) u78 78),Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6042 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z6793 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3758,Z7599,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4752 u14 14) u20 20) u78 78),(R (R Z7829 u44 44) u64 64),(R u1 Z90 1)⟩,⟨(R Z1144 u88 88),(R (R (R Z5374 u20 20) u100 100) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R Z6328 u80 80),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u100 100) u103 103) 104) u120 120)⟩,⟨(R u113 Z2927 113),(R Z7072 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z4929 u103 103),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1382,(R (R Z5538 u87 87) u120 120),Z1382,Z1382⟩,⟨Z2241,Z6556,Z2241,Z2241⟩,⟨Z3306,Z7287,Z3306,Z3306⟩⟩,⟨⟨Z555,(R (R (R Z5098 u14 14) u78 78) u120 120),Z555,Z555⟩,⟨(R u93 Z1496 93),(R (R Z5792 u103 103) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R Z6724 u44 44) u68 68),(R (R (R Z2461 u40 40) u44 44) u64 64),(R (R (R Z2461 u40 40) u44 44) u64 64)⟩,⟨Z3574,(R Z7455 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1762 u100 100),Z6092,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2616 113),(R Z6830 u68 68),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3821,(R Z7698 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z156,(R Z4774 u100 100),(R Z7852 u64 64),Z156⟩,⟨(R u24 Z1216 24),(R Z5418 u87 87),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2158 u44 44),(R Z6374 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2992,(R Z7130 u44 44),Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4980,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1409,(R (R Z5568 u87 87) u120 120),Z1409,Z1409⟩,⟨(R u45 Z2306 45),Z6592,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3341,Z7323,Z3341,Z3341⟩⟩,⟨⟨Z573,(R (R (R Z5119 u14 14) u78 78) u103 103),Z573,Z573⟩,⟨(R u93 Z1535 93),(R Z5962 u68 68),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2509 113),(R Z6751 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3639,(R (R Z7482 u64 64) u80 80),Z3639,Z3639⟩⟩,⟨⟨Z931,(R (R Z5227 u87 87) u103 103),Z931,Z931⟩,⟨Z1834,Z6150,Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3873,Z7737,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4151 u14 14) u78 78) u100 100),(R Z7777 u44 44),(R u65 Z23 65)⟩,⟨Z1030,(R Z5316 u20 20),Z1030,Z1030⟩,⟨(R u104 Z1953 104),Z6228,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R Z2783 u120 120),(R Z6886 u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4839 u100 100),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1329,(R (R Z5469 u100 100) u120 120),Z1329,Z1329⟩,⟨Z2186,Z6442,Z2186,Z2186⟩,⟨(R u60 Z3054 60),(R Z7181 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z5066 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1447,(R Z5639 u120 120),Z1447,Z1447⟩,⟨(R u45 Z2332 45),Z6662,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3437,Z7384,Z3437,Z3437⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5143 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,(R Z6014 u68 68),Z1639,Z1639⟩,⟨(R u113 Z2550 113),(R (R Z6779 u68 68) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3708,(R Z7548 u44 44),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4408 u87 87) u120 120),(R Z7796 u64 64),(R u1 Z43 1)⟩,⟨(R u24 Z1106 24),(R Z5345 u20 20),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1994,Z6288,Z1994,Z1994⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z7022,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z309,(R (R Z4908 u14 14) u78 78),Z309,Z309⟩,⟨Z1356,(R (R Z5517 u87 87) u120 120),Z1356,Z1356⟩,⟨Z2224,Z6528,Z2224,Z2224⟩,⟨(R (R Z3182 u61 61) u64 64),Z7260,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z539,(R (R (R (R Z5084 u14 14) u20 20) u78 78) u120 120),Z539,Z539⟩,⟨(R u93 Z1484 93),Z5719,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6692,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3500,(R (R Z7422 u64 64) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z785,(R (R (R Z5165 u14 14) u78 78) u103 103),Z785,Z785⟩,⟨Z1712,Z6060,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R Z6801 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3764,(R Z7613 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4756 u14 14) u78 78),Z7835,(R u1 Z100 1)⟩,⟨(R u24 Z1149 24),(R Z5384 u20 20),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2110 109),(R Z6336 u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2946,(R Z7079 u80 80),Z2946,Z2946⟩⟩,⟨⟨Z353,(R Z4940 u20 20),Z353,Z353⟩,⟨Z1388,(R (R (R Z5547 u87 87) u100 100) u120 120),Z1388,Z1388⟩,⟨Z2281,Z6564,Z2281,Z2281⟩,⟨(R (R Z3314 u120 120) u127 127),(R Z7292 u64 64),(R (R Z3314 u120 120) u127 127),(R (R Z3314 u120 120) u127 127)⟩⟩,⟨⟨Z559,(R (R (R Z5104 u14 14) u78 78) u87 87),Z559,Z559⟩,⟨Z1500,(R Z5812 u120 120),Z1500,Z1500⟩,⟨Z2473,(R (R Z6733 u68 68) u80 80),Z2473,Z2473⟩,⟨Z3591,(R (R Z7468 u44 44) u80 80),Z3591,Z3591⟩⟩,⟨⟨(R Z904 u20 20),(R Z5195 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1788,Z6102,Z1788,Z1788⟩,⟨(R u60 Z2633 60),(R Z6837 u68 68),(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3829,(R Z7714 u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4785 u20 20) u87 87),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u24 (R Z1224 u20 20) 24),(R Z5424 u87 87),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨Z2166,Z6386,Z2166,Z2166⟩,⟨(R Z2996 u124 124),(R Z7138 u44 44),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5002 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1413,(R (R Z5582 u87 87) u120 120),Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R Z6600 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,Z7349,Z3357,Z3357⟩⟩,⟨⟨Z582,(R (R (R Z5123 u14 14) u78 78) u120 120),Z582,Z582⟩,⟨(R u29 Z1556 29),(R (R Z5972 u68 68) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2513 113),(R Z6758 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3645,(R (R Z7487 u64 64) u80 80),Z3645,Z3645⟩⟩,⟨⟨Z936,Z5236,Z936,Z936⟩,⟨(R u45 Z1873 45),(R Z6168 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,(R (R Z6866 u44 44) u68 68),Z2731,Z2731⟩,⟨Z3878,(R Z7749 u44 44),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4167 u14 14) u78 78),(R (R Z7781 u44 44) u64 64),(R u65 Z27 65)⟩,⟨(R Z1039 u68 68),(R (R Z5323 u20 20) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1960,Z6244,Z1960,Z1960⟩,⟨Z2787,(R (R Z6939 u44 44) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z285,Z4854,Z285,Z285⟩,⟨Z1337,Z5479,Z1337,Z1337⟩,⟨Z2204,Z6494,Z2204,Z2204⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z7195 u44 44) u80 80),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z5071 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1456,(R Z5659 u120 120),Z1456,Z1456⟩,⟨(R u109 Z2356 109),(R Z6670 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,Z7390,Z3465,Z3465⟩⟩,⟨⟨Z747,(R (R (R (R Z5149 u14 14) u78 78) u100 100) u103 103),Z747,Z747⟩,⟨(R Z1655 u80 80),(R Z6022 u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2554 113),(R (R Z6784 u68 68) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3719,Z7559,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4733 u14 14) u78 78),(R Z7821 u44 44),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z5355 u20 20) u103 103),Z1114,Z1114⟩,⟨(R Z1999 u40 40),(R Z6298 u80 80),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2841,(R Z7033 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z321,(R (R Z4912 u14 14) u78 78),Z321,Z321⟩,⟨Z1360,(R Z5526 u87 87),Z1360,Z1360⟩,⟨Z2231,(R Z6542 u44 44),Z2231,Z2231⟩,⟨Z3207,(R Z7274 u44 44),Z3207,Z3207⟩⟩,⟨⟨Z544,(R (R Z5090 u14 14) u78 78),Z544,Z544⟩,⟨(R u93 Z1488 93),(R Z5739 u120 120),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R Z6698 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3506,(R Z7444 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z795,(R (R (R Z5170 u14 14) u78 78) u103 103),Z795,Z795⟩,⟨Z1735,Z6068,Z1735,Z1735⟩,⟨(R u113 Z2602 113),(R Z6808 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3774,Z7624,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4761 u14 14) u78 78),(R Z7841 u64 64),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5392 u20 20) u103 103),Z1167,Z1167⟩,⟨(R u109 Z2122 109),(R Z6344 u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2962 60),Z7085,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z358,(R (R Z4948 u20 20) u120 120),Z358,Z358⟩,⟨Z1392,(R (R Z5555 u87 87) u120 120),Z1392,Z1392⟩,⟨(R (R Z2293 u100 100) u124 124),(R Z6576 u44 44),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3318,(R Z7302 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z563,(R (R (R Z5108 u14 14) u78 78) u87 87),Z563,Z563⟩,⟨(R u29 Z1505 29),(R (R Z5833 u103 103) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R Z6741 u44 44) u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3614,(R (R Z7472 u44 44) u80 80),Z3614,Z3614⟩⟩,⟨⟨Z920,(R (R Z5200 u20 20) u103 103),Z920,Z920⟩,⟨(R (R Z1812 u100 100) u103 103),Z6126,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6844 u68 68),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,⟨Z3859,Z7719,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4799 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u29 Z1255 29),Z5434,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2173,Z6408,Z2173,Z2173⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7153 u44 44),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z459,Z5010,Z459,Z459⟩,⟨Z1419,(R Z5594 u120 120),Z1419,Z1419⟩,⟨(R u109 Z2319 109),(R Z6636 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3372,Z7357,Z3372,Z3372⟩⟩,⟨⟨Z601,(R (R Z5129 u14 14) u78 78),Z601,Z601⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5980 u68 68),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2521 113),(R (R Z6763 u64 64) u68 68),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3654,(R Z7500 u64 64),Z3654,Z3654⟩⟩,⟨⟨Z962,(R (R Z5273 u100 100) u120 120),Z962,Z962⟩,⟨(R u109 Z1906 109),Z6178,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,(R Z6870 u68 68),Z2748,Z2748⟩,⟨Z3883,(R (R Z7753 u44 44) u64 64),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32267 ok32267)
