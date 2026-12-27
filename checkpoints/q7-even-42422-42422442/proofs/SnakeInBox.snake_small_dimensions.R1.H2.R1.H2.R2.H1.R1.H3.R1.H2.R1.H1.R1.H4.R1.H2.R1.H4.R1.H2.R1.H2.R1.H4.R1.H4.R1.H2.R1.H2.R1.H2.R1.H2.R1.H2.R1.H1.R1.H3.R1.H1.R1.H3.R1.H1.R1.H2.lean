import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s35502 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 129753378816036) (lf 57349)) (node (lf 1368227) (lf 1134999474738790440) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 94569274638376) (lf 1613893) (lf 1613893)) (node (lf 128108474212521) (lf 698140415546802196) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 84122371432583) (lf 10200834072) (lf 9002839860469435924516) (lf 84122371432583)) (node (lf 128104447385737) (lf 7084261376612771282968) (lf 128104447385737) (lf 128104447385737)) (node (lf 130856783528078) (lf 8265006130714777223212) (lf 130856783528078) (lf 130856783528078)) (node (lf 141303419363561) (lf 1107975678689460260) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11745239183) (lf 864785690951942188) (lf 1153056760107286632) (lf 11745239183)) (node (lf 1369155863667130408) (lf 7084261378811794538524) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 15101272217) (lf 9298122882434240004148) (lf 15101272217) (lf 15101272217)) (node (lf 210014640652382) (lf 1130531064315183192) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 963853893275631750) (lf 1008911880586788928) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 516123) (lf 8855446047466539712540) (lf 516123) (lf 516123)) (node (lf 843877) (lf 85221278613512) (lf 843877) (lf 843877)) (node (lf 3211559) (lf 738667310071709708) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1089541) (lf 3252619) (lf 12348686392) (lf 1089541)) (node (lf 125906229502117) (lf 1008901983707070510) (lf 125906229502117) (lf 125906229502117)) (node (lf 1761415) (lf 8855247895680004816936) (lf 1761415) (lf 1761415)) (node (lf 68727060930605) (lf 738675561106538518) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7379382255801213173892) (lf 774708756574732316) (lf 972868784883367974) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 16443449555) (lf 98967723868206) (lf 16443449555) (lf 16443449555)) (node (lf 8389566579) (lf 1071947981182058534) (lf 8389566579) (lf 8389566579))) (node (node (lf 3422740499) (lf 864786790262095907) (lf 3422740499) (lf 3422740499)) (node (lf 64325255864357) (lf 6420241642551826022428) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 16107044940) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 140753461534830) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 138549404860492) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 7895981169550786134046) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 1130484879725854732) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 17181032462) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 15838576720) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 900825488254632000) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 8855401018067335692328) (lf 15638012101) (lf 15638012101)) (node (lf 1080994218402152620) (lf 16845930564) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 24740957888517) (lf 1080953531236483100) (lf 8781623057767711047736) (lf 24740957888517)) (node (lf 1062944631225090188) (lf 7896017195049270280216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269854576788) (lf 8265006131814288850990) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16577872102) (lf 1130537659237564472) (lf 16577872102) (lf 16577872102))) (node (node (lf 10268876947) (lf 98966985867316) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025301) (lf 8855220867485170778140) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980386013) (lf 8265105220901695832128) (lf 16980386013) (lf 16980386013)) (node (lf 3244301) (lf 17180983304) (lf 3244301) (lf 3244301))) (node (node (lf 253979) (lf 83572548010008) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 8264952079822667284510) (lf 12953559197) (lf 12953559197)) (node (lf 15906676901) (lf 1130531059214909452) (lf 15906676901) (lf 15906676901)) (node (lf 3375437) (lf 9932767252) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1122439) (lf 105562780491840) (lf 135255768875116) (lf 1122439)) (node (lf 7046766629) (lf 6346382606463792283672) (lf 7046766629) (lf 7046766629)) (node (lf 51132727140421) (lf 7379508371979579588652) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040911023) (lf 747687708499165220) (lf 16040911023) (lf 16040911023))) (node (node (lf 774704907278172292) (lf 1008893184392585246) (lf 1062968266563715152) (lf 774704907278172292)) (node (lf 1071961176664260774) (lf 8855337958876459368472) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1777753) (lf 131953475846196) (lf 1777753) (lf 1777753)) (node (lf 1693417238545760312) (lf 1130538759554515012) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 17044108140563) (lf 14362632278) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953443865) (lf 7379562406379015110684) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826975) (lf 9298239994716249522262) (lf 1826975) (lf 1826975)) (node (lf 3440925) (lf 1153040260990173192) (lf 3440925) (lf 3440925))) (node (node (lf 8117414155484147122316) (lf 774706006990356510) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 900806791993557022) (lf 12953575583) (lf 12953575583)) (node (lf 16577847527) (lf 828747553117241358) (lf 16577847527) (lf 16577847527)) (node (lf 3440987) (lf 130851950936086) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 17181212708) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 864785696119324716) (lf 29140078370853) (lf 29140078370853)) (node (lf 11953832472922519257092) (lf 8264916056523206393896) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8855486620552901755048) (lf 1130493676355878932) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 110511187370119) (lf 900803493190197272) (lf 8560262117887677497380) (lf 110511187370119)) (node (lf 1044928033423917192) (lf 8264852997332330070040) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192777) (lf 7896107278036934131756) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541484) (lf 828753601303609382) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 96217938911367) (lf 94568939356204) (lf 96217938911367) (lf 96217938911367)) (node (lf 7717953587) (lf 8264852999531353325596) (lf 7717953587) (lf 7717953587)) (node (lf 778333) (lf 12885524544) (lf 778333) (lf 778333)) (node (lf 141304224686273) (lf 1130537661385048152) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 13745439023113) (lf 1135012670153392192) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548467) (lf 6420223629252828135454) (lf 1548467) (lf 1548467)) (node (lf 106994141370981130044981282) (lf 1044920334828765192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 972854491232206860) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 130854232637496) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 864790094165835828) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 48933703852101) (lf 123156577386536) (lf 48933703852101) (lf 48933703852101)) (node (lf 68726792233005) (lf 85222218137622) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7379454317793767399556) (lf 810737553593761820) (lf 8781623047872106397734) (lf 7379454317793767399556)) (node (lf 7315234829) (lf 9297933715856727310360) (lf 7315234829) (lf 7315234829)) (node (lf 16443482329) (lf 8855247898978539700270) (lf 16443482329) (lf 16443482329)) (node (lf 139104664576181) (lf 1107976778201088038) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 963865988708352046) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337380) (lf 7379472334386467536924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728667) (lf 138552827412566) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 666607517010395144) (lf 3350935) (lf 3350935))) (node (node (lf 119309428007063) (lf 1135030262339436640) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575925) (lf 6641611579735509680158) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 738675560435449868) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 828740402130911246) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 89620399390744) (lf 2097232) (lf 13221798021)) (node (lf 2751782949) (lf 1135012668878323776) (lf 2751782949) (lf 2751782949)) (node (lf 15638012041) (lf 9298239969427482083368) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 16846094424) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 774706001822973982) (lf 1153056756886061112) (lf 9887797121270128132100)) (node (lf 1433647) (lf 10201169944) (lf 1433647) (lf 1433647)) (node (lf 12617996333166656897046) (lf 9298059828740921819182) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 7986913385) (lf 138001863278660) (lf 7986913385) (lf 7986913385))) (node (node (lf 86321931657349) (lf 1080962877555081268) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 810733699934355484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16980353181) (lf 9298167925027583557696) (lf 16980353181) (lf 16980353181)) (node (lf 3326223) (lf 7969741112153366380552) (lf 3326223) (lf 3326223))) (node (node (lf 1269899) (lf 711654512695427100) (lf 1269899) (lf 1269899)) (node (lf 16980091061) (lf 109961766567966) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041038983332) (lf 1130534357749841932) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3539277) (lf 135249863294996) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208417415) (lf 123156242235488) (lf 135256305746036) (lf 11208417415)) (node (lf 3825541129) (lf 7084252369413516525592) (lf 3825541129) (lf 3825541129)) (node (lf 59928551661581) (lf 8855247897879028072492) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856946257) (lf 882795697320525860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 25840603750407) (lf 783718705078321192) (lf 1062977062656868432) (lf 25840603750407)) (node (lf 3154485289) (lf 1080947480969445400) (lf 3154485289) (lf 3154485289)) (node (lf 5973401673) (lf 7896071253637961613364) (lf 5973401673) (lf 5973401673)) (node (lf 2072701) (lf 127553751547984) (lf 2072701) (lf 2072701))) (node (node (lf 47830836371475) (lf 15033172035) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115288703145) (lf 8855301932278463594524) (lf 106115288703145) (lf 106115288703145)) (node (lf 1585320401457348696) (lf 698136016694919176) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3359007) (lf 1153051256106614792) (lf 3359007) (lf 3359007))) (node (node (lf 10551960982613777399822) (lf 900806796556959774) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 963857187447865374) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577781927) (lf 137998239399950) (lf 16577781927) (lf 16577781927)) (node (lf 3375457) (lf 8781388851895389683734) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 118758396592166) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 1008900884195442732) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15369576645) (lf 7084333443002902364200) (lf 15369576645) (lf 15369576645)) (node (lf 7449976939) (lf 85222083919892) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325701) (lf 963853888912908312) (lf 1153049058962374692) (lf 92919001325701)) (node (lf 3154485291) (lf 7084306412609045069848) (lf 3154485291) (lf 3154485291)) (node (lf 12470512451469747699730) (lf 1008900880974053420) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896979) (lf 91269867634726) (lf 7986896979) (lf 7986896979))) (node (node (lf 6420178585566483398790) (lf 1080958479508570156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308920467) (lf 92369446043676) (lf 16308920467) (lf 16308920467)) (node (lf 12765570287955020955674) (lf 138551351017536) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304157569216) (lf 1071984265065775208) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 48929945346057) (lf 963880277192015939) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 8264898036627138740254) (lf 1564851) (lf 1564851)) (node (lf 1876131) (lf 1130534357481406472) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 1153056753933271052) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 118760409858116) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1135006071808557108) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933166948361) (lf 8265006128515753967656) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873069) (lf 11007123492) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11476770955) (lf 864780749122306076) (lf 882806687403638840) (lf 11476770955)) (node (lf 130303739125925) (lf 7379481339386699038744) (lf 130303739125925) (lf 130303739125925)) (node (lf 16443449493) (lf 11677564974) (lf 16443449493) (lf 16443449493)) (node (lf 16980549813) (lf 882806692436803640) (lf 16980549813) (lf 16980549813))) (node (node (lf 1220629) (lf 1080959579020197934) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 9297933718055750565916) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 900825483691229248) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 107761266884616) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007049) (lf 711652313672171544) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094074925) (lf 783713201681711134) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 828747552983023628) (lf 7852564517) (lf 7852564517)) (node (lf 3522881) (lf 1071934784022380558) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 94568939913260) (lf 134154915053656) (lf 1543577607)) (node (lf 3825541159) (lf 1135017066924834888) (lf 3825541159) (lf 3825541159)) (node (lf 128107668906121) (lf 7379481350381815316524) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960495) (lf 16846258284) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 10940039198) (lf 1098986069003206724) (lf 86321394720901)) (node (lf 7449468967) (lf 138548666662936) (lf 7449468967) (lf 7449468967)) (node (lf 14967054551) (lf 1135002771931103278) (lf 14967054551) (lf 14967054551)) (node (lf 7986815033) (lf 1130531062973005892) (lf 7986815033) (lf 7986815033))) (node (node (lf 10268876933) (lf 12886237248) (lf 10268876933) (lf 10268876933)) (node (lf 9002857885867424645268) (lf 9297969746852769595420) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778327) (lf 9298122893429356281928) (lf 778327) (lf 778327)) (node (lf 3162391) (lf 9076680864566774104072) (lf 3162391) (lf 3162391))) (node (node (lf 10478164998020038606868) (lf 810733704497758236) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564735) (lf 131951999451166) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 1130538755796418572) (lf 7047274535) (lf 7047274535)) (node (lf 3293523) (lf 140747421122580) (lf 3293523) (lf 3293523)))) (node (node (node (lf 40133852209157) (lf 734172511369134104) (lf 7969741127546529169444) (lf 40133852209157)) (node (lf 101716168335525) (lf 8264843990133075312664) (lf 101716168335525) (lf 101716168335525)) (node (lf 100344827939107644646129676) (lf 11543347244) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211025) (lf 1044925283906158628) (lf 7584211025) (lf 7584211025))) (node (node (lf 87420906365067) (lf 92369916100648) (lf 1099008059235991632) (lf 87420906365067)) (node (lf 7583686697) (lf 8855446045267516456984) (lf 7583686697) (lf 7583686697)) (node (lf 6510288921) (lf 900818886621462580) (lf 6510288921) (lf 6510288921)) (node (lf 1711436585126035516) (lf 130852286480464) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 87421443301511) (lf 900825483422728227) (lf 87421443301511) (lf 87421443301511)) (node (lf 105565532881064) (lf 9298059818845317169180) (lf 105565532881064) (lf 105565532881064)) (node (lf 141302345490649) (lf 738675560167014408) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522847) (lf 101164465455116) (lf 3522847) (lf 3522847))) (node (node (lf 999903581552459926) (lf 774711504548495400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1153027620231151800) (lf 8265105202209998159902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161865) (lf 1130531059349127182) (lf 7584161865) (lf 7584161865)) (node (lf 3490145) (lf 140747555340310) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3285391) (lf 134151559610406) (lf 1204363)) (node (lf 125905692598437) (lf 11678122030) (lf 125905692598437) (lf 125905692598437)) (node (lf 1892553) (lf 8855220874082240544808) (lf 1892553) (lf 1892553)) (node (lf 9224444023324234301610) (lf 1130537656821645332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 110511187435657) (lf 1134990677303123992) (lf 7969822193439333613606) (lf 110511187435657)) (node (lf 15772000427) (lf 8855193843688383250456) (lf 15772000427) (lf 15772000427)) (node (lf 16309215443) (lf 9298122878036193493036) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 1044926383417786406) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731948684) (lf 810743601377476654) (lf 9731948684) (lf 9731948684)) (node (lf 64325255864371) (lf 7895963154052764991516) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056413) (lf 131954818023496) (lf 2056413) (lf 2056413)) (node (lf 1157563658807279808) (lf 1130537662727225452) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 48932092846101) (lf 123156241842252) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466539) (lf 94568603549726) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1130538755527983112) (lf 1990891) (lf 1990891)) (node (lf 3195187) (lf 118756785979406) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10000343173) (lf 3539325) (lf 135253084520516) (lf 10000343173)) (node (lf 127005338443943) (lf 14362476630) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729796874249) (lf 9298059825442386935848) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104396091565) (lf 12349300792) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7453250302387237781643) (lf 85767007789084) (lf 1153029269094957112) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 9297942723055982067736) (lf 130303739076749) (lf 130303739076749)) (node (lf 990910679371776148) (lf 138550143057966) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 974963) (lf 1130522266074546232) (lf 974963) (lf 974963))) (node (node (lf 29139004465157) (lf 12080930868) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916265447589) (lf 7379481341585722294300) (lf 103916265447589) (lf 103916265447589)) (node (lf 8389369933) (lf 963875879145537600) (lf 8389369933) (lf 8389369933)) (node (lf 3227913) (lf 129751499767816) (lf 3227913) (lf 3227913))) (node (node (lf 7969822186296669536392) (lf 810731505474502680) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8389107757) (lf 98966650126366) (lf 8389107757) (lf 8389107757)) (node (lf 15638241477) (lf 137998105182220) (lf 15638241477) (lf 15638241477)) (node (lf 3227973) (lf 90169885884436) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617434119) (lf 1179683) (lf 130857453863016) (lf 2617434119)) (node (lf 57728185999399) (lf 1080987065535823968) (lf 57728185999399) (lf 57728185999399)) (node (lf 1925323) (lf 8855220876281263800364) (lf 1925323) (lf 1925323)) (node (lf 16175194343) (lf 16510050422) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 900806791725080606) (lf 1153040265016705092) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 8265006119719660945432) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577650899) (lf 105565196386356) (lf 16577650899) (lf 16577650899)) (node (lf 7852466233) (lf 1130534361507938372) (lf 7852466233) (lf 7852466233))) (node (node (lf 12147990677) (lf 622627) (lf 12147990677) (lf 12147990677)) (node (lf 4362543157) (lf 117658213859356) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 1135024762163740748) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 1107960283043332104) (lf 3424537) (lf 3424537))) (node (node (lf 846763051944411276) (lf 85771571265564) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228243487) (lf 7896071241543333707806) (lf 4228243487) (lf 4228243487)) (node (lf 16040927463) (lf 738675560569667598) (lf 16040927463) (lf 16040927463)) (node (lf 3490135) (lf 101165136543766) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205152082650513412) (lf 774702703288090648) (lf 1153012775078117412) (lf 9740205152082650513412)) (node (lf 128105521160359) (lf 6346391613663047041048) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040681615) (lf 138550008840236) (lf 16040681615) (lf 16040681615)) (node (lf 7584161873) (lf 1071946881670430756) (lf 7584161873) (lf 7584161873))) (node (node (lf 96216999387271) (lf 810742494416699427) (lf 140753863868496) (lf 96216999387271)) (node (lf 7583834157) (lf 6346391615862070296604) (lf 7583834157) (lf 7583834157)) (node (lf 14564384921) (lf 1080962874132234292) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131196) (lf 135250333057104) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171532423) (lf 105558217089088) (lf 118208171532423) (lf 118208171532423)) (node (lf 864792845361676440) (lf 1134992876326453276) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1153045214564942040) (lf 828747552714588168) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3260709) (lf 129751768203276) (lf 3260709) (lf 3260709))) (node (node (lf 319523) (lf 900812294115098664) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 9298167906335885885470) (lf 140750441906360) (lf 140750441906360)) (node (lf 132506789404873) (lf 1098963530759962638) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195235) (lf 107763145932836) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 130852890460196) (lf 90117)) (node (lf 1400995) (lf 783720902826508332) (lf 1400995) (lf 1400995)) (node (lf 42336097181701) (lf 7084324435803647606824) (lf 42336097181701) (lf 42336097181701)) (node (lf 132506789159081) (lf 9932333076) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 92918464454791) (lf 10939990040) (lf 9076626836764408348708) (lf 92918464454791)) (node (lf 128105521160329) (lf 7379409281792660979736) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750395977) (lf 8855301941074556616748) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347177) (lf 1130538757407031332) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 96217938911371) (lf 900814488306286627) (lf 96217938911371) (lf 96217938911371)) (node (lf 1369155863667114024) (lf 7379409283991684235292) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14564270233) (lf 9298167918430513791028) (lf 14564270233) (lf 14564270233)) (node (lf 210014640521278) (lf 1130533263338471512) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 963857191877664902) (lf 1080969471201902627) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 417835) (lf 9298167905236374257692) (lf 417835) (lf 417835)) (node (lf 876645) (lf 137997836746760) (lf 876645) (lf 876645)) (node (lf 3227943) (lf 9002749775282748817420) (lf 3227943) (lf 3227943)))) (node (node (node (lf 872488965) (lf 3375481) (lf 118759604551736) (lf 872488965)) (node (lf 6641602578041397330052) (lf 1080959577745129518) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1892487) (lf 109962437656616) (lf 1892487) (lf 1892487)) (node (lf 62129722466349) (lf 1130493676490096662) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7379454313395251101828) (lf 783712100156727324) (lf 1071947978161913894) (lf 7379454313395251101828)) (node (lf 3020251149) (lf 774702703892070424) (lf 3020251149) (lf 3020251149)) (node (lf 14564352149) (lf 7084360467899201519662) (lf 14564352149) (lf 14564352149)) (node (lf 8389566565) (lf 1130534359494672422) (lf 8389566565) (lf 8389566565))) (node (node (lf 5570224147) (lf 864786796906020910) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864341) (lf 6641602571436743295004) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 16912449612) (lf 1826971) (lf 1826971)) (node (lf 3227907) (lf 1130538762775740532) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 138546787221571) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056347) (lf 8264916051025648255006) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 698140415009931276) (lf 7315726437) (lf 7315726437)) (node (lf 3391803) (lf 747675608838094862) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 15972810832) (lf 13221601413)) (node (lf 1035920284480454790) (lf 105562780565568) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13490495625) (lf 9298122875837170237480) (lf 13490495625) (lf 13490495625)) (node (lf 1135039063399415980) (lf 1269840) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 42333143932933) (lf 1134996726765027356) (lf 9003074058645175894072) (lf 42333143932933)) (node (lf 1062952877763674252) (lf 8264952076524132401176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 8855301942174068244526) (lf 1761367) (lf 1761367)) (node (lf 16577872086) (lf 1130538758749208632) (lf 16577872086) (lf 16577872086))) (node (node (lf 99516339626131) (lf 963869282075697204) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702859460773) (lf 9297942725255005323292) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101304989) (lf 8855401031261475225664) (lf 15101304989) (lf 15101304989)) (node (lf 3162383) (lf 7969732104954111623176) (lf 3162383) (lf 3162383))) (node (node (lf 1286299) (lf 963853892805378072) (lf 1286299) (lf 1286299)) (node (lf 16980123837) (lf 8855247890182446678046) (lf 16980123837) (lf 16980123837)) (node (lf 16443547845) (lf 1062934733606715404) (lf 16443547845) (lf 16443547845)) (node (lf 3391821) (lf 129752305074196) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134610055) (lf 9664299043) (lf 17181802604) (lf 10134610055)) (node (lf 31338833158153) (lf 6420169582758764707864) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928820162629) (lf 810742496027377708) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796782) (lf 1130494776941264932) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 774704907479523460) (lf 1134996726899245086) (lf 1071975465952673872) (lf 774704907479523460)) (node (lf 1071952929991475342) (lf 9298059816646293913624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53332287348809) (lf 138550545711156) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 140750642962500) (lf 2072827) (lf 2072827))) (node (node (lf 47830433718291) (lf 14362001475) (lf 47830433718291) (lf 47830433718291)) (node (lf 4362543145) (lf 864776895462899740) (lf 4362543145) (lf 4362543145)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 3473693) (lf 9076842994153359736840) (lf 3473693) (lf 3473693))) (node (node (lf 1302559) (lf 810734804009386014) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 7896107270340352737310) (lf 12819226783) (lf 12819226783)) (node (lf 1958119) (lf 882790748645785614) (lf 1958119) (lf 1958119)) (node (lf 3490139) (lf 135249997512726) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 101166210285606) (lf 1106053)) (node (lf 88253503491431971867082756) (lf 900814493138354220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 8855211866882985787432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1049465172316979368) (lf 747682760227078164) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 84122371432581) (lf 83567984271384) (lf 8781695104366632828964) (lf 84122371432581)) (node (lf 1044936279962468488) (lf 8855148807692109463576) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1513271052884082760) (lf 8855337969871575646252) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 140753663541480) (lf 1130504672680280102) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10671480967) (lf 963864884029186092) (lf 10671480967) (lf 10671480967)) (node (lf 11289920812058490978322) (lf 8855148809891132719132) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 761939) (lf 117660629778496) (lf 761939) (lf 761939)) (node (lf 141304224555201) (lf 1130538760896692312) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 31337759301653) (lf 1135012667535679552) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548459) (lf 92369580261406) (lf 1548459) (lf 1548459)) (node (lf 1892581) (lf 1130531058946473992) (lf 1892581) (lf 1892581)) (node (lf 3195179) (lf 1062926485121794060) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 135252279214136) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 900818891184865332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 131952670539816) (lf 57729796874309) (lf 57729796874309)) (node (lf 110016824881924623630630956) (lf 1044920335768289302) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1138699) (lf 10940022812) (lf 1153049059096592422) (lf 1138699)) (node (lf 59926403915789) (lf 6641611576436974796824) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832836757) (lf 9297969756748374245422) (lf 14832836757) (lf 14832836757)) (node (lf 16443662517) (lf 1130538757541249062) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013723795) (lf 1008901980485435427) (lf 12013723795) (lf 12013723795)) (node (lf 93091568025198314593337364) (lf 774704902915325980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2056395) (lf 131956428636256) (lf 2056395) (lf 2056395)) (node (lf 3416479) (lf 90169080578056) (lf 3416479) (lf 3416479))) (node (node (lf 101715094446217) (lf 1135030259721961539) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 95668115193886) (lf 4362575917) (lf 4362575917)) (node (lf 7315693637) (lf 1130493675819008012) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 1153022669206519822) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 83572547936280) (lf 127557845188696) (lf 7231862348606289805445)) (node (lf 31338833174565) (lf 109960827076680) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906181) (lf 6641611587432091074604) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211051) (lf 15570526312) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720907) (lf 783715955963707422) (lf 972885277557784644) (lf 86321394720907)) (node (lf 3154468903) (lf 117657945423896) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 963865983540887598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 972885282054144068) (lf 7986913369) (lf 7986913369))) (node (node (lf 99516339658901) (lf 1135006073083625524) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 7896017197248293535772) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510338135) (lf 9298239982621621616704) (lf 6510338135) (lf 6510338135)) (node (lf 3178773) (lf 9002758780282980319240) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 756690508969213980) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 10603823134) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1098963530625744908) (lf 1892455) (lf 1892455)) (node (lf 3211601) (lf 17181081620) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1237127) (lf 131952335257712) (lf 17181868148) (lf 1237127)) (node (lf 7046897705) (lf 7379400274593406222360) (lf 7046897705) (lf 7046897705)) (node (lf 100344827939109294114947140) (lf 9297969755648862617644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211053) (lf 1130511269615927332) (lf 7584211053) (lf 7584211053))) (node (node (lf 9961448981879698046982) (lf 810740302842593320) (lf 1071984262045827152) (lf 9961448981879698046982)) (node (lf 4362461229) (lf 1134990677303197720) (lf 4362461229) (lf 4362461229)) (node (lf 5973401625) (lf 8265006135112823734324) (lf 5973401625) (lf 5973401625)) (node (lf 1711436585663037532) (lf 138004279394384) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10256777027746147745798) (lf 16107462768) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 106115288703129) (lf 9298023790048298139676) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585320401457348688) (lf 698139315229851656) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408159) (lf 1153056753664835592) (lf 3408159) (lf 3408159))) (node (node (lf 105014031999119) (lf 86871082893342) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744825) (lf 1008893184392658974) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892519) (lf 972862741193359374) (lf 1892519) (lf 1892519)) (node (lf 3408225) (lf 7231952421693516349462) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 127554489745446) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 1080958478233501740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490495621) (lf 7379481348182792060968) (lf 13490495621) (lf 13490495621)) (node (lf 16040960235) (lf 1044920335634071572) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187370117) (lf 1008889885857701912) (lf 1153055656032239652) (lf 110511187370117)) (node (lf 90068884478223274941366282) (lf 7379454317788934766616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761491) (lf 1080958476085723180) (lf 1761491) (lf 1761491)) (node (lf 16577896691) (lf 137999850012710) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 1135001672419213347) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089970077883973778) (lf 7084306414808068325404) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1827037) (lf 13422395464) (lf 1827037) (lf 1827037)) (node (lf 141304157438144) (lf 1130534363923857512) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 48932092846103) (lf 1080973872671359048) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564843) (lf 8855193846986918133790) (lf 1564843) (lf 1564843)) (node (lf 1925351) (lf 1098963530357309448) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 90169483231246) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 127556503011396) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 12886081600) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 900812289551695912) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 16845668388) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624254603) (lf 900809546141335580) (lf 8560172056890246201400) (lf 13624254603)) (node (lf 130303739125901) (lf 783709903146827800) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443482309) (lf 117659421818926) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 1130511270958104632) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944596496403) (lf 1080959575597277230) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025331) (lf 6641611578635998052380) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321741) (lf 7896107289032050409536) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 9127460872) (lf 3547567) (lf 3547567))) (node (node (lf 828746454143238280) (lf 756688309945958424) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 7895990176750040891422) (lf 4094074909) (lf 4094074909)) (node (lf 6778560549) (lf 882790748511567884) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 140747018469390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 94567664214060) (lf 135254426697816) (lf 2617319431)) (node (lf 2751782921) (lf 123154966773836) (lf 2751782921) (lf 2751782921)) (node (lf 1044953874296242312) (lf 783720898263105580) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13503521126143666995246) (lf 15973179502) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 95117487743109) (lf 10603749406) (lf 1107993268392165444) (lf 95117487743109)) (node (lf 4228243471) (lf 7379562404179991855128) (lf 4228243471) (lf 4228243471)) (node (lf 16577667287) (lf 8855401021365870575662) (lf 16577667287) (lf 16577667287)) (node (lf 7986683961) (lf 1062957274601717828) (lf 7986683961) (lf 7986683961))) (node (node (lf 12147957909) (lf 12885450816) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 105563585773596) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 8855446071655795523656) (lf 6376054815) (lf 6376054815)) (node (lf 3211543) (lf 1153029265873731592) (lf 3211543) (lf 3211543))) (node (node (lf 10478164998020038606860) (lf 10470162460) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362592303) (lf 138549069316126) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 140747891376140) (lf 7986864231) (lf 7986864231)) (node (lf 3342675) (lf 1153055654958497812) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926082057) (lf 711652308504789016) (lf 8560036937906308562980) (lf 40134926082057)) (node (lf 92919941079177) (lf 8855139800492854706200) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 117659287601196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 1130531060825522212) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96216999387275) (lf 1080956280485314600) (lf 140753326932048) (lf 96216999387275)) (node (lf 7583834159) (lf 9298167903037351002136) (lf 7583834159) (lf 7583834159)) (node (lf 5973286937) (lf 8855337974269622157364) (lf 5973286937) (lf 5973286937)) (node (lf 14020088509751603462204) (lf 138004682096720) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 118208171548823) (lf 900825489529700416) (lf 118208171548823) (lf 118208171548823)) (node (lf 105565532881048) (lf 963856087936237596) (lf 105565532881048) (lf 105565532881048)) (node (lf 141302345474265) (lf 1130493675550572552) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178789) (lf 107761535320076) (lf 3178789) (lf 3178789))) (node (node (lf 999903581552459918) (lf 783718703803252776) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1153027620231151800) (lf 8855401012569777553438) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161833) (lf 1130533258372415502) (lf 7584161833) (lf 7584161833)) (node (lf 3514795) (lf 8707836062781040951318) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3342703) (lf 135251071254566) (lf 1335435)) (node (lf 99517145063557) (lf 864786795630952494) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646727) (lf 7084360464600666636328) (lf 1646727) (lf 1646727)) (node (lf 1941613) (lf 140747891441684) (lf 1941613) (lf 1941613))) (node (node (lf 110512261177481) (lf 734173611149213724) (lf 8560118003799113007142) (lf 110512261177481)) (node (lf 11745452171) (lf 9297915701458217795608) (lf 11745452171) (lf 11745452171)) (node (lf 14430134419) (lf 8855446056262632734764) (lf 14430134419) (lf 14430134419)) (node (lf 16309182643) (lf 1130531060959739942) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731948680) (lf 11677319203) (lf 9731948680) (lf 9731948680)) (node (lf 64324987412517) (lf 8264898035527627112476) (lf 64324987412517) (lf 64324987412517)) (node (lf 1810587) (lf 138551887888456) (lf 1810587) (lf 1810587)) (node (lf 3162371) (lf 1099009161364930670) (lf 3162371) (lf 3162371))) (node (node (lf 48932092846089) (lf 123151745384515) (lf 48932092846089) (lf 48932092846089)) (node (lf 1466523) (lf 7084324430306089467934) (lf 1466523) (lf 1466523)) (node (lf 1925283) (lf 140747891343368) (lf 1925283) (lf 1925283)) (node (lf 3277107) (lf 129751902421006) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 17181474884) (lf 11074084997)) (node (lf 127004935774343) (lf 15033565280) (lf 127004935774343) (lf 127004935774343)) (node (lf 57730333745161) (lf 1008898681950797864) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127590573) (lf 16845832248) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 963856087935901724) (lf 1062950674377605176) (lf 1155085)) (node (lf 130304812884109) (lf 98966247473176) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098999269854691476) (lf 7379562416274619760686) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 974951) (lf 1130531062167699512) (lf 974951) (lf 974951))) (node (node (lf 10182836929063844724740) (lf 864790095440904244) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447573) (lf 783712102170083356) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241755165) (lf 1008911876090331200) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 130851011411976) (lf 3293449) (lf 3293449))) (node (node (lf 972878684850667656) (lf 10201727000) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107741) (lf 7084360459103108497438) (lf 8389107741) (lf 8389107741)) (node (lf 15638241445) (lf 972862741059141644) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 91269397528596) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597689991) (lf 1335440) (lf 135255500439656) (lf 9597689991)) (node (lf 57727112241161) (lf 1135039057157390448) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663115) (lf 9297942734051098345516) (lf 1663115) (lf 1663115)) (node (lf 132507192058031) (lf 16846340214) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 702640716170477700) (lf 89620801486878) (lf 9076843027138708570180) (lf 702640716170477700)) (node (lf 105015105872015) (lf 9298023787849274884120) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134423) (lf 109963242962996) (lf 14430134423) (lf 14430134423)) (node (lf 7047159865) (lf 1098986071620747332) (lf 7047159865) (lf 7047159865))) (node (node (lf 12147925125) (lf 1335372) (lf 12147925125) (lf 12147925125)) (node (lf 31339638497305) (lf 123155772080156) (lf 31339638497305) (lf 31339638497305)) (node (lf 15101321375) (lf 1080987063388209228) (lf 15101321375) (lf 15101321375)) (node (lf 3490073) (lf 140746615816200) (lf 3490073) (lf 3490073))) (node (node (lf 990878240020267148) (lf 1080949682140479516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516143) (lf 8265006123018195828766) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 1130493675953225742) (lf 16577798375) (lf 16577798375)) (node (lf 3539287) (lf 10066984982) (lf 3539287) (lf 3539287)))) (node (node (node (lf 79791760605869319544422404) (lf 783709901133471768) (lf 7231952429390097743908) (lf 79791760605869319544422404)) (node (lf 128104447402121) (lf 6420178589958019465240) (lf 128104447402121) (lf 128104447402121)) (node (lf 1826959) (lf 7379562415175108132908) (lf 1826959) (lf 1826959)) (node (lf 13577312605488510992464) (lf 1130534359360454692) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956871) (lf 810742501865848876) (lf 140753998102608) (lf 9731956871)) (node (lf 7583834153) (lf 6420178592157042720796) (lf 7583834153) (lf 7583834153)) (node (lf 123709622509721) (lf 1135006070465986612) (lf 123709622509721) (lf 123709622509721)) (node (lf 9445872513900345000124) (lf 138005219033168) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 711652314142883974) (lf 963875879145439267) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 516157) (lf 8265105201110486532124) (lf 516157) (lf 516157)) (node (lf 140752589668572) (lf 1130504670667014152) (lf 140752589668572) (lf 140752589668572)) (node (lf 3309861) (lf 134149814779916) (lf 3309861) (lf 3309861))) (node (node (lf 352291) (lf 92368641032232) (lf 352291) (lf 352291)) (node (lf 565315) (lf 9298239963929923944478) (lf 565315) (lf 565315)) (node (lf 132506789404841) (lf 1130537656418992142) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260771) (lf 11006509092) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 134151425392676) (lf 90119)) (node (lf 1466531) (lf 810742500590780460) (lf 1466531) (lf 1466531)) (node (lf 55530505150469) (lf 7379472340983537303592) (lf 55530505150469) (lf 55530505150469)) (node (lf 1080992019110461640) (lf 10403086356) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110510650499207) (lf 10201096216) (lf 9002893903664964468772) (lf 110510650499207)) (node (lf 828755251310133384) (lf 711652309108768792) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62127843418185) (lf 9298023798844391161900) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011731837160) (lf 140748495478820) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671480971) (lf 900814494413422636) (lf 10671480971) (lf 10671480971)) (node (lf 1466419) (lf 711654508132024348) (lf 1466419) (lf 1466419)) (node (lf 123709622395033) (lf 9298239976024551850036) (lf 123709622395033) (lf 123709622395033)) (node (lf 210014103650366) (lf 1071975468972752984) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 963857191810515078) (lf 1080969474624847936) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11584834534455200006170) (lf 9298239962830412316700) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 827459) (lf 972862740790706184) (lf 827459) (lf 827459)) (node (lf 3260711) (lf 828739302619283468) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 127555697705016) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 1135002773273673774) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 126458200129670) (lf 11274911784) (lf 126458200129670) (lf 126458200129670)) (node (lf 68726792429645) (lf 747682760361295894) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 7379454317793297612932) (lf 783715955829489692) (lf 140748629082150) (lf 7379454317793297612932)) (node (lf 3020201997) (lf 7895981166252251250712) (lf 3020201997) (lf 3020201997)) (node (lf 16443400389) (lf 810743595539005486) (lf 16443400389) (lf 16443400389)) (node (lf 8389566517) (lf 1098969578946330662) (lf 8389566517) (lf 8389566517))) (node (node (lf 10134659219) (lf 900815593925050414) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299813) (lf 94568469331996) (lf 64325524299813) (lf 64325524299813)) (node (lf 1728715) (lf 123159664394326) (lf 1728715) (lf 1728715)) (node (lf 3260675) (lf 140753998405750) (lf 3260675) (lf 3260675))) (node (node (lf 101715094462601) (lf 1135024764781297750) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 8855211861385427648542) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 10403020812) (lf 7852597349) (lf 7852597349)) (node (lf 3506491) (lf 7969741115451901263886) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 16375513168) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1008911879311720512) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 8855446054063609479208) (lf 15638143177) (lf 15638143177)) (node (lf 1135037413930598572) (lf 14496235547) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 42334217805837) (lf 756694358199435294) (lf 1153051259327840312) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 105563317338136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 65426915254295) (lf 9298023799943902789678) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928259798) (lf 140749837656120) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 10537312403) (lf 1008905279020367907) (lf 10537312403) (lf 10537312403)) (node (lf 134702322458773) (lf 98966515908636) (lf 134702322458773) (lf 134702322458773)) (node (lf 2072797) (lf 9298122889031309770816) (lf 2072797) (lf 2072797)) (node (lf 3211535) (lf 9002749773083725561864) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 1080947483117223960) (lf 1302683) (lf 1302683)) (node (lf 12685058221) (lf 9297969747952281223198) (lf 12685058221) (lf 12685058221)) (node (lf 16443547813) (lf 1130533258238197772) (lf 16443547813) (lf 16443547813)) (node (lf 3457357) (lf 130851816718356) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208351879) (lf 10939924556) (lf 135255903092846) (lf 11208351879)) (node (lf 57728185999397) (lf 6641530511643681980440) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388872717) (lf 7896017206044386557996) (lf 44535388872717) (lf 44535388872717)) (node (lf 1974385) (lf 828752501791981604) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 1134993975838007326) (lf 1108004263508508752) (lf 1171471)) (node (lf 1071961176664260750) (lf 963853888912982040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510288983) (lf 7379562419573154644020) (lf 6510288983) (lf 6510288983)) (node (lf 2056435) (lf 118757658394704) (lf 2056435) (lf 2056435))) (node (node (lf 17044108140551) (lf 15033172003) (lf 17044108140551) (lf 17044108140551)) (node (lf 4362543129) (lf 7896071240443822080028) (lf 4362543129) (lf 4362543129)) (node (lf 53332555800657) (lf 698134917183275016) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490077) (lf 1153049057083326472) (lf 3490077) (lf 3490077))) (node (node (lf 10551960965571011592206) (lf 10604380190) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105565935485086) (lf 8855337962174994251806) (lf 105565935485086) (lf 105565935485086)) (node (lf 16040911015) (lf 1130511268139532302) (lf 16040911015) (lf 16040911015)) (node (lf 3539291) (lf 6125057705276382412822) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 107763280150566) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 94567664287788) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11953940559313576148996) (lf 9297933724652820332584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110232232) (lf 1130504671472320532) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 92918464454789) (lf 89620398833688) (lf 9003056033251550101540) (lf 92918464454789)) (node (lf 1044936279962452104) (lf 6641584554839210524696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1513271053890756680) (lf 9298059827641410191404) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 140753663525096) (lf 882796796832153638) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11745222791) (lf 1008900885470511148) (lf 11745222791) (lf 11745222791)) (node (lf 12148170899) (lf 9297870667660967264284) (lf 12148170899) (lf 12148170899)) (node (lf 761931) (lf 123158187999296) (lf 761931) (lf 761931)) (node (lf 141303419248833) (lf 140751985139800) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 48929945346069) (lf 109962102145096) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548443) (lf 7084306415907579953182) (lf 1548443) (lf 1548443)) (node (lf 1925349) (lf 1130533257969762312) (lf 1925349) (lf 1925349)) (node (lf 3244331) (lf 1098955282677628940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 17181376568) (lf 2483134469)) (node (lf 1368103) (lf 98965710798900) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 138549740404776) (lf 44535120437257) (lf 44535120437257)) (node (lf 110016382146554406048989228) (lf 1071941933532561430) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1006739467) (lf 10469531676) (lf 1153055656166457382) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 95667712540696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16443449541) (lf 105564793733166) (lf 16443449541) (lf 16443449541)) (node (lf 16980549861) (lf 140748629696550) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161207443) (lf 1008901984982138926) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593222676) (lf 7895981168451274506268) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1663131) (lf 138553498501216) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 91268592222216) (lf 3449251) (lf 3449251))) (node (node (lf 119307280490633) (lf 1135039058432458864) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575901) (lf 7084333437505344225310) (lf 4362575901) (lf 4362575901)) (node (lf 7315693605) (lf 747682759690207244) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 882783597659455502) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 89620802043934) (lf 129756868477016) (lf 1105927)) (node (lf 22542605918217) (lf 1008916277358231624) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 95669054717996) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211047) (lf 16846225512) (lf 7584211047) (lf 7584211047))) (node (node (lf 95117487743115) (lf 810737553727979550) (lf 1062957271447371844) (lf 95117487743115)) (node (lf 7449468971) (lf 123155503644696) (lf 7449468971) (lf 7449468971)) (node (lf 12618104422856248672278) (lf 1008901980485681198) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913337) (lf 1130522266879852612) (lf 7986913337) (lf 7986913337))) (node (node (lf 10537345173) (lf 1135006070465912884) (lf 10537345173) (lf 10537345173)) (node (lf 9002839869819446395028) (lf 8264952078723155656732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 794719) (lf 1080973869248512072) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 1153012773199069192) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 774704907478728732) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 16980091053) (lf 117658348077086) (lf 16980091053) (lf 16980091053)) (node (lf 7449944167) (lf 1130537656284774412) (lf 7449944167) (lf 7449944167)) (node (lf 3244369) (lf 882786896194338836) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1368199) (lf 138549405024380) (lf 17181884534) (lf 1368199)) (node (lf 7046766601) (lf 702645109854011416) (lf 7046766601) (lf 7046766601)) (node (lf 100344827885064449117683724) (lf 105564659515436) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129856913489) (lf 972867689868099620) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1215988393071165446) (lf 11275624488) (lf 1108013059601662032) (lf 1215988393071165446)) (node (lf 7583686701) (lf 8855401009271242670104) (lf 7583686701) (lf 7583686701)) (node (lf 6510288969) (lf 8855301945472603127860) (lf 6510288969) (lf 6510288969)) (node (lf 1711436585663037500) (lf 129752774836304) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 87421443301523) (lf 16912449571) (lf 87421443301523) (lf 87421443301523)) (node (lf 101716973658265) (lf 900805692481929244) (lf 101716973658265) (lf 101716973658265)) (node (lf 1585320401457315920) (lf 10402988040) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440927) (lf 90169349013516) (lf 3440927) (lf 3440927))) (node (node (lf 855771350710796430) (lf 1080950781652107294) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 141300197728441) (lf 1080950779504328734) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 1130522263255973902) (lf 1908841) (lf 1908841)) (node (lf 3440993) (lf 882787995705966614) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 129753513033766) (lf 1204359)) (node (lf 99517413531813) (lf 1135001673762045996) (lf 99517413531813) (lf 99517413531813)) (node (lf 125357748953220) (lf 783718699239850024) (lf 125357748953220) (lf 125357748953220)) (node (lf 15906726059) (lf 1130533258775068692) (lf 15906726059) (lf 15906726059))) (node (node (lf 110512261111941) (lf 1080953530968047640) (lf 1153056755543883812) (lf 110512261111941)) (node (lf 11745468587) (lf 756688305382555672) (lf 11745468587) (lf 11745468587)) (node (lf 1990867) (lf 1135001672419475500) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 972868789379727398) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724123619464) (lf 1135001675037114412) (lf 79724123619464) (lf 79724123619464)) (node (lf 1482805) (lf 7379454319987958022172) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 117661166649416) (lf 1810643) (lf 1810643)) (node (lf 1157563658807279808) (lf 1071986464089030764) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 31337759285257) (lf 1135017065582231619) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 6420241643651337650206) (lf 1564827) (lf 1564827)) (node (lf 1990887) (lf 1130537656016338952) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 91268994875406) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 129755526299716) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 13422952520) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333810761) (lf 8265042157312772997160) (lf 57730333810761) (lf 57730333810761)) (node (lf 139104396091621) (lf 11141341222) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 900805692213452828) (lf 8707746009480191049784) (lf 11476787339)) (node (lf 103915460010125) (lf 7895990173451506008088) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443285653) (lf 123156980039726) (lf 16443285653) (lf 16443285653)) (node (lf 1135041812513980596) (lf 101165472284728) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 29139004465171) (lf 1135002774548742190) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322573477) (lf 95667980976156) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 8855337980866691924032) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 118756383326216) (lf 3178761) (lf 3178761))) (node (node (lf 972861642219094152) (lf 774702708455473176) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389107765) (lf 8264925058224903012382) (lf 8389107765) (lf 8389107765)) (node (lf 15906709733) (lf 1130511268005314572) (lf 15906709733) (lf 15906709733)) (node (lf 3178821) (lf 8781623034677966864398) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1543626759) (lf 95668451541038) (lf 17181638744) (lf 1543626759)) (node (lf 7046766631) (lf 131951059927116) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 7895990184446622285868) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 16846274670) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293082253) (lf 864780749256523806) (lf 140750642348100) (lf 95118293082253)) (node (lf 7449468943) (lf 864774696439644184) (lf 7449468943) (lf 7449468943)) (node (lf 14564384919) (lf 8855446057362144362542) (lf 14564384919) (lf 14564384919)) (node (lf 7852597337) (lf 1130533261996294212) (lf 7852597337) (lf 7852597337))) (node (node (lf 99516339626117) (lf 13422362659) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 109961632350236) (lf 35737953542185) (lf 35737953542185)) (node (lf 778271) (lf 9298239987019668127816) (lf 778271) (lf 778271)) (node (lf 3277079) (lf 1062924286098538504) (lf 3277079) (lf 3277079))) (node (node (lf 85837127663780156267462668) (lf 864776900026302492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 7379562407478526738462) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 698140415144149006) (lf 7449927719) (lf 7449927719)) (node (lf 3359063) (lf 1153056754470141972) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740061028098481635332) (lf 774702701744513048) (lf 8781397866791225835556) (lf 9740061028098481635332)) (node (lf 128104447402149) (lf 9297861658262689251352) (lf 128104447402149) (lf 128104447402149)) (node (lf 1958091) (lf 123156845821996) (lf 1958091) (lf 1958091)) (node (lf 7584194665) (lf 1062939682415673380) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956875) (lf 1134999476013858856) (lf 1099009158747635792) (lf 9731956875)) (node (lf 4362444841) (lf 9298239960631389061144) (lf 4362444841) (lf 4362444841)) (node (lf 15101272279) (lf 9298059832039456702516) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719085) (lf 134150821412944) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118207768879239) (lf 900825483422752832) (lf 118207768879239) (lf 118207768879239)) (node (lf 101716906541208) (lf 1008892084881031196) (lf 101716906541208) (lf 101716906541208)) (node (lf 1153045214564942040) (lf 747682759421771784) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 9395896332) (lf 3195173) (lf 3195173))) (node (node (lf 8191210140077751713934) (lf 11275468840) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140750441922748) (lf 9298122870339612098590) (lf 140750441922748) (lf 140750441922748)) (node (lf 7047028777) (lf 1071941932995690510) (lf 7047028777) (lf 7047028777)) (node (lf 3539297) (lf 91270471270436) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 17181229094) (lf 1335443)) (node (lf 125906229469349) (lf 900815592649981998) (lf 125906229469349) (lf 125906229469349)) (node (lf 14430052487) (lf 7379508369780556333096) (lf 14430052487) (lf 14430052487)) (node (lf 68726792478797) (lf 10403102742) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 110512261243017) (lf 711654507528044572) (lf 882796791798988838) (lf 110512261243017)) (node (lf 15772016811) (lf 94568200896536) (lf 15772016811) (lf 15772016811)) (node (lf 16309182611) (lf 9298167914032467279916) (lf 16309182611) (lf 16309182611)) (node (lf 9224480056519836713138) (lf 1062940781927301158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731932296) (lf 11678277678) (lf 9731932296) (lf 9731932296)) (node (lf 64324987412501) (lf 8855193845887406506012) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827027) (lf 14362001484) (lf 1827027) (lf 1827027)) (node (lf 3187075) (lf 1108016360619688046) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560988180) (lf 131952334995532) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056371) (lf 7379472335485979164702) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 698136016963354636) (lf 1990819) (lf 1990819)) (node (lf 3326259) (lf 130851414065166) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 14496235600) (lf 13221568645)) (node (lf 783718705347707014) (lf 16107307120) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12101532535098593320968) (lf 1080956277062467624) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1135039063399416036) (lf 13153894427) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957888523) (lf 963856087936163868) (lf 1071957873766563896) (lf 24740957888523)) (node (lf 846771849111306380) (lf 7084360455804573614104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098997070428668052) (lf 864786791067549742) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 974935) (lf 1130533261190987832) (lf 974935) (lf 974935))) (node (node (lf 86321931657363) (lf 900818886352863267) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 7895990175650529263644) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369885) (lf 1080969471202000960) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 134149546344456) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850651272) (lf 864774701003046936) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953559221) (lf 810734799445983262) (lf 12953559221) (lf 12953559221)) (node (lf 16443613413) (lf 1130522263121756172) (lf 16443613413) (lf 16443613413)) (node (lf 3342661) (lf 101165002326036) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10134560903) (lf 1179715) (lf 17181769832) (lf 10134560903)) (node (lf 3825541157) (lf 5829873772398985314328) (lf 3825541157) (lf 3825541157)) (node (lf 15772246155) (lf 98967589650476) (lf 15772246155) (lf 15772246155)) (node (lf 16175194287) (lf 2097307) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 86866519416862) (lf 9076870048736472842308) (lf 774698310208405636)) (node (lf 131403384938639) (lf 900803493458673688) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650839) (lf 117659824472116) (lf 16577650839) (lf 16577650839)) (node (lf 1693418338862694456) (lf 1130537660042870852) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 6641530511650192507012) (lf 622659) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639465) (lf 131951865233436) (lf 3825639465) (lf 3825639465)) (node (lf 1827031) (lf 1135030259721961548) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 8560262102494514708488) (lf 3375389) (lf 3375389))) (node (node (lf 990895282651873428) (lf 1134992877669023772) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516127) (lf 8855301933377975222302) (lf 516127) (lf 516127)) (node (lf 1908967) (lf 747682759824424974) (lf 1908967) (lf 1908967)) (node (lf 3359067) (lf 127553416003606) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205152083657170950) (lf 783715955561054232) (lf 7969822192339821985828) (lf 9740205152083657170950)) (node (lf 101716168319113) (lf 6641539518842936737816) (lf 101716168319113) (lf 101716168319113)) (node (lf 1958031) (lf 864785691555921964) (lf 1958031) (lf 1958031)) (node (lf 132507192107241) (lf 1098968479434702884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 96217938927759) (lf 11544059948) (lf 1153056759033544792) (lf 96217938927759)) (node (lf 1369129474180087848) (lf 6641539521041959993372) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 119311441666201) (lf 8265105214304626065460) (lf 119311441666201) (lf 119311441666201)) (node (lf 9445872513899808129212) (lf 17181139024) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 7895918115861830975622) (lf 963875884313002048) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499739) (lf 8855401011470265925660) (lf 499739) (lf 499739)) (node (lf 140752589668568) (lf 882790748243132424) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326245) (lf 135249326424076) (lf 3326245) (lf 3326245))) (node (node (lf 417827) (lf 1008898685172187176) (lf 417827) (lf 417827)) (node (lf 614467) (lf 6420241649148895789096) (lf 614467) (lf 614467)) (node (lf 132506789388489) (lf 1107970730014720014) (lf 132506789388489) (lf 132506789388489)) (node (lf 3309923) (lf 118758262374436) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 548871) (lf 3309929) (lf 135250937036836) (lf 548871)) (node (lf 1351717) (lf 11543904300) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755778) (lf 774711499985092648) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1080992019110461608) (lf 738675560972320788) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 92919001325703) (lf 864780748853870616) (lf 9076680879959936892964) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 7895918115857467949080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62128917192781) (lf 900814488574951468) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 140754334023716) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745222795) (lf 900814488306475052) (lf 11745222795) (lf 11745222795)) (node (lf 3557187603) (lf 7895918118056491204636) (lf 3557187603) (lf 3557187603)) (node (lf 1008925627905540248) (lf 109964048269376) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304224686305) (lf 1130534362850115672) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1253401) (lf 1135012667535654947) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 6346436652957855711262) (lf 1564861) (lf 1564861)) (node (lf 827427) (lf 1130522262853320712) (lf 827427) (lf 827427)) (node (lf 3309863) (lf 7969876222341210996748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 129754720993336) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 12080775220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 117659019165736) (lf 1646665) (lf 1646665)) (node (lf 68726792429613) (lf 882790749182656534) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7379454317793767399558) (lf 783712101566103580) (lf 8560262118987189125158) (lf 7379454317793767399558)) (node (lf 7315234853) (lf 8855211858086892765208) (lf 7315234853) (lf 7315234853)) (node (lf 14832836805) (lf 7896017207143898185774) (lf 14832836805) (lf 14832836805)) (node (lf 16980549875) (lf 1130537658029604902) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013707411) (lf 95668450983982) (lf 12013707411) (lf 12013707411)) (node (lf 64324987297813) (lf 7084324429206577840156) (lf 64324987297813) (lf 64324987297813)) (node (lf 2056403) (lf 131955757547606) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 81372987424776) (lf 3293443) (lf 3293443))) (node (node (lf 119307280507017) (lf 1135024762163740739) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 9297933719155262193694) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 16845471756) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 1153012773601722382) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 16509747280) (lf 13221666949)) (node (lf 1384489) (lf 1080969473349779520) (lf 1384489) (lf 1384489)) (node (lf 14564270217) (lf 9298167911833444024360) (lf 14564270217) (lf 14564270217)) (node (lf 1135039063399366828) (lf 14496784472) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9887652997285959254020) (lf 774708756708950046) (lf 1153052358839484472) (lf 9887652997285959254020)) (node (lf 1062952877763625100) (lf 109961363914776) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856315822162) (lf 900815588086579246) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 16577773782) (lf 107762542051396) (lf 16577773782) (lf 16577773782))) (node (node (lf 12147925139) (lf 1008905283517022260) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 7379508363183486566428) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810589) (lf 8855446067257749012544) (lf 1810589) (lf 1810589)) (node (lf 3244303) (lf 1153011673687425032) (lf 3244303) (lf 3244303))) (node (node (lf 1269907) (lf 1134990678645768216) (lf 1269907) (lf 1269907)) (node (lf 12685058205) (lf 105563719991326) (lf 12685058205) (lf 12685058205)) (node (lf 15369543845) (lf 1071941932861472780) (lf 15369543845) (lf 15369543845)) (node (lf 3490125) (lf 134150351650836) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1171591) (lf 117657408553027) (lf 17181818990) (lf 1171591)) (node (lf 57727112224777) (lf 85772107743256) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162573) (lf 8264952087519248678956) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129856946281) (lf 1130504672546062372) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25840603750411) (lf 774711505823563816) (lf 140751984590928) (lf 25840603750411)) (node (lf 1071961176664227982) (lf 1008889885857775640) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348761) (lf 864790089602433076) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056427) (lf 138003205521488) (lf 2056427) (lf 2056427))) (node (node (lf 47830836387863) (lf 15033720928) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825541145) (lf 8265006121918684200988) (lf 3825541145) (lf 3825541145)) (node (lf 12986944728738600517712) (lf 1130480481410842632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 8781713103371979554824) (lf 3522845) (lf 3522845))) (node (node (lf 10551960982613777399830) (lf 864777999537930270) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 9298059819944828796958) (lf 1581121) (lf 1581121)) (node (lf 2023655) (lf 85221681266702) (lf 2023655) (lf 2023655)) (node (lf 3318163) (lf 8560027923010472411158) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 11140726822) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 963864887921655852) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 95668786282536) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1080992018976014504) (lf 882790749048438804) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110510650499205) (lf 83567984533528) (lf 9076843009546522525732) (lf 110510650499205)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 963864884029259820) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 1130511269750145062) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745353871) (lf 1008900880973979692) (lf 11745353871) (lf 11745353871)) (node (lf 16308936883) (lf 6641584557038233780252) (lf 16308936883) (lf 16308936883)) (node (lf 778315) (lf 131954281152576) (lf 778315) (lf 778315)) (node (lf 141304157569248) (lf 1130533264412213352) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 31337759301641) (lf 109956263641155) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056381) (lf 756691603917439006) (lf 2056381) (lf 2056381)) (node (lf 1990885) (lf 1071941932593037320) (lf 1990885) (lf 1990885)) (node (lf 3457325) (lf 8707836057283482812428) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 13153992772) (lf 4630618117)) (node (lf 10846892702916925472774) (lf 1080962876280012852) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 57730333745221) (lf 7896071247040891846696) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 11006148635) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9597722763) (lf 864776894657355804) (lf 1153056755678101542) (lf 9597722763)) (node (lf 95119232770189) (lf 7084333434206809341976) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564237461) (lf 109962840309806) (lf 14564237461) (lf 14564237461)) (node (lf 139104664461493) (lf 140754334040102) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 7748434236364146507923) (lf 1080959575597105187) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 8855211860285916020764) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956932425629850) (lf 138554572243056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3482023) (lf 101164197019656) (lf 3482023) (lf 3482023))) (node (node (lf 119309428007061) (lf 702645114417414168) (lf 119309428007061) (lf 119309428007061)) (node (lf 8389140541) (lf 7379481342685233922078) (lf 8389140541) (lf 8389140541)) (node (lf 7852564549) (lf 1130494775330652172) (lf 7852564549) (lf 7852564549)) (node (lf 3506497) (lf 972855590743834638) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 92369916657704) (lf 130856380121176) (lf 1006706695)) (node (lf 57727112241189) (lf 1080973871396290632) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 7084333445201925619756) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584210991) (lf 15838961772) (lf 7584210991) (lf 7584210991))) (node (node (lf 95118293049483) (lf 810734798842003486) (lf 1071964470836330564) (lf 95118293049483)) (node (lf 3154436111) (lf 131951596797976) (lf 3154436111) (lf 3154436111)) (node (lf 14564384979) (lf 1080959575597350958) (lf 14564384979) (lf 14564384979)) (node (lf 7986815065) (lf 1044942876092203076) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516071190661) (lf 12885426211) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 8855247889082935050268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338079) (lf 1135017065582264392) (lf 6510338079) (lf 6510338079)) (node (lf 3277077) (lf 882780299124572168) (lf 3277077) (lf 3277077))) (node (node (lf 10478164980977407000588) (lf 783712106733486108) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16980091037) (lf 123155906297886) (lf 16980091037) (lf 16980091037)) (node (lf 7986815079) (lf 1107970729880502284) (lf 7986815079) (lf 7986815079)) (node (lf 3227987) (lf 1062930883168305172) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1122313) (lf 138548129792067) (lf 6789149506826970382372) (lf 1122313)) (node (lf 57728185999369) (lf 7895909108658213191704) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947084) (lf 109962706092076) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211049) (lf 1130522264732368932) (lf 7584211049) (lf 7584211049))) (node (node (lf 1215997189164187654) (lf 864783498371137576) (lf 1071986461069115472) (lf 1215997189164187654)) (node (lf 4362461225) (lf 9298122867041077215256) (lf 4362461225) (lf 4362461225)) (node (lf 53332287234073) (lf 9298023803242437673012) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711436585662906428) (lf 138004547862608) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 118207768879251) (lf 16912769148) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288604825) (lf 8855337961075482624028) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401323098192) (lf 16845438984) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490079) (lf 91268860657676) (lf 3490079) (lf 3490079))) (node (node (lf 999886538786652302) (lf 1134993977180651550) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115624304824) (lf 1134993975838081054) (lf 106115624304824) (lf 106115624304824)) (node (lf 7584161895) (lf 1044920335231418382) (lf 7584161895) (lf 7584161895)) (node (lf 3473761) (lf 1062931982679932950) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 130853024677926) (lf 1335431)) (node (lf 95119098552453) (lf 810743600102408238) (lf 95119098552453) (lf 95119098552453)) (node (lf 1761481) (lf 8264925063722461151272) (lf 1761481) (lf 1761481)) (node (lf 16040943787) (lf 1071941933398343700) (lf 16040943787) (lf 16040943787))) (node (node (lf 92919001391241) (lf 1134996726496591896) (lf 7231952430489609371686) (lf 92919001391241)) (node (lf 11611234443) (lf 8264898033328603856920) (lf 11611234443) (lf 11611234443)) (node (lf 1728659) (lf 8855401020266358947884) (lf 1728659) (lf 1728659)) (node (lf 16577880275) (lf 1130522264866586662) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 810743593928343587) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339638579221) (lf 756690504405811228) (lf 31339638579221) (lf 31339638579221)) (node (lf 1810635) (lf 123158724870216) (lf 1810635) (lf 1810635)) (node (lf 141303352131776) (lf 1130534364192292972) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48929945329673) (lf 117653516156995) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056383) (lf 6641602572536254922782) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 1107970729612066824) (lf 1892515) (lf 1892515)) (node (lf 3309873) (lf 9530114062) (lf 3309873) (lf 3309873)))) (node (node (node (lf 9463472261) (lf 3506557) (lf 134153572876356) (lf 9463472261)) (node (lf 96218610196615) (lf 1179724) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933703852041) (lf 8855337967672552390696) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507057823917) (lf 16845684774) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13624270987) (lf 89620667269148) (lf 8781532985775163473976) (lf 13624270987)) (node (lf 130304812884133) (lf 8264925054926368129048) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098999269854691524) (lf 131953073193006) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023543) (lf 138001057972280) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 1135002771931029550) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 7084333436405832597532) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321693) (lf 9298059838636526469184) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 127552476479496) (lf 3211529) (lf 3211529))) (node (node (lf 972878684850667668) (lf 783709907710230552) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094009373) (lf 9297942726354516951070) (lf 4094009373) (lf 4094009373)) (node (lf 16443580645) (lf 85221547048972) (lf 16443580645) (lf 16443580645)) (node (lf 3195205) (lf 1153056754067488782) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617368583) (lf 98966986424372) (lf 129757942218856) (lf 2617368583)) (node (lf 31338833174537) (lf 138548129792076) (lf 31338833174537) (lf 31338833174537)) (node (lf 5167996939) (lf 8264925065921484406828) (lf 5167996939) (lf 5167996939)) (node (lf 132507192090799) (lf 16846323828) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 95118293049477) (lf 900806791724818462) (lf 8707836088069808390212) (lf 95118293049477)) (node (lf 61026049810447) (lf 7896071238244798824472) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804250415255) (lf 9298167915131978907694) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597305) (lf 1071964473856475204) (lf 7852597305) (lf 7852597305))) (node (node (lf 10537312389) (lf 13423108168) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542169) (lf 10469605404) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101321431) (lf 1008923970718318668) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 1098953083654373384) (lf 3326231) (lf 3326231))) (node (node (lf 103914386137229) (lf 900805697045331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 864777994974527518) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 10403037198) (lf 7986798631) (lf 7986798631)) (node (lf 3424599) (lf 90170020102166) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9740205143286557491204) (lf 774708756306296856) (lf 9002758795676143108132) (lf 9740205143286557491204)) (node (lf 101716168335497) (lf 6198817661073102192664) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663119) (lf 131952938975276) (lf 1663119) (lf 1663119)) (node (lf 7584194641) (lf 1130533259848810532) (lf 7584194641) (lf 7584194641))) (node (node (lf 87420906365063) (lf 783720904101576748) (lf 1108016358136594512) (lf 87420906365063)) (node (lf 7583670313) (lf 6198817663272125448220) (lf 7583670313) (lf 7583670313)) (node (lf 14564384969) (lf 1008905279020564532) (lf 14564384969) (lf 14564384969)) (node (lf 141304224653533) (lf 138005084799056) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 118208171532435) (lf 105558217064483) (lf 118208171532435) (lf 118208171532435)) (node (lf 105565532782744) (lf 1080949679992700956) (lf 105565532782744) (lf 105565532782744)) (node (lf 123709958095064) (lf 1130494775062216712) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227941) (lf 118756651761676) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 864783497096069160) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 8855446048566051340318) (lf 140750441922744) (lf 140750441922744)) (node (lf 108807456308923179341512744) (lf 1130534357884059662) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3162467) (lf 101166076067876) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 729663413244969092) (lf 3482023) (lf 107764488110136) (lf 729663413244969092)) (node (lf 99517413499013) (lf 95667175915566) (lf 99517413499013) (lf 99517413499013)) (node (lf 1892567) (lf 8264952085320225423400) (lf 1892567) (lf 1892567)) (node (lf 68727060930637) (lf 16845553686) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 6198790635083801870468) (lf 756694358065217564) (lf 9076680881059448520742) (lf 6198790635083801870468)) (node (lf 8633859947400709554314) (lf 7084324427007554584600) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564352197) (lf 9298239971626505338924) (lf 14564352197) (lf 14564352197)) (node (lf 2007157) (lf 1130533259983028262) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 11677491246) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 9297915703657241051164) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 15033172044) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 1130538762373087342) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560971784) (lf 138546787221539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1400987) (lf 774706002426953758) (lf 1400987) (lf 1400987)) (node (lf 1089999768121016482) (lf 698139315498287116) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3424565) (lf 135249460641806) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 15570108496) (lf 10000375941)) (node (lf 1035923583082487970) (lf 16912613500) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 14564270277) (lf 1134999473396219944) (lf 14564270277) (lf 14564270277)) (node (lf 9298240007368016167084) (lf 13154607172) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42333143932939) (lf 1008895937198424092) (lf 140749837041720) (lf 42333143932939)) (node (lf 1062952877763674276) (lf 810731500911099928) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098999269451923604) (lf 7896071250339426730030) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 135805928259798) (lf 1071957876786708536) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 99516071190675) (lf 900818892459933748) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 8264925057125391384604) (lf 134702591025317) (lf 134702591025317)) (node (lf 1843421) (lf 1135012667535753280) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 135249057988616) (lf 3195149) (lf 3195149))) (node (node (lf 237595) (lf 900803498022076440) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 7896017198347805163550) (lf 12953559213) (lf 12953559213)) (node (lf 15906676933) (lf 1044920335097200652) (lf 15906676933) (lf 15906676933)) (node (lf 3457353) (lf 107762072190996) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208302727) (lf 105564056191040) (lf 134156257230956) (lf 11208302727)) (node (lf 2751766537) (lf 6198808653873847435288) (lf 2751766537) (lf 2751766537)) (node (lf 59928551710733) (lf 7084360466799689891884) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943791) (lf 2097403) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907479523466) (lf 963857187447791646) (lf 1153056757691367492) (lf 774704907479523466)) (node (lf 855780147877691534) (lf 7896107267041817853976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 123157382692916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693418338057388088) (lf 1107993270875504708) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 1237015) (lf 14362001443) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 138548935098396) (lf 3825639449) (lf 3825639449)) (node (lf 14967038111) (lf 9298167937122211463254) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 8707836055084459556872) (lf 3391773) (lf 3391773))) (node (node (lf 990895282651873420) (lf 756691608480841758) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 9298023791147809767454) (lf 12953575599) (lf 12953575599)) (node (lf 15638257831) (lf 1130494775464869902) (lf 15638257831) (lf 15638257831)) (node (lf 3391835) (lf 129752439291926) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9740205152083657170948) (lf 810737553325326360) (lf 8560118002699601379364) (lf 9740205152083657170948)) (node (lf 128105521160357) (lf 86871619387416) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040845455) (lf 7896071249239915102252) (lf 16040845455) (lf 16040845455)) (node (lf 141303419363565) (lf 1130537657895387172) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671497359) (lf 864785697394393132) (lf 8781713156148537688168) (lf 10671497359)) (node (lf 1369155862459154472) (lf 86871887822876) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 15101272265) (lf 8855401024664405458996) (lf 15101272265) (lf 15101272265)) (node (lf 9335178535360133824700) (lf 1044953871208480856) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 963857191877664914) (lf 963875879145463872) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516147) (lf 9298122869240100470812) (lf 516147) (lf 516147)) (node (lf 140752589652184) (lf 1130511267736879112) (lf 140752589652184) (lf 140752589652184)) (node (lf 3162407) (lf 17181016076) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 1080956279210246184) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 6641602578033813061672) (lf 680003) (lf 680003)) (node (lf 132506789388457) (lf 1130538755930636302) (lf 132506789388457) (lf 132506789388457)) (node (lf 3342691) (lf 127554355527716) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p35502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5e3d38756a4c716d4309867d0c8149860d68039014145c61009170a34b068405244c18402469225ec4bd0a2a130292fc5db0c0d474611883010eff47443bf525d8bbe09ec921c44f24851d4641487508677010c20a433186760cc41d2525b8c2218b2918c5dd088a48c292cc5b50086495e2208414a4a316e492844b38bb6111425947f990561fe42c452558402090a929c5dd0882490e2dc860a8007000c077407f83f2014c921407d80fa000403f5251888218128cfc1a3233d493e1fd9244a49b040408d524b8ebe1daa924c29d0749475e23e811a8f6f475c3db5247805248ea922c0290819490e2eb8232a357177c8d55241859e08c291fc5990cc548f61688230a4770fec2d7840ca34f13e48d34f81804e008c7c0473b8fce1cea91cc1a700ba029291bc5e7246b01842125201806e044c90052338b6e182a915c1f924551d1e4108746a4631354212522f801e002c0bd522d801605f2915c5d100b208ca3c2c1f9023e062c119816b0f0a1d5640c8754a4530a0c22880a686a3086c0ad834d86a20e241a65227838215341ee87032226079a912c53f0aae15da8b8c06d22e1488e0b9855f09bd48860a68547097515ee2ac857a83070ebc1d483ab18d505fe0c1801502fd3f2e7e592211ffe098c812522184ce09bc7fb4fcb9e6e3cbc1328f2a9e7b41ac80483271f953c9e7938f3d064e3caa90fc1ff0082088a55ec36706c62af2323c53f09fe15da321c6470b1a190a90ec7070af5486e41a878f903e1e3a90cc5c70455485e2a381daa42b02bc06c52138d26170c35a41f3871a0e1c2ad81f2a423041400f520f8a7e15da906c59d003d482e092817ca413162c2c6866283bf070c0ef48098f4e2022107c1f7005a0aac10741df8a8e077a903c0af022148162ae852ea4070da41a45201815e0372363c6e30e251b0e36185950d8d47f60a291fc848b08042f48244a3ff0f7c8c0457f8a7e46da2bec57f0a2615f28fec547221147ee15f82c7052e036a8bdc3e322f547e60e181dea3ef0f7c33151f58ab615da8f9c0af01b547c60e481c301b547be198815ca3db080c14b801ea3d7443c1b7815ca3d30f7c1f751e781f6046a8f2c4950d39478e1c6839f0579478610085e50b3d477e3fb8734a3bb09dc2f2805f0481476e02d91b4a3b301e43bac77523af20ac39b479590421e528eac5f70462474e3fb8800a3a320a43c851cf8d923bea8e6c29505bd3866760831f1c311a5e2cf86e50d2e14ba8e5c5bd0cfe1bd431e482f83ee4594109472b905e1cac3f58568a3930eb41f4482590661b74396c72d1049102e1fd840aa38f471c80982491ffd471e13082551fe947160fb820ea387017405051c1894214ba8dfc5d90c0946f672c8e470d9e392a8ddc3fb0b4e10ac20551b98e821dda8dbc5590aed46d614a80b502211c8635886fa81c705cc2af81f481bf037c00680e28e031ab4353859e8a1b1af43804473877218a4378446d8fe21fcc3d741f1838a07c21fcc46d0a1a11ca1fbc1ff0076171419f827d045102a61fc838707ed029e054800b014d1c7e00487210e3d46ce05980dca36315ac8d7c705235b20ec3f44759904e1d628d5c20104f2090a8d4c5a9041d469e24984de8967134c21244a5894a12cc29751a58bbe090a8d1c5b70c0d46862f39196a33f04940c0519d83fe012400f4df7852a0af23a6c82b0e99205641488149beb37dc6fa852ea337171c02484148f771f9c3dd519990561dd28cbc6930d8945ae18a83728efb134c36247298e521df205cc1c901711da68b587688e671dc42b587330fe9461e8c38768a32b192417251938bd2090a8c8c2010489463e095817aa31b04940bd518b821e0b928c4c3cb03b9461e41e87e8a30b055c0a2801ea30705040a8801ea3030a5417241dd8a8e07728bfd16d0ad545f61b79146a2f715840e2810f03e545e610085eb048945de1e083f48e8320843a0517587860fd28b3c1c322cd1d3e40c874e901f208440746fd8dc61bf28b9c82b0f6d45c62f58242800f001c00085ab0c5a102c40788210f711f5641e87d4a2df1d7c3f5516da2321faa8b5c83d10591f663f987d8a2d31cb43eb515d838645728b3c3c103bd45963dd87e70ef5458e1df913ea2bb15248ae5161852a44da8afc7b71056200a8aec3cf03bd456e1eb83db1975456635283b50ddd455e309863ea2ab0a54170460f8b161b02306c60d0b16183a8a9c305065145463988836a29f02ec30d913e903b1784360472f8e5e2072899c3b72265453641d882ca29720fc8a4d1192279451e1df83eea27b0ecc89e514586de0fba8a1c36b221945061018205074944fe14a82c2a27b14f435286eea27744ac1f451398f561d7e418875ea26f08541e282bca26b0cbc89751338a7a18843785131875e0eb45b8512f852a0f141d2512d837e14f40e8512ba2321eaa894c3c702964422893c3d3195d449629e86eea247054c0de51218ee61fde414877e8f631ccc3d8471d8e3a1fdc2c4511f824a007a88ec1c503e5446e24984baa23320c441751178f52445641e8768a22721143b7c7f30edd20ee41e883aa22302ec161510f86d244361de83ee8ecb0f1415f47318e621d92885c3cf0a9207760e1814d03b944260e181dca20f06fc29b83ad03a144160e0854f07aa079a2b7c09d037915b62b785090ad9440e30c839f0a5d) (ReplayFast.packedGroup 6 0x3b2842c81708ca421a7c9c0ed08923ffa4c8c9910bda4b0c3679293200d26467c98ff501da112407691a11ff603b42139085238e26447ff52898bb216d433e8606a4df118c8dd51a1888e3ff2845d1bb210f4b342455085888603b283ec5b50c0d400e3af91069fd301649454fe7868212da1f9c3df07e53f5e2ac8646938713c427289c29323174436786d513222f8e2d386790bee20043fb92ae9323421c8d0908481db4b5407648d7828e04ba40bc02f24dd03b695f80ec880f34540b38bc882c7457c20340ed9f264a7c845907d1ff601849548817014a008401e803700724aec7eb80551fce235c5f188d902c603b40568f6c91af01547ff8ff502c2059c7b68ff903f2264405688d69fcf01544448ff51eda400c96380ad05b21d1407748179ff641f494f8061255210942e58247102e3f9c7fa80551ffe400c7fc85a70ff93f9e94f8061084a28d404692c09fcb0b3c11848179fce3f947f4805705b219b411887830fee205c40092890ca54b5602f881ea59f4b3c077529f80c22064212858b1ff64a7c01e84148bb7176c30552d38cba0902968c3c1221148de1f081eca39700cc91d508b80c248dc40c908b0362472c7fb51a9861a04ba845c0611032422a83fc6810c0941be100801e905720ac83f825520dd235e8d4926e81db03b446b92cf8e8e1c8a966c7cd0f714b2e20a85c309754b2633c8c36a58f015c0fc8fb91eda3f5c08f802b258b02b438f52c39ffe1b6c7fb52c18b161052845d23721154afe0308818a57b00f495652bb8ac207ba95cc46508154a0e02e8180a0fb017440c907ca3531c6c3da507da506003c02e818124e206940d391a920f94ade8af92aaa56b4aac2d380332567200c958d17308194a0e02e881925054ab62dc8414a54f15642834adf89ca13c456f528380ba4a0c0d39239254e4ab2957c057059e174411852ad9ff6109495485cb0b16141c20a8563048e420c24687cd100a3fe47ff92ab8b4e17da954c5e308494a9e02e8ffb084a162c20a929f9ffe10ac7fc5283a4e2422e7ff8ffd0d9e401a841c6790ce2422a83ed07d21061b3c83f5281854649ee18b8798a4df11948dd5241805647be2328408a3ab16fc20a51cb9ffe1b4480351a99ffa1b6c7ff510388b6007a839c0cb003d20f638680a89063156c88e482b84d6094483948298bca0902413c53f0af520863a78008903f17ac21248198bba10922f4c5e90d811ffe221929e8ffb17448ea47fb8b4649ea3f9c61323951fc637391028fcf013c94047e58cd649ba3f1c05324811f7e09391ee8fbb07dc8d447218dc61c82286c5510a1907460df81d083d307040f4420d83ee0832109c1f70425082e0fb820a842307dc10841d3837e074a0eac1bf03a907360df81cc839f06fc0e7440787f6101a204c3fb0811103e1fd840e83cf07040f341e58382079211ac1f9046908be0fc822e846307e411847b3885e4a0a3b8c7b30ee11d9e3d987668f4b1fcc3d247c78fe61fc23d3c7f30f8d1d6e3f9875a8f1b1e9c3c647498f4e1d2239ec7a70e791e6e3f3879a8e4f1f9c39347c5903e1f123dfc81f0f7d1e7e413879e8f4720c43d1479990621e623e1c8310f851f3e41e87ce8f1720643c5429390420a4a3e6c8210f990c2e415830a8e4b20ac392473f90561cfa38dc8290e3516263ff85888fa71ff42c447d18ff61622288c7e50a211f3e3ee85108f4b1f8c28847a38fbe1442248c7d309211e763e784908f371f4424843858f4a0e123ccc7a307090c2e3cc830a8f1b1e74185478b8f360c2a149c78d05251c963c5829280131c9400447238e46002238dc71b00111c9e3938008a42f070c90b52a58a8647d2912c4f5244948a60d89228a43307fc90c51dd840247728f2c6e523c9083e2d6820e81c70714071514787be451a097c1c7025d1a76372869c853f080c14f42418402090211fc201047d07660e181d883b7070c0ed41e183860782115c1ff045508a60ff8228844b07fc112422783fe089a11ec2010479186637386188df71b8c37d46f98dc61be2189c2050625088e0ff822283df07140f741f5838a07d20f6c1c503d91bfe37186fea24b0eec89252718bce49c28d5c069235545e60369178a54705b400f42c78b06194a160c2c107160b1a950c51709014a7e01e929d8b86105294dc65d0d0d4a6605680eea50700cc94151d584aa475294bc44709a648da94ac5bf0675090e02f82010bca090a949c05f04ee464a3c4c7a70f1149ee135927aa517096494552918bc21afa8eac1f905a219bc8ea51d3a3a617da226c03d089a48e28d8c54d2361464e1009192a51f1bd4909831502754a362f49196881b0fec206524587f6169c922423383f208ca945c1f90ba208ca944c5830bed4a1e012819700f54a16083801ea47b07e491e528387f6169c20647e1898e1f5e28887d7104e1f82940c5d1248149fe2d385cd0cde17da404c73d101217da93ec8090e7949ee33a85f6a4f31edc03d5277823e06340b55269835649a293ad1df00e948c60359230a4e7128c297447b88f614ba938c06b09ba10923c2c0590f092036415880c8e8720a43a148179042205a937c2a90b5611a492d526d8efe0bfa8e8c1f923a149ae0d692698072029240dc6530f121e9c40d5267815603ba932c2a908d203223d0c83d0f420e12928c5dd24a149060fc82532481)) (q (ReplayFast.packedGroup 6 0x7246e18e9d003e07fc2c88e75054a09244738eed1da6524620a948f888611041444eed871a0e7c16181ff1cea370c1528eed1211523604d8288a917071c0e4906e9ddb119477652fd84c24bf43ee5489838e072447b801ea90f0a9c6d454858392071c8ce8db3007601146b28d9f08664ad2390c54507921c82a41c33f0449520606281d2a8ff054c1b681b8a8fb14d489d86f0a8f7080c10082dea8f314dc9d75477a2ba00fca24547582ee05e400f54738a9a06fc29b87a2868b0d14a2b547185360b92a37c6350c5e167aa36c6a90d5e167aa35c55f02e607baa34c55f02e607c2a33d16f0ad15196292851f09bd518e0f49187a30e15a2a27c4f9289d502e2cb940aa8c302ec0728118a8bf020c08d545d879e1beaa2dc4b1236d503e2a4940ea8931524a245459812e0472a2bc5c50455512e2a4944a85cf08dc14242e385ce0e4c1715455829a485aa15c3c72855514e080865d05c951461ac8cdaa89f053425c544d8f621442a1cc0972871512e0a59449879e4422a04c5412811511e2a193c0a84b1504a12544587be0b82a21c53522b1510624d812ea28b0f7c8a2543f87861bf2a1ec51509bd50ee1e081dca8731404891543780ca08f2a1ac5410af51b7635286dca867193ca18c3dd0aaa1c12a17c3b104120d74196542d88b602e2a15c14b03b150a62e08226a79704c49e5542787be450aa12c70b0df948fe2ca923ea84714e437854218a8646daa0fc3410d69507611b8374a8371504385857aa32b03948ca54198b820892a0bc5430af515e629f8578a82b1c240545413844a17142e086fea823151437d540f879e1bf2239c53908e5503632e81010901502e8fe801ea8131c1c2bd53f188b64fc2a03c1530365501631b86310b3d500e045811ca8030f5c9f1c55127c54ffe35e93fd87ae1c0a9fdc29527f3040416f44cb8fb2132a9fbc215061a0d1a9eec3cb01aa076409e81490102025c8f693dca77b0f349de53f381a64fca9fac64f0e094fce066801ea7e303d405c47a7842a0a12235c7a708d54fbe0a984baa7db057c0da432b876a0caa9dec54127794fae2f2823ea7c30f2c9f053e98a824f029f3c65d05c14ef638393bca7cb1c1c2be53e38d7a1c0a9f0c543270d4f7606a93dca7bf20b48ac53dd83b20b0c15e814927b71704114432b86561e7c41986eea7b30eec29e861b0de14f5e10a93d50dea0afa9eac21506914f4e1df939aa7a303548ae53cf883e167a9e6c15327971a7c1a553c981aa07629e3c515236d4f1627d91b6a78714fc9e0c501236d4efe032801ea773150c9dc53bd8c721bf29ddc8370f8e159a9dcc70d0af54ede1ed83dd175d4ed61e1939aa7270f8c9c953b389ca15b29d8c3dd0e06444e88981e8a75f04dc0e853ad82ce349a9d5d11922b14ea61a793a787320afa9d2c3ef27470e4c15f450f8a1e11ba9d0c15922114e7e8a686eea73b1b7439688408f4b1e94422539b87be0fd29ccc54325a14e5e28e84b6a72b0c6c15645798aae15e29c9c0fd10614e461b780a88af313d42bc538f81fa0b929c6c5df047d1f663ec88448f4f1e9c41b538b8b8a08929c4c8330e5a1b829c3c0d523f14e1615e9383853218f29c0c4b7008e47529bfc5bd0d6a166431e537d808a088a9bdc54322cd4de62a191f8a6ef16cc98d520b8342482a9bac03b044d4afe22492bea6e7013c03a5371832a4c649b7c77500f9447e031911ea6db049426f536b80ca4b5a9b4c02723b24d429b3c5d10b524d9633c85f6a6c700a40cd9279a4f248ea414c06510514d660129358a6c30104113535f863e082a9aec25f0b620c9c03a877504214cce0229332a5bf16cc96f535b8abe44729acc43108194d5e34a8312a6ab01142e2834504514d4e2d39320a6a316a498d534f8b4e4c8403c534d8f560fa29a5c79505fd4d262d485cd0cde4bf498d534780464d160278078a68709c48b8534189aa10fc40f533f804617343368809901201e299ec4d1099e14ba3bcc77904214cee15282fe898309d426053398b72495a23dc47708f548f62ea923ca66f122c99ac7cd0e714cce13f85bb26630cf4114532b86424caa997c5b70c094cb62d9840aa65716c410852b98b664ae2994c5dd088248ca993c079264b477c11853238bba11143055321a5621cda98fc5df0c154c7603484c0a387069c8e1515f8816457c2fb531b805a0a948e2531980660c7c10853178b8a08a2973d2e710054c562c58226a6270f1489f53118b764c3e224930d8bba182a985c15322354c260b7812ea60f01740d280a4a60b0a04981c05f09814c062dd8226a5ff0f7c88752fda332200c2fb52058926481297dc0350b664ac297cc2a525e54bde24b812ea0ff176483f47798ef21d3c09d52f580760b02979c5b3238a459420652f18b8e08a2977c1610e354bb61df83ef25d70e4c16152e98b8e089a973d19904214b9695992aaa5c700d42d485f7100646648e292e18542480296fc03508192f8e2e88be2a59b4b348bc52dd8ba2096c11852db8ac61c5a204c03308114b662f5810104814b5e16e92d58bca4642414c2dd10514b36087817ea56f4adc40b5273895649ca963c4f109193e4e30a8f92a58715a43d187eaa53f0a742cf528b8a3a149424051a1825e007a329c2d50ca526462c9863c81db264407646178c2e3e4e058829e932326447c940eda342) (q (ReplayFast.packedGroup 6 0x62403a4005871a0e7c1618e75000e00146b687f1007a38fc01c803b055216ac23487971c0e384433b8c93141a023460382491c16179496947978f2e204c0478a0c9027204c643803b03862cac0108c071b862a8c09b840f0f7a1ca42fa82131ce1370e0458a0c902700f401c88130bb248cc0e18b2b007200ec1c6839b01220a0c5518347026e318a3f8c021071a0e6c6b2803d007600e46d98dc31b521fc46df85d91026525c8438451246602441418aa31b620d1c1af8c62a10f146c29484b88fe309843ee877b0f7649bc6db4741a10e102a002cda5000a0aa403780071cea00841c6839f05861d0423394971dd201241368ffb03ee4d443b9877b0e7611f408b8de7009e4ca49b94741855201bc1c6839f058604745064005800e39d43f8825f0b5a4c6c3bd873b0eee1d043b981f7055201bc010838d073e0b0c00280751da64ca601081c3141a27344298467292e02fc023871b02663842002c005009e03242338a0e9da711f408b4a0f88fa379a3f8c00705520e341cf82c3038e07243f8919d292e31c2409c51b0a5212fa3f8c2a9071a0e7c16194851ff619dc64986811d091dfe20587b700f1083e30f8c06800f39d4008838d073e0b0c2968523072a146c29487f10efe0b840038247041e097c136826910260e6c2948da91b7e36c42dd85df23263b4a409c51b0a5a39d429185290fe20e7c1ca877f05c2001c123820f04be09b450782e5071a0b0ca4b82a9102548a640887bb08153b4e2cf94830d39283e008839b0a5201247698e70841f001c123839f072a1dfc170851b0a4614b429487f11cea00441cd820f141e100493282611b123b4e2ef85b92326167c994869c941f083c6b282a9071a0e7c16183950efe0b946be846910270404506420f873e0e543bf82e5020239d401d8dc3007a0e341cf82c3072a1dfc17080071ca6148c294820f24ca098412e8ecf1d624a4c8d592291dbe389c76584df098a283a107ce750076370c01e80210cd6525c2d586111da618b2003c39f0efe0b2473a838d0586001c01088130cd6083c6b2803d007636cc6e18da90b560bfc8e29487a3321e4a107c66b05520bfc3c9880d23321f941079265a4ca012401e8d70a4cb35f401d8e689027371c6c782a9007a3b5c2348c070f2f023450640078efe0b2473a8021000e370c40985ad238a1ddc3ca82ff0cd619dc7784007873e0e543bf82e11cea0e3416180450392071c8ce82c90042071400392650cd6521ca4882a905fe1e4c3cb880d0e761f9403a8e0f030e0624a50d22f1c4d521e33581c9038e467403c87370e7245cc3ca94a0a4cb371c76b82a908d231c2003c1c9038e46740029487000e01f439b873922e61cfc3ca94a71b8e499476b54a78cd6528617f82a91b6616aca4b840a800f01440e481c7233a07140c394a102f619ac3088da31c4e0aa42348006a943385c0ca93431d7d521e0029491290e526676b842d1de152466d9842d1b6d521e33582a905fe1e4c39f94970191204e0108dc31b5239e433582ff0f261e5c406873f0e761f9473480471c0e204c03a8005019252162338ffa9027071c0e28187031205ec710477f8efe204c7184e9da4fa01e2409c8130efe3a74123949304be098412085df1b113a7674e877f1ca6370c335820f0eee1e5417f82d122f238d2837c54f28c53a764098e750efe394c6e180211b5235942d6825f238a1dcc3fb91791b5a014c91e48139b4a39d401e838d073e0b0c3bf8e530cd618446e188131d3a16b41078777101e525c3164f1585aa0bfa74ec03d03920714734846918a6301c16a808d02223762409c03d0cd6091c4098e6908d2314c64982d11e2a3982409c247007a0984124881308d23b3c40d8e8c902709242d68247007219ac308802103862cac3168c9310262834394808b1e2a084c55181371c151dfe3bf8e529037177c120477f8392071c8ce8e75007600841c6839f05861844335877f1d3a359440d8dad0482172c2ef8dbf04da521240dc25310353a7633582a91d3a11a42d587e518a6324c40882d10f76102c78a8d75085a3a4278ac2410bbe1a1a74ec2a91afa3a7411e8e8c9d3b0b441298bfc8eff19ac01d81c9038e467401082471d3a0aa478a8d7d22f23a3416885d500a60bfc3bf82309e2b11a42d587e51da720443dd840e9d3b091c33586110076359440d8dad04ea36fc2e6948490370b442ea8053103608c273ad4a31da60e341cf82c3038e0e540e48e7520de0b8273acdc3038e0724a448e75290e3c54168906f1d39521ea449499038e07242338ef105a241bc7484e75a912071c0e48dc705a241bc6d64dc39cea521c6e14e75854a0aa473a4df59bea0b541678ea09beb14b4291851b0a5237741688df49da7528c1ca838d073e0b0ca45847d05be3b4c0e381c92942524400f54a59d1a0b3c6f154a19b5a36746d482cf054e5222a48ced305520e341cf82c31da6522ca5088e70b225264a489496a943522ca5054a3838e0724a4e54a1848e52846d6824904aa36a49808dbea943071c0e482a92932525c233919d1d2209247fd549fa3be01e2a4ec1ff003d526e1ea83e8a933071c0e48909003d525ea4b846708c636caa4bcdb708d23b1aa4aceed089e524ea49824904be35d2a49ce6104a635c2776ceed04c209547304eed9ce2092474c4ed3871a0e7c161948b038e) (ReplayFast.packedGroup 6 0x46643fb923d1cf24ddc76b490796821774002839f038e0e340e4919d08820af46c4890700a63ab2483c1c9038e46742da89071d5b3a447508e610ce20a9464586831d59241e01180790e721f3439a87f70e6e46640e481c7233a070c0fc923d1cf20a941058907120a2ca400f80471c2e181409a86650e3e02fc2458ef09b1319f49284b4189ba0e7c0e3838d039236fc6c48ee91d32094c77a8f1116823b3c8ce82bd1ce20a241528ed313e12d0677a8f1100a6094c0118465085a01e439b873522e61fdc20585810fc62d0277ac05304a6008c0e381c90ce20b4491e87830f0e1e5439d82ff00f20a942168e71233a3b3a74ec11513e538b6011825f25f138060e381c3008a0cf40d7815c948f008c0148db29447288c7008a0905da291a700c2eb05e6284a511ca0314460be450d4dfd8e6e466460c8ee29ad3097c1348e64819346e40644ca9804e008c6d44c1984be4dda5a0c47d1bdd0d1602283449533091c303492f85be198a429c2750c0d1376002892f0c261374213839f038e0e341cd852903922a542df919d057a214c6b28d711b020a9421a8d850bc611f4954811709a621442cf86450d4e1a72429c38d073e07240e384dd152a467415e892f084e071421d826d08723b946db8f811ff607dc152935108fa4aa43b9877b022e379c26a873b10a62784056804f1c524bbc9b9492f89ba071c0e4892f233a2a5654a843308723b1a54acd81085635f2497c4dd039207144978d651b1e35c433782a504c24d443bb87951e2a0bfc6b482c912670474088492f838e072421d826d086610e47638ee51b6e3e047788ffb0cde0a949a887770ef61e5439d82ff05a23a441009341003e38a402380071c211d360628a028b0f011470780231dae0e7c0e1839505ca378c056804f05aa24cc60c8b41125e086c6548135026e1c7c39b80748b0b3c1493f8eca89bb35b413684dd000a16146dd8db70cf21d322c2c1c9038e161c8ce80050b8207fc6b680230b0a09b426e801f152a184c320863d042e2a646fe873722e6380433c8ec71dfa48ec37a8ef49c033b4c4ff4a998bda3b9422992c8952b07240e38587233a35b42c284dd0bda2a5433c8a991d96114c2328d4c953313746b68587152a19e40e481c703fe007c022919d040e1614136800503863a747078e010e6e45cc7168a99232e04744ff51978b82085c32085930a06421627c842495332a645748a73042e03145534e2d830e06247164e01804601f400381871b9f05f47134a958392071c8ce8ee51de23b1c3378e9c8b0f35b426e8e311c02161a2c2cd6d000a13746e781c70a3614a40e485850b0e39b40ff919d003e011425c458784da4da49a4804f1e0a11f46f54585800a13746b68dcf1c0238c42f680051ada13746e791970d161994700802304da071c0e181c903fe467400f80451d3a3b5c70785cd210a17dc2c285870b4a3b6c37a9245251e389c0c48051000e047c39b87350e3e1fdc54a923d251a3a32947c5c10436085c35a85990c892a5654a80bf14bd4a360e481c7233a35b4136928d1dbe1b447588271023a140c4fc528d89a6140c40f5245838e071426a8184a10b008c401880722e61cec03e8007030e38b60be8e2c9d3b008c13690851006201c8b9873b1d3a205c03e8007030e05f47145085a4fe421477851978cca3804011826d038e0724309867f0bc637f439b873b22e6201c74281ff0b8246742cf8ee3102e4aac91d85cf1dea1a4c77c4e9d838e07240ff919d003e011470888171c1d38b60e381c91c4238a48ce88171c4d37f6011807d268e01e40c3805102fa37f2700c26d26a24da49a4877b009e014439d807d030e05f47168dfd88fa37526e7c66504da36ec3a6cdcf1b5216a40138dfd0e6e1cec8b988071c0217dc6d985cd0b9e10fc6e3874d09a64aa2700cda9004e16a42064dfd80fa01e40c380511bf9373e13681c7039207fc2e0919d003e36cc01080451b3e373c03e8007030e37f60be8da29b9f1cdc39d9173100e48ec93f92ab1b96371c2e785d10c26373c6d6869323c137e674e92aa9b2f169c9724a0f84c24d422f7c4d325191376002839f038e0e340e485ef09ba35946be85bf233a0af46b882612692363c30986d51b26366c37a867f0c7d137613684e1000a0e7c0e3838d03921b6c36a86cf141e467415e874d09ba372c73e93692692014c0278f1b1d4a4b5c6fc474d84da373c74093692692013c78e847d1bf913760e481c7233a09b425a84dd1ba63a143a6936f26a1137625a81c9038e467413686f50c86199433f8d9709ba01f43a6c1c7038a061c0c8819702f6380226ec5cd0e6e1cec3a688070bee16a46d48e070046065c947811f0bce388426e91969b2f09b46e38e791c2e4d440cb936e941f146c2948eb11db63b8c5078ede8bdf138400284010db61b543678d9704da17ba6cbc51b0a5235e46c98d9b1b2e283e2de86930dea507c25c45efa6a649148b9880324fe17bc9558679141d17be9a9924522e6200c93f87b90f9a17bc50792c700f94d4e0149352941f36dc7789347141d520e0cd807ca653184c8f04fe78a3614a425c81c70386146c2948fe702b905f60e381c509aa05f298fc21f057948360e381c924194b4e12b819b00f5421e2c986449ceb16d46e1c67d0c09204e2dc844b263d1fc62328a0c800b0014727400780a2)))) (q (q (ReplayFast.packedGroup 6 0x39c4841908a9b3f36a46df8dc71b3e098433c85cd2569364e1638d65000a16d413d85df1b25372e6db82a51ff535a66b48db29afb1a0c3034d6b9c62097471c4d65858e00141cf838d072a359415e8dcb1afa0b846b582471dda16d49874d938892182a6b5cd931ad636926c9cd93291135f623e8d7c9b9735f423e8d819c6a0b447294d7d871a0e7c6b282bd1c860b1c0028d7d1b0237d49318eed1b1e0a946dd8a0f0ef61eec6e588172949372e2df803d1b12214454c809b082936ee6f782cf1d31363e73082cf1bb136066be8395073e0b7c1c68d65057a070c6c088f7114a03144934d819c8635f41ca839f05be0e346b282bd058e00140e381c91b12360400f8d8f1dda364c1528e69085639c26c9ca03011a2ff26c7c52d0a4636126c4c1c7039200f400f4d819afa0e541cf82df071a359415e82c7000a14b40e381c30a46072400f8d811dda361693184809b0335c46bc808d182535f61cf838d1aca0af472182c7000a14b40e38523039236b46ce8da9049212046c0801f007a36cc6be926317c636fa6c0c395073e0b7c6d68d9d059e046442a4d7d9b66498c2158dbe9af3292c4eb80c5141535c604a808f139627ec06289f09ad70a947184d69854a39a26b2c1c9038e07fc1638c198076007a5a0c39f072a07240e2811108fa0b8254cc1c70392239c00f49338cfe3bf2483c32117fd18261b6828489bb16d433e91be858f13741638e4a881310b477a8c18858f0b1c002839f071a16d420486130cfa4a2413a8d8888130b1c6b580050b6a0b1c2f58409084e24cc48384091b363b8c2168efc8b0f161c765842d1dc9161e21884371d8d102648381c9038e0b1c100801f000a2d0422286090b0e1a0c6e98ec51e1a09a40cd807d0e6e37f48b98efd1dc63a1423280450812386a2c3c6091682111448382c70b0e374c7628269153201f40cd8e4695333bf454c86711e412a6639b919904d23b8c2328c19187a09d474245878c122d04222851b120e07240e382c70402007c01080050a52161c6d88db31b7609a4a41873722e648ec6e586f526fe056c25c45878c122d042228907000a16d416385eb0b0e3b1c75a8ee504d2520c39b91991832214c7fd45878c122d0422289070392071c1638201003e00842f5800515323b5c7588e890ce209a403e87372332359413a858725b227fa6b2c39f071a0af4734864326561bd476d4a99800a16d41cf838d08ca35947828a990ce230f413a82bd1cda0a946494d6588ca00846b286711d7e09a4a41873722e64ae42048e79008a385a6b2c0050b6a0e7c1c6860704ea0af46498643054a1bd473286d91cf918265a08445000a16d416385eb073e0e346bc8d850c12366c36c86071b2609d437a8ca9857a190a5a0c907000a2d046b28d811b1e35f433884650c1235325a0c5230a5a12041638b4104ea35c41348e3896830b1c483839f071a0af46b48b41246236946548e211c5a3a26758819b1d953886732819b1cd932a603e8737233238fc60c8e309683148c2968481195236941528b40995332a45054d758aaa4ec25a0cd691ff639e47328e211cd219c40c78465266e01f2483c2c70a5a148c2208481120e2d048bc4d71847a04044fc4d6b84f245c22edc5db09bd2d060808a34920f0014163838d073e07240e3919d057a241c220881f0986080400f804700422d046db8da91b3e10dc12f8dbb2462368c028811f0312001c3a8c7350ea205aa5a0c5230a5a2d042404ca9820245e25a0d179020211040e481c7233a16d42f58a07054a3a14499c6830c09241e0e481c70402007c023919d080235946c08d8f24ca19c415292531ad60e341cd82791af20d1c18f8c690c131a0c6cd42c7873e071c1ca81c9120e35946c08d75126618241708d8f05a217543388b41233a35c401682a505fe1e4c3c89199102a0b1c8e24b419b0235946be8465196118266548427168217743044ca9968217740e3851b0a5207246548e8903fe467400f80450c12111425c4e89800a2d04654867d0c2616d41cf838d1b130af43204ca99266241c6ba8d811aca2d041cf81c7071a0e540e482e11b1e0b443388ca9233a110415e8d71054a3142654cd811aca35f42328c15198e180c6674933920e35d45a080050b6a071c28d85290392091c1289493126635e2483c005168216d40e3851b0a520724483824704a609a4a498e891267467499993230971241e5a080050b6a0e7c0e3838d0392241c6d68053126632a452380790e6a1fdc91e8f151b8d32a649989071b5a014c0e381c9233a36246548dc700f2477c91e4933920e36b46db8b41038e072421684371b6636ec8ce8d89095e48c46548dc71b3e368c0c48eac920f241c5a085dd126536265a08d89000924ce213852d073e148c1ca81c9038a182417089330901465e7638e690ce24cea7c0ce91085a3a32756c05324ea48f2304c0050b6a0e7c0e3838d0392184c33e86410c120af410b949c920f2d0400285b5073e071c1c681c9120e3ab478ac6130cfa190415e81ff003e085c9444ead8046071c0e48ead03fe007c0228f1500a601e439b873522e61fdc91e8ef11dae490470b4f159d5a07240e381ff003e01140118e911d423a34705867108ca4cdc788c07d000e065c71292311d293ab60118ead1d223a3473093771deb459495c4ead8046014c03c87370e6a) (ReplayFast.packedGroup 6 0x369433c8df908fa37f42d392b324fe4aac73c8e170b9e4dc478e8ebf048a0b242c287b90f7a1e5439e8729060201f410883e7030e45aa2c2d27f24761ecc78d85ef0b0937f60e28e691c1e16a476b85cd0bee201c39d807d000e061ca504df98cf2010c020803f0bb6393c6fe8e691c1e378c2d4804f00f21cdc39d9199100e08442fb83270b9e173476d8edf1bf23b5a6fec679008201bc2ed8e4f0386380408d80df0542384c39b873b2332201c3ee927f2556173c91d8dfc9c2701e40278dd69c0307143de873d00f201f40278051030e48bc6ea4dfd9cf23a0473e8df98c261a4c2de91e09b4b30646db803f001637642ed8da500f201f40298051030e382c712817d032e3a526d2cc191b6e010402180111bb2176c39d88071bf237f439d88070e6e45cc2ed8e4f1d1a369433c86130bc648ec9558ea50b9e16f475486930b3d37f62ed873b100e4d9a6fcce691cc2169c33c85d10bed36de7328dd91832176c0e181c901c20a846db87dd0ef61cec03c8def80a638d26dbce4f0392070c07082b9054239942ed8e610cf2014c41080791cf21cd43fb87e71b6d376660c806f1c9e070c0e480210052009c0128e651bb24a54070843f057239b471c8e069b6f11f46db4dd99cd2383c2e08d6b057208ac19e828a9b7f038415c8ffa9b770a840704db7838607246ec8d658572038260cc00500de176c727839f072a01b403382df1aca478c1448117153227cc60c89f105da27fa6d2ce991d4249fc7464d6580de00140368d650516019c035804d1b4a36dc6f784391bcd36de03785db1b7610e454a843b1c5236dc7488ee500460b3c2578df91c221cd40034dbb9b7e38ac74c8dbb1dd2008c21b8df91dfe1cd470080071c253696033806d009a176c6fe8dbf1bde3a646dd8ee2845f379c7488da5059e08ba6fec06700d601b402685db1bfa37746ea8d9d004601e439a87f7245537f603685db1b4a1cd43fb92af1c6936969a38da49b1345fc3784d65800a019c036806f0bb635946dd8d8900ce106c08b89f89b1310e474882cf1bcd35961ca800500ce0e7c03682df00de3a722edce4f048e176c6fe8d651b1235ac03680049ae3109c8cd45db9d0a091c2da85db1ad635c492f4e858bba0e6c29485db048e35ac002800b260216d411481ff0c0e18c42cf8d9b8d561a726b5c0411ad5176e2ed82472926177c7428d7d1b353a162ed9493048e097c2ef8e851afb16d46be4f15808a12f271cc4b50daa39f26fec5db1ad9362671882671c9535ae2e082b9044d176e6c48e3500be176c6fe8d6a9b13176c1288e388bb7091c6c481b100c2176c8c991bd0362148c0d285292326137c95f45db9b1206940d882470a4614a46b485b50892176c95f4f0d822600126c4cd891ddb002c01b8004858f071c0e482c69b1301846c48f0d048e0294a458eed08a23f9a6c4cf0d048e01840528d8904025252786c2470b82089c15c8ef980c2001277ac7b7250d1de62d883270ef13b8e11793469d9f09fc9914ec584a60b3c0c79373045f477c1174e89a2424712738c39f071a070c0e480db01be010415f4e65838e0724100806d003d397601f80e09c5b16cc01a91d92389388612680789bf31fdc1174df5859e287a6e9c55503d1372e2d1825b0bed367e54a8df91d8d35c66cf8d709b8f3bc491e8e909b6714f41dd86f09b53445c1f44d9f80ce00126c9c06d047935c660c8a989ad3392c12a8e349acb094c1368e98983319fc72e4a998a5a148c2404933859e27ca410c2d124da48f23f8c82102751e5e01a85b31ae24dda163c591003d001616380051aca364c3cb87f11dd209ec94447f1858e359410081c7039230643cb8d651b261fc416382011b120014309851b073e0e3429482bd1b963fec1308a99007224cc32085bd097d1fc61638d6504021e5c1cf81c7071a072413b8273057a372c00f8ffb1d6a0e341cd8039011a38441a3831f14091e5e1638d65040236241cf81c7071a070c1cd81c91b4a1e5c13d827704e60af400f8039011a025404883471af21fc42158d691c1e27344da813714091fc67678e71054a1fc26b8d16508151e5e3cb80051aca0b1c1008d891b26179494482411b4a0e7c0e3838d0392007c01d82bd1b3e35c440b87bd0e52283c7184d718076070c6b48e211ae230126cfc679085619746b48e2118151e5e0028d65058e08046c48d93251236941cf81c7071a07247678465003e00ec01c82bd1ce2384c15285b30f2d364e1638d65040236246c98d9f048e09dc1398dd31bea36a46df8dc71b6600d42d4842b256649fa6fac2c71aca08046c48d931b3e091c13b82731ba60e341cf82bd04e608046c4852d038e070c29181c9038a007c04680951af2120408882c91c5a1fc42158df49ba736dc7638ef11dd23ad47fd9349085e3b9494b86d11df1367e6c982c71aca08040e381c91ba6367c6db8ef11dd219bc11e801f059200ec7fd82611c8f283c70dd34b0eed367e1638d650402071c0e48c19058e35946c98dd3040236241cf838d072a0af470d8039047a0b241728d9f1c5a04043f84e2d9d9e39a476b8e21232e521c5074d9f9b7e36cc2158d9e9c433b3c1308e689c37071c0e4801e9ba737f46e98dca9bfb00eca514dd3840236246b48dd3085636fc6fac2a51ce1374e1008d891ad2071c0e4801f004200e46cf82a508ca)) (q (ReplayFast.packedGroup 6 0x4ac0c04adf89da2b7a715c0571fc91e6e1ff879a8f3b0ffc3ce449187fe12423c6c1fd0f191e2e0fe878a861707f4185429383f60a4a392c1fb0e4937ae1db8dea8e0715543814a478776291a714c035265905f6035817c9c4f10c49234e2580ba482a70bc3cb270d384e2a393a09c2301ac9a04e0f84aa4aba6e1c3e110610cde2b08dc2824f0cdc0934e0b80924ba2703c3c3284938062a4945c903f01b440f4dfd809248626fac3dd222a20ec6fa4df987c251a26fac5550e06079c35b815f09bd37be29984870ad537ae29d94809bcf14ec1f491392901378e29b83b309e215a48b794789bc3466c94a82bc9bbb44248fc80af230937660ab81e09baf15544169115107607a46eac2d528611c0e1ee87029b9f0eec29e875f223207449e591249b8f0f240a986b10695370e1f1810f03e936fe2f384d9084936ee2a685689b6f0354a154db18472196c8aa4dad8fd215a26d2c54b0a6e15a26d1c393070e0afa6cfc3c703b91fc6056802b0fe136762a9816703cd363e2a7856b23621fa4324911523fe03940f44d858e1245d26c0c5611acb03fc88e4c198ad22d068d687028997142c28483d70d7a132c3814a9987320e2410a82be952b0b8417280af277d29361e293a70691291e29e81d292af255c24047338e6607a24abc067240d1f9e2de9328824f049c9ab47bd80a64b723dcc4492579068602e8125034206022c2c1c70392161239ec4d30d85176e02180e084230c9c1084577806a4ac2122d1d30461013602682451ad913761b78284848b1374122852d80b63c32122ce4f048a176c03084271dda14b40e385230a36072400292950aee399400f84811c8638fc1ca839f05be10ac2148eff1bd63a5433e82cf125a122449845db89ba3bb42ed81c70392018439e801f1bae0e54100947b124a0b3c71a473d9dda071c0e4809b003e0e54100947b11d238d41678dd689bb3be477691f0873716cc1cd4245848a3bb4030800523e2091403084471dda07240e3801f000a393c94a873d0a5a148c089848109ba392a39ece3f1c8610ac4ab46c58142028c0d88286873700d41cd4245809a35b2117c0350b664712026c2451c9e14b4291804d000a019c3de8480839b019c5a0404d809a109c7279295039a39941cf81c7072a0724117806708fa3e04a4c801f05c217be168891c845f01342138e4f048a17742da8dc31531013611781cd048a176c7278e6524b201342f78def1c7e39940e481c7003e07fc362802900f21cd43fb923d08fa1ee2362c73d1d1917be0e68e650bde014c0278ddc8bdf0e540e68e65073e0b7c0e481c7009a007c0ff920d045e091472792590bb617bc33e86c51bc63a3473482cf004e249403c84170e6a1fdc9488fe50bae3b7a362c5db039a39941228e4f03fe1cf401480790e6a1fdc2ee85b50386072407082a10c0a38b420b8d8f0462175c3628e808e7b070c0e4873d1cc1013611782451c9e49640e68e650bb6070c0e4804d0f7a35942f747bd8bba16d433e841b0c0917be3dc85ef1d8e371c014949e8f73070c0e48e791dae1cf66dd8e2c8bdf070c0e486711b7620847308e2d1d1908be72782450a5a148c0028067045e478c6c2422f8bb60734002822f009a393c12285b500de0e7c1ca8e6500d6019c92b82df022e291c3f385ef1b5a368c6ce8ec51b6117be39e85ef1d191cf63de873d1c4e1ee46ea47e79c9e09fc9448a988f7b3ac46f087b988ca37d239ecec51bc617be2328a36845f01347328067045d161e13a8d6a8737102c8b291c4839b002c0028043048a393c1cf83950bba0734116839b088a39d417085871c8610b471f4587845a3604657439b80a61774020803f00860084008800b1c9e16d42ed8587073617bc70380791c5a1cd415087f7247a498c70b45ef8086161c02980410042176c72780790e6e1cd48b987f7247a17bc9ac8e6d1e0a38b415092628bdf01042ed8e4f0b0216cc1188e790592184c33e86628737161c02985db1c9e383c7348ecb0bde4a1c756935d0e6a3b5c76d87f70c26167c3498edf0bae1f8c23e8de2839b393c122800b000a02ec01f80410e7a1ee40e6839a8ea316cc9b8439b8a52146c0058005008600fc25c41cd8bba16d4296838d0a460e6c2228e750ea212041a380e522f204040e281c313ae27a4515855507ba0ecc0f4876b0ebe074c0e68537026e293428089be8f731cf4122800b000a010401f80430042176c7468e0b1cc216cc9908f108e7b002c00280430e7a3e04122800b000a010401f80430042393c2da85db085a161c7088ffb24621d442d98e291d6a001c3ba93188ea309e4991473d8016001401f80431c1e1cf42f7c1970bde3b2a39ec00b000a010c01f8e0f048a109c01085db0b0e206426192311c4e0144003811f0ea109160378e4f183209142139295152a392a2f7c1870312373a2c2c1ff0082007a122ce4b1832393c0e181c9048a161401080271b7d16161228c190b0a17bc39e87b88bdf306412285850bde1cf673280431d8d17be122873d0bb6071c0e485ef233a3fec7788e910b521ca239ec5db009a01b4033873d1d211ee674880530bb611f439ecde7293e1f9a394c0530ff917be0378ef10b9a19bc74880531b3d16162ed85a7048a4c842d392b300f2161423e927f1de116160278de6848b30642ed8dd91b6e002c021803f0082) (q (ReplayFast.packedGroup 6 0x53ce281856ea9e30f341d2514987664522a77c5ff25c953b615e861329d7170431e54e98be240faa73c01b002e0442a72c61b0581538e2f6806f05111a5634a86b48d371a6c24d8312a953057ca54514f87be0efc8a754e199be0d6468652a18a264a82a12c3d72849537e24e869ca8f70f8c087947aa9bb14f4a6854db8dca0c441d25195a22a20ec8ca54d98e1e4f4aa6bc3a9298952ee31c8709297553563718545092611eaa69c3b51d8944b61dd912ca9a30d5c89c8e64a99f085c048828ca25b20fc423912d1db553360ff8201050d532e01b80daa993162c33154c787c20efc1fa54a18a7a5282990c15f264153161eb94b8a9871ea441d93e2a9831a4c36054bf8bba167aa5ec3e11b0952ee2a2943ea29345243d594b986b20fa2896c3bb225952d62e094b48a1b192428654b7a22a374aa5ac03b0451453e14a914f107e1dac8ca54b38ece20e48ac54b1a27a45349f154af8b6e181c2ca86b4a95b16ec16054ab8cd21bc2a54c55d234d5286a50913ca25b1d7c88c912d06464492a53c5df1e35453e1dd853d0ebe44648a7519587ba46528a7ca47229e1bc2a52c75f03a14bc602492f0a94716dc35a54a1906e1cc473252ef8a7a0eec9778a46a93f0b0c15f949d80824c5aa4cc01b0022036aa4bc041007e0d1a9b7d36f0f5152561ef8d84a923004c00580dca4cb086c932548b8aaa0f740f34dd387ba374aa44d3d500760d1a9b0c14b26c250aa8ded1bd1a1952161de91e8a9071c54a40c64320c551f6786859e9ab718a46ad47f1877644b43f88a46a8bb192407282e2a89f45c41715425a48a1c12a11c29b2859507e101820105c14fd622c9204a7bb50c41ee855522254f561a39387044d486e90d82aca79f08e417152498dce492232fc65f0cc2167a9e5c5b50c0e164c31f53bf8c9250c29d8d33f00d20b7a786c6e51e194ebe01f804106994cfe99f82e4a74f116c78847d9892612fc25d84f725291db63ec84c6833b1db43ac819ca747120422c93cea743266400f5361a70e4d841a35387868e17141a5512186921704890537f850e0a3402f9190a6e321143b78d9ca6df20ec3815275829e49d29b4c14706954d9e2318e28a6bf0f8488e510d87c244329aec5e70d814d5e3988844a6a70f848a152ef8ece4bba9a8c5270a3212e2809d0131e5e402c12d9024a27344e41f4534ba40e002c8f9534982e24aea9a0c5f90d0d4cfe330925505bd0cd61cc8335057d4cee9d183f09dd31b8c1e28ee9057e146c19f86fe8ed30f141978768a5a70f1410f92d2a66f1794331532d878a1abc31d86f8a6571c2439053218d6e469a98cd21125754c3e35e8d74a6030eec89652f9a80a18642cf52f38e1e02a27b2c6bd1a493d367a682551ec948be1dd922ea5df20e4379476985620e92031c1f100c64472375c7690dd54ba66bd826b1b154b962fd859ea5bb46d490382c2a5b30e6415e52d78e264152125c24b04c6095c7fa424b9e5a092c7955013a026096412b8f36a027404c1378f2ca5ab0f6c9f152d3806e0af2738c61b1ce129361108a4c84870b9412182dea593017c92a52c780be4b5295ec5510b614ae669585f11a2d4ade14a918b87c6462a76fc5471dbd4ad629c84670de14ace1cc834ea5630ebc37752af8d8e397a8c5c65d23154a8e2a286fea53f1c5c81652918722371a162c3c5058a0d1a947c21505814a3637f946d053a1862942c7170e4149d610d834ca4bf15141e4925ea4cb053c1a3525f8d621bfa92cc0430971495e02d80630369491e0d481f0a48b3b6c4235241840a3f9a8cad431232a374a19bc173066d42c623490b0a4774544523522fa2321d7c29e8a470de202ec30d9312a4571b9c14c83a4a44305c4951521982da4bda908c10b2421483627c84932441482e29e86f0a3e30434942512f838e0c3489751e18a7a0eec8f081d0821313840dd41038212040a8f1c21f029e0d328f0d15122493b2e0a983468a3f147c76551d986c630a28e9c069048146fe0a18155003d3aa63018ea8a37b0d9456651b9869a382c25e519d87a60f545da519782a60d328bfd47503e13e061cc838b073e3e028bac39907160d22081c103003d45ae09f801ea2cb2b346928167179d44d6187869ca2430d241a58045044d1d6e3ad87aea117188464850838a7214f45ba461988b218627f3c30d003d3f961708f1b05c93c468848f1123f13e068a0929f07493c861ea8bce9e3b0f4c65a4f1b80ca4952788c03f01b93c3618783a49e0b0e948a082990b3d3ba61e28ee89dff08841604ef980320602106d19904193bc630f90629ddb2a64897423d80be08f214fc295078a013489a82bc816b02d414f4ee9857e3b8e19783a49dbf05640f04ddd8a8e377276dc7b107d13b5e10a8a99068d3b2e14c86189d8f0d941f44e13878e384a762c61f28453afe14a87649d6b382c113803b08a50b161cc82c49d63195432c859e9d5b0f1c8844ea9813a3a9610a828c9d4315742404e9d852a0afa32bc6570cb6167a74ccdb727b93a5621c933e9d23094c7564e8d80a63b126e5c5d11b953a161d7947c9d03014c9694e7d84ea4c7273cc42b256d2f8e2158be28b630f6c9fa42118b620842204c027081139b6249944e9cd303e4a2f4007804a001a732c3b3275d39861e293d49c9700c49af4e3f84c24d2271cc02d257138d601a92f28257) (ReplayFast.packedGroup 6 0x48c4343552193a6281cad289fb2b4a0ba450f4a1dab02043c1b4943707d61c241de83e7021604140e286652b261a0cab09597152613b4a9082e914395586229956108261b9c30a8fe6ab2756040878369286e0f9c08581050cca1a1cac989c32b2d564e20b9562ab03043c2b187130d8e0f2492f86830c5e02d41bb885b2b0207ae0858105038a48447f3849703d6235a6f3c3b71bcd12562a2847b0832105c24a946f13860804ac955bf8e26413631c925e9e873d0c82652e9a5d209a41368ebaab7b46fc884559585a256527fec54d0ad5099e79a904b207a3ff41339070a6270f14083829526260afc02080daa3c70f1410f91e3066a0d1aaddc0bb2b730eb40e955b784060afaadac5a30c55559eab389deab671704322504da07a3cd48258439209956c61458687210e4642ad7c61b009956b62a685692b3f1fa43f591150ebe567aad5ca0d2b53120c50555a789da321aad2cdeb0ebe1d9c3f588390ada11cc2418a50ab47561c4f555a1ab0e2722acfcdd32af956762768b149f170a9c1528f8aa0e341c44fc50c1a1822782acdc483146d56662db85bb0691429e129826d214d565e79a904f2022014c16882532b2b17548e85593a07a3cd4827901120a2412c02984390b4a1ff2ac8c3690e254b9e8b686eea09b412c79a904d20223ff42d18dcb004e4b9aac7c3df22f10cd61e28334ab1b0044ac5c3c928da1bfa60cc54d18315626a6f859e8e83494c3a0802920611d06332868324a6413481884630b561d02ac3c3dd20dd5616aaa949aab07057c7715529867a54a2a79c85f06ca2122972c36d02a653ca93ac36d2aba086c93a828d0d661aac9725581843645e41445309892e4c22abed57d13c155760ff955caaff466c1a6557d939237ac4f54d7981be3cd481e8f77209610e46bc557b90aa0bac4285579a92e0382abbc4ed1a6535462768d50aaeb2f5cab6cb9b1bd62c02a94d19b2ad9235e18688d6982314d429b8b1e970f54a45c3952707b23042ab9c5910b3619129bac5c126e94c261869308a10f162c84355638bba494c30585910d6612f40ad9562aae30c340a3817f025d55be3559404aadb0cfc25f553f867a54faab5c6b3069155a629a85370a662de2ab3c9e105ea279a8f2c6ab23c9559629a853314ad558e0a3801eaac3114c2088644aa8f16e425b51c19526551a006c00d00160442254c4a923814da635593689e0b0f1478250bb837a06ec09f8184a16342c485d555f8136046a8b5c03f22d555761008284aab71d7c6f553a9878a4ea2094c12908f5556601c916b0149555e01c834ea0532f1c1b18b8a971b402c7979029203e00a47484b87970e2e32a94d06f2a5155561d683ab075e2cc2aa9c1ab034a46828c3c0610076028a771c54f230e079a19cc3391dc5542e705950b08a555460a7813f242141c624189fa9e8755447a1824f04ce3d227a1cf4304b641c2aa8d0891eba09348534a9389e213b4549554f8b9a17daaa6c39907160d3aaa5c5a51d29544e2cf941f2a254ace8fd82c1057e00fc9595549861a552226cc4d908f5552609f812eaa8f40f4827901105a228742418a1eaa8b45cc92755438a6a14cc5f755418a6a4ac2a90c4ed1415300ea908c02aa7f466c19f84bcaa6314d42998d3e9fcf45047f383a4a02f0b541679016aa3f1f1c2b54c039436547ca988c02a1530b5416790a8aa7b17d43704609842a1822a94d529171b2e345d682e9173554ee2a781e8aa73153c1ea8732aa6f0f54a9acda903d154ce1ec906ea18311cc4f747858baa1e1284cd09905a24302a98c2e913ed54be2728bd8aa5b035408e552b89ca2a92a94d527170f54a45c482eb170d54a617782f51729549e2a783d528c554963e3856caa43548450182f513e5548e1d583af14293be60098ef8aa430bac17789f0aa3f0ba4504551b81fe51aaa82c4810a5e125432f54f5812e046a9edc2c3008a4f6aa72c3750151422e695908b29ca4f4c1788cb4a9cb422c69582f718e9422e8458c28a573151438086faa4170eec3af9119148e482c05d94e4a117422c66f51658b62453476250918a8e385a845c0a906de28eca8e8d2b2122070c1e083f527360e4c1cb908b0a923804a0793d10b7a53d43208cb502fe4594309864f1fc1422e8458cb501aa193c16182bd20ce184c10c863ca1235474a82836f16b62f3c56683b307ba547c080951b07be4dc469283530eba1d8441d91950e5a50c414786490f420b8c1388279082e345c95c84f321220c6c370551f8aaa32d42d8883f0ebe546aa8ec56107c23592a8dcb5b159a347c29d8e64aa33453437855178eba39928abc5b522ad54562e286b49cdb151c7365513a9ce167a115c5c1045554467098372aa1f035c0a481d8aa1b06940f8550b8076027a00ac019002a0442a84c287050a02743025507821a0b8aa82c1bf03822c229d3d3a7240945fe2af917eaa0751947504dd98a8e0f2c06b8dd8a9eb16f4a7a4ba3a2f62e8aa0cd0092716506437c4f719ee2487c7fb54f78c4253daa80c55d1be953fe1d786f0a9fb118c6a64499893214baa7dc54724094d269089349003d1a5e2f38696a9f30b8c13c868aa82b0dbca0a54f78d4a1bb2379c3b50de54dfe2c585c126fd53d690284590c814dc61ee937127c5422e32190631ab7356c6ae8c9d0c46358a6adcd5b0c3e422a6adcd5b1935))))) (q (q (q (ReplayFast.packedGroup 6 0x235e6f58a368b0711cc5044021847e48c42c194070041147eaae860a8043160c11f80b5088a48c4945868309c2051c2b185071c26497c46b8713077a0fbca42956910b627948fd917907a2147c8378f33201e40847ed80211d19160e11f80b5088a177494592a10d0613842b18e1324be1c4c1b49529289e48cc78d95208a3f3a842109102847f02d42c1851f1d2a52147a186810cb23a9411f8933224656227a1c51f2246147c2c18e951e863a948534f438b060f1428f8e9507de0e4c1c883e7028e19943419599057e177410a860b082e106c85d90509e6b1a1c31c8712902b148429584808a3f160c2b18f35102a197428f80b51d2a0da48b8958912673e648088f4912653cd61b595be9d2b160c6bcc5632b7d205628f85830cca158c34386390e260f9c1b488148a3f02d42b186810d0617749508d790a3e0dac1b68713246654fa28fc583078a1a0c8908681016a19942b1851f0e260f9c1b490508a3f1a0495085dd0d063d7428f958a9af3160c1e28683224202d434092a10cca158c2fe860325f21664ac5871307ce20561b590508b0735e489185828e8301ac21246538bd6167a2c1cd790cca0c542b185830cfe1a0492f8713077a0fbc32991c11e6a40f482584391469194eac7828b1e85160e05a8d791c26160c8e081471e6a408c81e8653209610e44f489bf0da2063c9134653816a199434185dd251a0f9ca4291792b2d160e20b89c3084e199479a8f99204640f4827804f0e82412c13785cd01be3ddc9a38e950e6a160c40a86528e83109c3018740a7033a84212528da542158c38983c91f32408c82782d529e64a344db8365143541c622d8ea09af3199418a8d7906d60da49c0867f0d0219749f58f43238241c27a1c4170836542c4e18f42a70335e41b58369214f0f9c3329051a2e2564a6bcc147016a158c389925f0d621514341867f1c2641449c08d790a3a15749f78adea0a3384c06f8a1d082e429c123836d1386544c81e904b209e3cd48288f77009e552a853d44f180541c6825903d1e6a09b48384147828e158405a8563214d4be62cf829925f1429e826959a9ebb18e41e285dd0902448428b84592b153d268538f5d04aa3d220a3c0b50ac6051c33f925f0ac2566a0a3c0b50ac24d7c05a85612b3e051c2b1871324be1ac42a2868309021494ad095a302a655fc25f55a38ac2141c26a81eeab43158424085250a8a54a48bd91790512300aacfc0b50ac2051c9c085632b374d7c3895381a4be1ac42a2867f090214949c0959a828f02d42b18146ab37149428b84ba828f15849af85610e26497c35885450cfe120429284170836051c25d843f097d051e0a9814703024aeaab7c3b703a154fe1e486feaa3f547c4224b41968215aa9eac54d27f94d2e1c8838706914c4e00c800f01b902d623e80b4a56711a47ba52578cfe099a8f2d43113c944860ff95b69e370f149594b718a921bfa095c5630e2504361eb91b0816b04ac2b1810d209a1c4c8a380b488971a1c26082be816b043409580b50d063a94a1b901313e902d608680b50256112a24acb71195e54cc5e4444b8ac641343898e1326964bb20f5c5350a6630fa086ce1301be07ac08680b5025603942b18005143a521438986c72b5a497c2708683092907ae05a844b03d60034095866523ca0f9c1de870907de0e4492b93d52242054c2588f1aa4af0a2c03295b0a3cb384c05a844b143a186c02681eb025603942b187130d8e56b4270849488971a1c0f5c68324be384c05a80e50896158c341925f0e260f9c70980b502560394891956f0c0647040f5510d8a6a14dc4ee4b718a6a14dc5b841eba3f6567c2b6410f8776321205ac12b221a043c09585630e261b1c1e4925f0d62413431780b5021e216c601835103d51256358904d24be384c891849523ca35e276fc3c71dbd099e92f8712825704ac709925706d60da41f58709077a0f9c072931304ce1384ab49513ab0e2792133c6870c360134acd86310c6e544ca9f8267152645c48e3551380ce10648da8f0d2a25566e34386651e37421c78d9593ab2e56264e19581882e4702989d25706d20dac38483bd07ce04ac70986832b02384c989806725b95606072956f0897138406f95692b42281cad195a5018a112c7bc8f7508c63dcaab7d56f238247ec81e51c189da4702ab7c6650bf23c6cacb841713854abe24b88d6a4af158c0958e1301ca4abc389925f0d6215148268683143a56b427091e502a6495c25d81b50926125c0c251e589c2186c02684ed092a470627889be943b14dc29989d88257158c087812b06d60db4389904d180504ae2b08563143a413438983eb03e24704ac4812b2b89467e18791e4825718dc1e2810b09ee06048cf812b003a1064ac0956eab1347042b18a1d209a564c38951fbab3628d28e0c5610ac62874826871307d607c41b48e1323f61a0cac4953f021e50dc8e391c0ab1318dc1e2810b0832105cac08181233e04ac00e956faade0d3a8fdc10b020a1a1cab183c5038a17e42fe9581058247ec15f803f07320e849d486ab1e0956061e28105038a07fc10f832f067e51d4908922b0d86562250ec5610ac656041de870907d60da40f88a1d2b82570cae2c4d50a0d570e2b081f10216071427b8181233e04ac007847728520d3c35984a90dce1912ae0ca1d2b02564e2b083eb03e2) (ReplayFast.packedGroup 6 0x3b849c3c6d11d654db69b6827d1c761b4472d536d8502393275cc6d10d9e3ae29b4c6e70dca07fc2e3859e9e3f171425b47fb8ff63a2c75985d1255619e475b47fb8dce14ac37283a30a4214640ff87fb0d2e167c2f18f1f0da23b8278fd27f0da23c7a3fdc5c10b8a1fec2e886d71d4d1fee3fd93478dae3c6299dc6c91d814c362d385a51db9420e1e19082a613017c13b80a2a51b0a9c8e2424580ae09541678244a0a3170c8285275890e187c0954a55a4ea296c3148a54a4eb188c3108a56a4af0f040ec45d98bb2179414442458ba209127c9c3d70a6a3e4a914c64f2361489e1dc8621025548662ad83e103e1103601485ab081920be2d9882ea3cb0cfca4e51a580ba00e48d251af804646ba710c0271c41472602991af84a601e2805c469005e48a43f24ff79fee402c1268f2e842700d4109517faa3e4ff289cc54f0ad646b4381511b8782077a888ca4f090629521f8c3bd26960fc25a0c54d168120be417840ea21b12245255103877e4cea85dc623181942a6278856ca14f0f848bf50838e161bea828c53f09ea446a827c53d0ace45b48925011a496079a7dac3c30e160fd27ccc36b25e53e4e1d78dbb18321fac3fa91190f624ac47a1c6cd07d1209641292b09e771f1c79d4f2d9e5a0fa279dc4ed0ad93cb6a9287ae9e0b17ec3434d9d8ada11b4a624d8f87ba4f8a6c4c3a9297130462a584e50ad12f8e1d981d09037019440d4a9587b63062549c25517c5043e1d6810e8283050490c46198a6a420a108c0310421185e1d994788bfb041ca1144958622537a1c6c39f009a186c1c682c288ff009c7fd447987ba363a159d41f152909061e293d6825714d46c440219c2609046bc8021095204aa11fc3ad047d04ae2b182410e2604ac0a3c68324bd04ae12080210ac6046c08083e50e2603d408e812b0d0e196432a861708fe0382095c2410256051c1bb80210ac6046c08083e50e260f24363811d0c3618bc31a8f93009a3c348a083390b3e17ac1444241825600841de951d06d20fac08e811b01f6090423c82b30256051c01086810d06448424a85f90bfa186415f8399073e0e849f98f05093a105cab84495a24213849868adf092a163c2c585b70aba1b049f993a909364db2159c02102360404a1b80fb023a04ac0a38c11152611f420c88ed0d0e4fcc15994051ad3071ca6d4619855e367430c86e50b3d12562dd930c88f31c24010812b023a0904ab4836902360404a1b80e507d654741f381470cca11e4ac38a7f18221a04acb8d69088a12526cec32f055e16141d24d6980e63ccc79d8f2d09060b445d84c11a38e35a415783391ade09b47264241804204ac08d80e506d254743848d9d1822090423c4d9d9b3a090609583690042090408d80f501f6051c7a184171f313d0e27095629b3b008408d810101ca547438495692b0e2e641748baa848304ac1b4802102360404a1b80f501f6039408e83eb2a3a1c241de8147048211f434342418c3635ac02691c7182211e42709561152504ae0108f432a5a3d0c8268241025512a607f811a84833d0c01084a90d020f1433f91210caa196432e8147023a479c06680d32a3a3a941e28241202636747da8a9327e6490420893690b3d36767528241202655a408d80e508f112a60108f432a5a3d0c82685630e2600847a18d9d020203ec80884a90bf646443d344a980423d0c1e290110d0644845268d9d01f612a41f78391261a17e41e293f326d24be2808c0211b3a0404072951d1e860f140a386871d4a55a425482b907de4d2ca1b839120260d1c25a84791f6b13842298a92949b16dc5264dd787a6375a7d2c54d235e15a23a0c4d50e813d0e010811d023603d47a18e1324be1bd49d780e09e873d0c0954f9989ca13c45654f7789e254aa7a1c0211b3a03d41de84a907de0e447a14f5da1523e941688fb49e930ee43774f439c2655e223cc54d17160f74a314267876e074a0a3c563028e19fc23c836b04cd146e1e883a488f311e489144a9823a008223cc1470d02367423c836d26d60a2a23cc1470ac611e41b5925688ff0f2400880432b1a0104a36851b0b9251f223ccd9d028e11fc23c867f0ac63d0c13383c522860e5c1ca839102a612a27a1c1471b3a008407a867f0ac6099c1de9143023a0e449b095789e3711cc593410f876e043a6cec11b00412e36009800b01c1176e6f58c6c847f44e40e941478ac6051c389823f00420474a25811b015e054c358904d0bb612f25c3c13f2611112e41d92d4847f008408d810101fe039408e80af0ac6051c389944b09c2497c82686830c5e038402092751b26471c5c385370a662c5a0a3c36b2246384c010811d023602bc1de836b07de0e44a4b80e10e1255a427080fb01ca0f441c9951d030e054c2819387068e105415c8215089641bc5c58b8d04d2094479640219c260084324823f09c2051c2b192570e1244342a685690fd220ec8f24d9ba2a211ca4fac6f1106e1f1c6dd476987aa367205acdcf148e0e648884021804208fc27081470ac63d0c78d8021047e13840a380b506d20fac3438815289e364c709876892670c3c6cd47698c36013449989f50ed2471a78dc021047e13840a385631e363d0e38986870c72384c499ca1d13ca24cc2a794669e3700841de83ef2b1e404c14589f4895312a41a54e9587aa4722499ca0713a6)) (q (ReplayFast.packedGroup 6 0x20a416482271be619e402780790e6e1ce48b987951c4e472c1808f031c2a0f9c75e81af06ed108e1d194671e1e4cc439e83a1072e192433684231d3e364c113868705ca04044ff442387463b54a338f0f0b4e027c11a872887470e8ca33809f266208d439e86e503fe35ac2e08eb92472501432985e3084611946e08dc91b5e169c394442383fe1704a33862d1da10e8e39e83a1072e07fc1d18ed5084617043248653044e0b8474782d118290e8ea33809f046a1b940ff802907463c3c2e08eb92472501432985cb0bc63a6c78982d1264d0e8e04f802900de519c99883a308a608d42d391bb0f6a45cc3fb8803044e199c75c86690cca553a333c227013e199ca5f8e9e8ccf07fc32985c526a10e8e11a873d1866089ea33809f0dca07fc13682531e1e3a6c75c92390bd6501204fd46726621cf40ff809f044e0e8c6c68d7f1ad6170475c86691ace194c33285cd0cce35da334d3310e7a1b9c37281ff1ad6170475c86530b3e19942e585e31b923a8c333c2551cf1108e37386e503fe3b5476c85c10803178c2cf43a383fe3b0420086e503fe108c1d186d50d9e3c647918eb92472179ca0243a38dce14ac1d185210a3207fc7818f090b821b2434b8f0a88034cc411a84470802119468944018e7a39446b58da6844f027c99882350e7a1b9c1d086e5072e146429381ff1e1e3b446c58d6b0b823704329859f08ca3a6c2f18f1305c20b446638c15088e094475d94df096d027e04f82271c9a390439e9171080110be0d880a48803395499884631c6e07fc37286e70bc6167c2e282350e7a1464293840104b210bc619440183fe1b9437385e30b3e1714030803b0e7a35c422380a5036238ea113c09f0dce1b940ff8d8b1b22178c2cf85c52619027e998809f1afe118c6c586690c92186c39e83a1072e4fac3438ccf187a204417092e900ce464ca6f84011b31027e99886690c92186c11a873d071e14640ff803b00c23ad42d186870cce118c8058d4d088e204404f82271b7a171436a8dcc902330f432483a1072e0b946c98ccf05aa377a333c5a300c219a432483a1071e0e5c28c8667013e0b946f28d93048a3a3a04fc113015e47cc04f801f027a4422333c61b07420e3c1618db508ce0aa4649442f888e12da113c1ff0c5a00ec39e8227054214840ff85190dce14ac1d186970b4601849988463085e20443dd881724de374401986cf0cce3684223926a9d6b4cc4334861b1da2118c32482350a32149c3438d4d088e3c7c11a8d4d0c921cf41cb81ff0ca63ad474d915505a2333aa03c2d10f794fae16482d11b2635da9d7c7b723914c9e1298053264d4d4678c86c926ca41829a3c2551c6d3b0676a85c10c5b18b47605331a8ce3bac77394671dd61b9c29583a30a4214640ff85c50d2e537c9f552398dce1b8cad94ee79dee3b3636486d51df64d947734ddf9be209546ef4eb98dce1b8ca754c278d7a309a017c02f280d35c628c8527096d17a637285e88efb011499846678d92108c784407f84ae01fa211c73d26aa4d4211ac427046a199c21194790e7a00ec03080a51ae24cec0d89297275d199e11a94670cce3b44a3381ff0b8e194c74d873d1c16094ca3e4667846a10e421d86670efa1b443648eb929be3bda3bec52103fe1464373852b0746171c34b8efa8ccf1b94766862d0efa3b82316c6d10d923acca6f8edc885f1844333862c884707fc11a8d7f0b8e148428c86e70a560e8c34b8d9928ce362c6c184351b0e12b4200c6c91b2908d637386e503fe08d42cf8423046a51e4215842f0866109c6c181ff0e7a0e841ce85270076461c1138ee7247249ac097801f27e64fc211ad479085610cc20084270e7a17146c1933b1dee00ec03080a503621b5c75b41f983f21a3c2c4878904691cf639e827104ea07fc32985c51c9a395c36b8e3aa49f00a493746538dce1b943294ebda68e3af28e7d173249d3a9e8e78e9729be3a9c9b286c91d554d96372877ca39f1b9c29583a30a4214640ff86cf1d561a5c2e291cea6bb1b2475351cf8daa3a9a39ece3726ba1cf4a4e91cf261b365436a8d870dca1b246cc877d8bce1df28e7d4df286d1cf6a6d87f710021e1c39d949d0ba250dc12386e50dc61cf498694b90b8e1b9c29583a30a4214640ff91cf0b4a3c2434b86cf1e454c36a6f930d2a3d493e2d3924e8e7b536c3fb88010f0e1ceca4e85d1286e091c0ff94df0e7a171c8e780530b461694a858f19087246bc21f92951b99473e8e7843926c9473e373852b0746148428c8ef70d2e473aa8fd51f087210cc764551f8ba217dca8f86791d91547e029802900f11cf6a1b94df29b61e048b9949d261a1cf4927c433249d1cf676e86c90e7a3b82a8ace0f247a544e779847d1bd1542e2d28ef6a9e74724aa28736a9bf1b9437194b8a4fb17dc93e91c8a9b7527412394bf8ba2014c11954b9867e5452a4ed43704fe3932a4bc66b104151f69b485e31e260a8402988210ce23baaa1bd43728f33934a33c1ff28cd5146a288d06a8cf16eca31c6e70dca52faa1bd35d0bda0a2a760c6e70a560e8c29085190d2e3b8275cc6c91d7212b47605423804601e2a03c46908154fbe35e8cb2a6db0e3c1cb86e307de1c429aec6e526ba4db299dd3ef1d9a10ac7734ec3a6763b0c36b8f22a6771b4499d53ef885e10d476453eb9df64f5e3688eb6a75f) (q (ReplayFast.packedGroup 6 0xa9c74185e91cc51c7677d85e91d251a5e215933b26ca3bea234c69f013e0e841c782bf03ee0d4c29083971ce63bac15384630cee321c64984290d0e1b84324847d1046447441d9431173d058e2d5809f07420e3c15f867502c610ac99d84331ff64f746c1803504c21f7403081b10ee61ddc3fb880f0d2e11a46dc9201006e37a40528e2b04ee3a4a34bd3dd180e496c13b95131c563a4a0b1c6750b56027c2c48ffb08c6058c123826d04aa35cc34b8e6282c7058c2fb45898cea16ac01a82a725f908d604f8eef1cee3c3c33c85b304c210ac11a85cf0ba241842f48e9e8aef16cc11ad2ab03f315dc40141f79cbe027c37383a10dca0e3c0fc82010bbe09e42cf860d1afa48cc2dc8681057e08d440d81f71c82394404f8e33054e3014643825f08c611a46c192011b7107de032809f03ee39ac76a82a70b12027c735852b0a4235fc12f940d13e107de37286e70402167c2d085e90f123bbc77b8efb0d1e3bcc04f8ffb03ee0fec30885d30e3a202c3b987e51d4636e412f92011b051e2621680651ade162628c852724d212fa25bc2a91b5508d672f81f904f21834340881483f3397c37383a1072e07e42ee847d0d0224ba0fcc5dd0a32149c0fc84b703f2027c37383a1071e0e5c371828320e60b8415f82351b223c1c7798f17245a10dc33b8905181e322a11ac09f0f1216247378e971b0e08d47814789813e3fec7498eef054e0b4433587888b13027c33885891aee35cc6c682d1054e1e2662c88f7181d1626123809f086e162474f8e7705a2175402993251c411626338858928c616e42ff94fd1db1162604f8905124a0a9c1688e6283f30e841cb936503f20b847118e370f12162472d4789a462387a2c4c1f71caa175c02c824704661e24168891f123a518c35c85a10bfe16243258cb69c47027c73d8ffb1cc60b44338891d196e303e2ff946283f34d941cb92310bba027c1d0838f24a635f4919860b1fca0afc2d08c0f1cf6398c73b8e831c4639ac73f82d10baa184402c83fb03f1303e6078e931d3e3a3c153846318e1303e1248c0f18020b449164ed9813e3a3c76a8d7f1cd63b6411ac2a7046948b604f8e7b054e3c5a839c5b50d0618f27ecc2d118b112de9299233096d1da61ab87689f7b124c27a84b69f1f078425c84bb00864a72797c39907160d1a723c261054a391a60dc0d120e52a467ec8f2f03123ef2546cc1b15220d645464c1b86be0d9460d45858b0a00127c4c00f24593e1e7c795191f12118c7c3551988ce11a48654f8fa1c23e3c23290d69b3b0ea46ce550b89ca30629c7c295271d53ce1b99020a9d713c4a6fc36508db14dc6dd846d2985400e80187eaa9b70ea41ab83e8a71f0f8c9c754c9aa4e0b547d24ed189123b442d854c58abe389aa61c3ad1b9952fe3f4856ca97315342d8549d89e23c2a914c3db245145561ef9154a92f0efc8a2548781aa0af2a3ec54d286d51e61af86e0a1371af489c482b9056097413082492135413e352904ea8cf0404171543789e215a29f5d43b01c14f7604f82a71ff54c9e1d09326a75f453423953ab8e1a209a9bbc365047d3c2e7858616845308a415f439b854e0e6a9b4c0e527b9389e07e8e26a6b75464a18535188ca118c7bc53319c0212c4a2452b3a05e4acc8205327813e0afa974c3dd1f494a3604c811aa4fb038408c526b8e1e4e6a927c3b70552074a88bc3c107dd44461d78ec48ed31da488b949aa21b4444243910ca47711b41f45239aab61faa8e6d3ab0fd51be61e686390df146ee0e8875f0f5637328d7c5ed0dc10cae1ac86a5075e4564195883906fe3b6a8d6c64520bd464e352905ea2a34534a18514b8c723a72895d12b2935402e1eb900aa1070f3c0f0502381aa3b7a805c3a9298653127fbc6bd22961c0a7a2d07704a63d12791c36b01513c7e04c81bc95332a647304f0ba2de15b2784c3db1f49092e1258ff69da346b42b34ec1850208a271fc09f1cee3c3c78b8e3f1b893af61f0935a9d770efc9d242fd854a0bf49bb4eb987be473275ac5ad25193a9e15292ee9d470a9c11742fda90e0bf2417c035105d389e1f1911c9c2b0d64a4d4db59b6a4c026cdcd9b1bd537960fd81fd0f31377e397867a9ba30ef41fa4dcd87ae0fa26e5c467206936f61dd875f22324ad45234db5a2a236ca6d7c69f026247826d3c0bb1b4348ec6d94d998b4e10cca794d718cde20826b5c58b0b2619026a9c05f24d12e4e0288b92982b16a42fb4b93804e063c131807a9053014c8d787b7005d20461e0939a8ff70ee431085350de11ed61e08ddc8f2f11943cb473d8d0e0b04645402f8b5600ba394c5f50be22e4a367d04b04d6408a34bc05f0ce717ac92a466981520fbc1e1870e8ccf184ca64863c8be717cc62285f1186917ce2f985f51aa518b62a090828b8b0eec89d8db28847158c38743a38886466a11ac05304a6525a04fc235013e10649b44235a336027e04f873d22e1089e2788f92813f089ca33809f266208d41d186730b46108c747824500a637943fe847d1db1108e9988227046a027ca3383a30ce6493c8b988031b9609b475387fa87473b4474d80290b56118c9d7840a844f519c04f9331046a0e8c76a8f0f0052169c1138e9f04b7096c2e8867924f9089e1d181ff0dca1b9c2118f170bc6167c2e28f19013e3b5401494671e1e4cc411a873d1b26) (ReplayFast.packedGroup 6 0x93c9b2837b095a15dc77d842b1dc115de2bb842b27ad15de256938686f74d9476142658a6a153460c856906f64b9a127c265071e17b4001809f050e000c1c78265049e308a28cc53513e9099672f8003071e099428f444d889a00f48d0426584ca01b41cb917122f217b42c482010ca615dc2df809f07421464293828d05ca040493084be8b13080432985bd04ca15de343936c84cb45e432e936c849f027c132824f1ccd099604f826504b2398a28fc38f0006392436d8e3a849f09941278e8a873b0e7428f8c630c3e31a228fc6290c4233e21ceccfb18d6188c682438f9c9a000c72f809f0dce0e84372838f0dc6168c1ce94a30a3e4db434182bf0bc2173c2e485890aee12bc2f48ffb1d6e0c8477b45e98bd21a5c2168eb306423b7234bc6e31872301435282a71e3117a604f8e6b1cee10b42318c328b13027c1d0838f057e30745ff8589085a17a415392531cd517a69298ed48bc35574a7745c98b9e027c6bd8d730b92241c6ca45cf813e173c6bd825d1ae5173e04f825f04d2399a28fc0030a4e1b8c372839d29461464aa3851e873b0e3c1ce95990a3f518c2cb851e8b47393472f8003072e0e3c1f786e30e26489495f4577813e15dc7338e7f064638222bbce1906420c9c706452b8b6a0b72234c5df04f64b2216ec6830c7d07e671c87b72845058e0298e208007058c16e803d23aa000a0fbc53d047d000e0b182dd007a173c0fb800304ee354c05281b10b4507de01e8521072e54346b280a080070e841cb800305c211f416f400383ee058c16e852b0b5a173c2bb803d03f21b9c2348815000619242f185a90cc619942f082a71be6091474f45e18b522e74a1888450ede374c1228e3688d31b8c23e84690d0e12dc71f8c8b190e187c64645cf80c20b722d6c26104923a6a2bbc2dd00c207dc0b1857705b9168e28c8527259515de01e81f90dca148429385a3260e02940d88e4d0b5a173c2bb88152552207426f45cf9d2610d474b45ad8a42149c94984df103d168e29581f907420e5c12382770b463bac7878e9b054e19dc001847d0d0e3c4c1708fd880073bac78786770b5a0a9c74d8df1059e015c17f87930f2246643a180032389168e13b85a31d2610d474b9365095a4d7475545a38a5609dc123803d03f21b9c1d083970aee0b7c40a85e30cc619942d185cf059e37a421a8ded26ca12b46ff86c91bf5173e37386e511ee167c2e185cf1bd237ec21a8ded26ca1b246ff45cfa4da383a2d1c2a71ca115de1d0839708fa1a1c17084690aee19e433a8eee88d314841cb811308d115de25b8c9318b20b4478b8ef308ce372216ec16303ee397c04f82dd0aee17242d18e73054e3c3a2e4c09f1ae60a9c6c645a39cbe07dc0b182dd0aee39442c4843904da19e404f85a3054e17241448e63186e0914343847d1bb5172604f82010ca6170c73f86c90bd23a0a2c4d3dd1ddd15de04f85890b923fec6c18261004e15dc3ee45c98b120b740fc8d6f0cf210e46458a0b23ae1a1a2c4c58905ba027c7398eeb1e1e362c33b85ad04be009c8e287770ef61e5439d830305fe0f9c02181f9071e10542c885c91be2019c0578ddd01c1172604f8e73004e097c02782cf00f23a6c21b881f1e0213d4363458985ba07e425b85891dd63c3c6e0867708ce324c5068ed30d0d162616e84b703f2027c2c485cf04c217246c68d6708ce178460389090b86194c14445c98cf210e42e445e18cf212dc04f85c908724c322e7c09f1cee35cc6d584670872321a25bc09f0b9e12dc73b45cf854e0a946e245c98e7a3b4c5054589813e3fec6c18db904c2283c2bbc7730fee162474982010ca6170c2bb458980a6545216ec1f90dce1b8c2df864483f3027c1d0838f057a4a54993416383ee39340b18e5f03f2027c7fd826105ba3bcc2c486e70dc63b3477b85bd0c891626337809f1ff60984764803507420e3c15082bd0fba1ddc8cc8795100649fc2198d830b923a4c16882fe85bb3b24371867f05ba360c2c482a10c85162633f809f1ff600d437386e30fba1dcc333863d0fee0b242de87bd0aef3bdc364871c85bb0b7437386e30aee164431e42dd813e0e841c786e3195107e60b18e5f013e0e841c786e30cf2390421581f905ba19fc4c98ca90aef01841d083970b1215dc16f85eb04ee49522bbc037073a149c08980af2aa6028216ece550a561734215867904c215da0fcce5f03ee058c720842b0dca173c16e81f91b221f9c98641f9813e35cc13085a703f10b760b18e4105ba14ae04f8e3285bb397c0fb85cf085619e437385e1149e14ac99b82dd023514ae100852b0a42120432980e501fe16f45f28e570d9235d22f0c26d0856169c33f8e5503f307e493f45cf813e0a2471b842b0b4e19e404f83a1072e095461b867f05c2304c1688e7b1b2200d412d45c9806e0e74293820104ee354c02f9309260e04bc9f945898dc6199a234c0a12a1a481a11ac27705bd058e72081f7013e08d40b185c908d2173c77385cf0cea027c37386e508c610ac6a68589131a1a1c73f859f0bc21b2474145cf813e0e841c782bf0dce1b947398eeb054e118c33b8c93121210043434469813e0e841c782bf0dce1b942e5859f08d239cc77582a708c62422234c2010b9e174434b8e9308c626320b1c1f7046a027c1d0838f057e11a40b185cf0ba21a5c38e8463190e)))) (q (q (ReplayFast.packedGroup 6 0x528c2f6801103fe006c301883d127e22a445f88b31ace13b429a88a11e92036441980970e5a51e4438493f8a7a26b44a3893f09da1534154856922de291a4d6c01103fe006c48a8c0701b232a44504915802200740ae81ff1ade220a484c94b118623d4484883d135215346f1886d012e225a484c9ad0c462682450c2a9054e3e0a125c2b30496324c05483c1077a242448a88a09adf04dc6b748a18b2208042ce81ff0d6a22844738d73854e424a48ac20103fe245448382a71e8e094c83c49098b22004400e859d03fe13748f586b5121224541539008921307fc84989091fa535be1538fb89927092c1fa4909854e2422125c2b30406081412583a504960fbc0ff82012926070c2c88011003a167471882a711ce443c26e91eb122a1ad44848fc684970fb464981ff0402092a649c3ed2aba23d4473862911e123ee05d88370e62074a450cc931e89212607e82de8567013415991408a5708040ff852a8de710ac8af452ba11a095483b42b3877a14ac12385970b22080410181ff238e181c37988fb0566400433e82e905c22462159c8fb03fe08048e380110406007412482a505d240547b789190cfa0aca379c1ff0402471c12385970b22080c2ce86b50c0e1bcc35289150412400433e82e905c224d2379c20103fe406412490048a570f041de85910b3a07fc379852b113e23ac47a88e70d6a1a94450452b87820ef42c88011003a167429583ed23d6212435a8d7e8a57166c1008011040616740ff801b299a02a46b794a30a56036408990272002405482f82df1f360c84167891890930f041de8011003a0fb48f58849129623ec6d081ff2ae61f9a450cea7200921262c8859d0d6a07fc79e46f387820ef41f385910402004400e859d03fe1bcc47d88e711420a1414484dd23d61ad46b988768de70f041de83e70b220804008801d0b3a07fc3798285051213741f691eb0d6a35fc6bd8d7710ae35cc4244d7f83fe3cf44544d7b87ce368444b8d73129535de05d811c9ae7166c2c8820103fe3c9c09b8fbb1f86014c31f867d0cca56547e246f387820ef444f88eb11ea14f46b9876710721a943794d739bd623c226ec20103fe13726b7c59b015214ac2ce81ff1ef2409c80087e7294623ec190905e9acf1a944614d65840608141df91212b5e0e92682c9490d4a26b2654c86d0d4a215a649c25f04923d2a635c59b0b220f2c609c63d2241303e46186211141301e04b955c94ab15449fe920b107d06762a981670339293e1d994d093eb070c37183cf2281264e4a586211291263680b8fa0922b23ec3528914923f21fc3528896921323ec43b81371141241e47586a511e9206e44a8621112d1f9e15482a520011f9644b894b06ae26223c4c6b126151da652a8a0d1426187c50a469785ca4ca416f410385ca507c08140db8026002c06d441b87c23ed20efcda903cd075e0eb890703ae1e2420d81d703bd106e3f38d0f083632dc1e994db0f5644641e783cb1a5e31dc2398d20883728f43f38d0f22f604045e883d508360e1c1c583c719c21da434b9195012e1ea4484476983ae1da43c4d455159d106e20d87e50ed3206c695917b17a21f9c6878c2b123e33841aa83a929361ebc3e387691a4e1e24277892f882e34623c4c81b1a5645ec5e8854f0f1215a248fc1d71dbd106e0eb841b120f3b7c670441b947a04043f38d0f22f62f441ea841b03ae206c69587e71a1e1a5c037809b012e346456784ef06ae536c39e87af02621f1c0f085311b751a5e0eb81148837075c3f38d0f07560ea463b916119c10c8e07f92ba856b0f8c07e81ec83af075c5e886970fce343c1758a3d01aa31da0ebca3d0fce343c06a8c7705d6206c3f381d70a9234bc6908a3d01aa31dc32186290e2a418a0ebc41b078e33841e58c77079e34bc0eb87e71a1e206c69583d51a42190c3148fc31d0a0c8c18f905f056a400220dccb7120e28f463b881b1a5634840659109123e120c68c896b0836461248fc81b1a56348429980cb0fce343c884854f07aa25ac2b59539021a1fd407282f50c921ec41718c2b046e306cade813d19c22426a6d8ace920f385c51e481ba8421f9c68784f51a4e384c8058ce08fcf50ec2a38acf0fce2f441e0896b22ce4424098881b1a5628f40658d210a66241c65b83d909e23b8c9d684212309241e8f4835309e214cc51e854f0ad21fa43f691150eb2067c0378dd301ca046a482c4e702ce20c61ee8ee290372b3c3f38bd126e24894693481585aa46c2405c7e9286d1e461e0854326f21e4488447e787c20f044b585618ac2018e88e80631bb91f960ee8ace8f7b139c6d247b78a6e36ea3c8d2190bc2370a3c4c5331a411dfe1eb94da820f0a54067810728591d6e1d691ba8e7b067c3ad83e88e3b445488246e587525372363c55b1062447c0f84697a2f632da0cec3d5033a079a15bc3d718310ac63528359104907e621681f88467009c12680531d1208ca049c2b1056e0e92044c0930112007a329c253247917a6014842d00a61dfa2f0c0af007e447a2e7d11d0b930e1c8fc45a38d621f6492f458980ae48f2200c7e70c261a9c32243439c1e477c9b940758c261002011c04f004601d2185c12106161d4c0b542b580820ad41a194568aef10b49b3451f807a110c20a438f80763b021bdcef526b1093e383933127c9000e001838f0a3e) (ReplayFast.packedGroup 6 0x94412e9121105625ac3419078912b2434a4d42e18402080c17082df0c924da21f5cdd51ba503262cd8591182500b601680c923890d26468953b12cd05ee45983eb10b605ec3768895114a0d240e583d1070e080c0ff82dd057a02ec4778d7a914b166c2cb885b0dda198c1f582011246295480b80ff1f39225642d86ed07d6229444a88b0914b216c37688c7114a0bcc46048c790b61bb41f58895a7a20b721a4c34911d91f9e80b8c92872b02ec6bb434986a635ca0bdcd6f11660f441c383eb10b6166c2cb8201040608140ff8349059205ec474866327a20af480b80bb072a23bc17983531182267460382410a7622545278948872b261446a8555222650ca1a4c3eb12a235bc1c383eb10b6166c2c883490a9251249e886410dfe516c38b43499ade22cc1e883eb10b6080c10287e706a60d2416e88e9114a249c60382410a7621f4527891886930d4c6b788b3070e0fac42d820503fe231c89086f5069223b46038394918f0404008801b24f91f9e1e8838707d6166c2c88201040607fc45583ad07d21ea488a883b11e602ec15e864105ba1f9c45088c691e70f446bb895a91df0bcc4608d77133923a647788f305e623a26bdc9271aef14ec11f4d6f90b60fac4598d6f1ae635dc39083729aef22cc42d8187040207fc80e90091ade025c7a080271d22475c8334d6f8b2e1644479860720ba19e48244d658492098485548b383fe080412388b3238d0fae2cb8591040207fc6b78d77048e181c6b283eb105535963718d649aef1b8c6b28d6f10b60fac4768d738b2e1644a66955d013618126b2cd65000935be4b593b50b36165c33190670c9e24726b3c639224134161e6914a99273e541688f9c981f14dc11f434186820dca43fc36506b221fa52ac9850c9e248a4d6cf97201e0b6482149a9875a14ec0e849a5922226a2441c365110515d6a1e857493270d6449c4911a44a24424b0c203040a394c72a83a4928f140490748eba4161daa473c8eb11ce24c61e28930928356bc890493f8402080c16e93f909b916b62d6957a926308140ff83491b5e0d1a48ac20503fe3b2a488c59d0b2e1afc45583d703fe25bc4b086bd27c6295441f88fd0ebe401c1528a46921b1ea488a883b1141242629a83af06b244ac8ac4907a2da304247fd20f0a7e4e5a47dc7e71ef2233615488cc907b0f4c41e86ed123923361538f6c8f5b0fa43d6872d040207fc278873d29c61b8245fc4f108d922de1d688489143374ca2e943090e32434175892c9093153c29b83e9047e1ea405d911503d2039408b483d87aa234240dc54f09e213ae29a8568833b13ac0ce46ed8402080c1f188488c2f21f430b88a48bdf22dc4468617128116b6100820327cd14ae2a4908289bb217c42882f910d50e5649c895106ae220a16ec17b11ee248c17c893082f705ec47f82f3122105ee17582ed130900160bd8005070e08140ff88fd05ba23b41b48349068e1ac4098869f12de05648f088aa85bb0f7c174891c82f700141ef817b11fa16b448e417b800a0f7c48e893911fa0e540bd86e905ba165c2c8859d0d6a14ac1f594cd2aba1374302809b10b51376a66852b03fe1a0c2f7835f1106137442d45efa1020a9c861452b877208040ff90ad1ae60b448a886ec872f14d47a44395800a0f84468417b800a0f84468885b000a0f7c48e8555000a0f841cb8395070e165c00b801d0b3a1b044b785ef02f624e4441941b12ce378c9b888ab12c21524a24920528ca12c429545ef8bde137604b84dc8bdf23f42d6c2e911d914ae29586fe896f0b541688fa685bb23f416e84b7000914ae2cd85911c021c2432044b78d3e0e1ca0883df0e1225ac176891c87db1a9446642dd87da25ba159c6a512810016008801b000a1b8c47e800305660b7425b80e101ba50ec44b951d11c64dc420b89a485bb001437195728567001415985910b3a1b8c35a88fd05ba0fb6352893885bb1b8c0ff8e7f054e55cc78c42b3a21e0acc47680050b2e1644303820103fe0b7475782491d0d0b76371859b0b22080410181ff0d020b7417083ed1cf617bc73143ed8402092474f82a711f90ace1f682b300090fb61b494cc856723b410081ff268e16b4739424b8ad245bc1334005849627d4008801b002e080c10283c3074a0384002424b8b221674159824b107a23f447d83bd07820fb429586b5117e21c4450861b0d1a206c7e98993026e303c4604871917e186c48f88710c42341434688a18b2e1644141860b2486114425e452b849620f447d83c1077a22fc1f688fd0566165c2c882010b3a07fc0d8836f0d6a14ac48384bd2486471a295c5910b3a1ad430d8597002207fc00d88a101b20264305868d12121884479852b129124264a588f50a57082429548fb91fa0acc1018205074a07fc461c2a71c6122fe008801d0356057241ec8fd04960fbc1e083bd05660804101859d03fe20f441580a9294622fc34082e111860ba449a48c391860ba448c48c383fe080441582470b2e164430580110036230c04c80d90d4a2282461c20903fe0d7448a8d67210122fe0ff82011056091c459c5970b22181a438c1ff129635bc461483d84960acc2c8859d03fe0e9c1de83c1121220f444f88eb0a7a1ad4483913d11f6228241ec6210b3a5334a51883d0b2e164400881ff0036341430288a10136036241ec59d299a)) (q (ReplayFast.packedGroup 6 0x4194168822d0226391c7be422d805a40e40138f3f045e3e7c23e9065208e1ee482d803d08860184103822d0d8a23d421a9052845f009c79f802d20721ee482d90470cf2110c12482cf1c1e391c3c18f7d0f2a4a5417f82a720c100b6823802d1f3e058c0168f9f004e3cfc12485d50ce208bc3cb8f7d02264b8c82d8449146908be338802d1f3e009c79f8249084e10ac214905b20a617743a08fe300b2208415082a524023df20b1c47d20c900b60138f3f005a3df401b8057059e018412490471526416c2ee844902c608c411787730eee1d0c3ca80ef05fe02ac332867720c203242da932f00ea125400f4231804e3cfc22485dd054e39d48304163804e3cfc22480610bba411c02b80e5049241949c0867108b2208415082a720c216d4320868320d900b62d98249054a02b40168465208d009e1189039123a009c82d8231207216cc0298249208e058c2f48e2d20ca118c150926320c1009e11890390b66009c219825a8463014c124823120b61e0491e8e0f124f419448cc47d1f3d1e0601387810fee466448c8a0f1d6a109c7be929520c108c601380530492110449389291f3e0b3c9a287370e6a46643fb8eb5046241842c0929526363df2494c47d02c64192493c92720a610dc8234927888217740138249095e1d047e48fe3000e062439b8e91233241949288eb50cfa418248ec42d208d096e12d90469233009c39a8078921b4b7c81c48f580c2081c11687b90886416c05180a10b521ff414381a500b23f8a0b1c1631013477c32946f38cde17341008439101217dc02888071fc61cec2f0807d1f92061c0cb92cd09aa414a2c4c24704e60ae480d92010b123e7a336c5cd0cda091c21592ab100645cc2d386f31c52000401490071e7e09cc3fe901a91e71b5c81548f18db640aa42ac35f0d4a4e2442a48ef879e2dc22e4c1ef03da144c2e448eb805210c493c48e988624d8a473c11f031605aa46dc1c727e60e32465c7b11c29231e1ac82cc831b0eb43d487ab222a1d7c882818d03a1230e461804c918b08146354093813e024a3c4c4f90f11168e2a285a2918315349ff465380a6194a459c67d22ad22a629f8fbc914b09dc6a942138b66084a44fc55503c90e861c983a09137075c5ae438f8b760e3a441c55d274521ae0a791e290af3ac497c4855876253da3a8c5b526fd098e1318750909f16d45264339813e0ce241ec36d24c90e861d08f808fcb13b46ce46178a66309228dd3b306931fa441d8d8e859b48ec2b44205859a081218cc6a521e108161e6894104090b361e68d668597191c36242058406081416642bb870e3602064c8fd0406081406482bb077e448430d804d059618e4166c17b11350b2e1df9121040607fc15e82cb01aa166c2c8863d123a08041a483e129ce0b3433f87e6859b40741678fa085970efc890861b040607fc15e80bb12de368445542bb819223f410181ff057644841608765074e0f341e580bb12720b2c4c482cd11610b2e49c80bb1156244428d83d305de185c1ca8353059623d460387e4859706fc05d820103fe291c3ae87671072449418c83210f420b2c7fa4617915621b429e8359047d146e4558935059b14f4a598a468577032447e895105760e1c1e88883040607fc15e80bb0c3618e416688550402004400b81ff05de21b4432884f075e14e4378883d10721ec41f48353050a02841ac891510ad0b3610181ff105621ac4558d771b420d4c49a82ef11ea301c28d42bb8c360134101820503fe226c441889f105621ac45589110a760aec49a892d1b42482c6d980bb0fd620dc15e8731078a24e430b89091822232ca34892885770814101861b009a226c0ff882b11560eb41e982ef06920b3447a83c5057624e4a689459112d227e30d82050406013444d888310aa0d2443683cb0599226e37194f091072474179896a859b0f4c45583ad037e186c10081ff1b661714416883706a61cc4498930112720c5c18f87a105960b3483c867f20e921ae0ff8203105624444558011002e007400d89a1124e4e846d08db307a60bbc74280bb106e23c41a98731226e301c2f7483d85de21b442783af0a72180c37894cd10720d4c76d43498c3601348a082011c6e397c168867f12c10b8616882d51f45032606488fd0402216c170915508fa3ae2170c1ff040620ac37688b111aa0d2417089888693080c10281ff06910b8610081ff241620fc3b588a0819323f406482e08a370d9444b42e190b6080c0ff882b05c222aa1a4c6e3079a452c890861b009a05ec1d242e184020eb444188950dda080c10281ff05c21b8c1e69121057a236c30d80bb0a76013428d823e85c30eb40ff86ed11c60f5c905934c819323f410081ff05c2216c3768349019234141eb883d06a6301c47a88c511ce23ac89688a0907b0eb40ff820310560fa43d5920b134a23d4471809710910d260ff820310561bb4100889f1136301c1b6835311520ea444a40c990b60b840648348872b004400b801d003608fc6bb853727410d2641e820303fe25bc47683cd180e0db415e895b13260e52064c1ff0406216c41586ed04021ba490580c912221dac1c382df01ca20f41a442e1840607fc17d88a510d6341443683af05c2462c42648a5840607fc41588a5075a22aa452c6ed05c22342415c3cb290d0b8617d820103fe0b8444a838706a6) (q (ReplayFast.packedGroup 6 0x118c36b906d0422418203bc02d20b619e400390390b9a49fc33692e3100a11847cf87950f9a0b5418082b70919014600390390f2e411a022d053008a00bc80d8277205600b436d905a808b00bc8b8901a805f00b482d8255004e401c016905b0ba2001c81c80771f3e11f4017906500a219bc0224077800e40e4016905b1526411a017c027200e00bc830802d20b61744003903908fa4194337927f10021fdc2c480459efa39e4823402f804e401c01d81ff005a416c2e880072072169c02285f7100620048b987f7005e3df4028827d2056383c7f48f9f1fc6044c2f091c31f921ecc8294051805a416c0039039230e044c8238a931f3d0116016867520b500b6028901b005a01dc02293111e7d01de0228f3f00a208bc80d404580a2406c0039039008a40ac03b843120a6009c80385bb1d9d01de028901b04a6011481580072072014480d807b04c63f24126900704fe01dc029837b0b5607e2126c0530b6609341bd4263808a40ac028901b266600b20fcd28920c101de028901b04a6419403d80452056014480d805300ee401c9998fc910124a1a03dc051203600b40fc8fe3008a40ac028901b00a6001c81c8029266609fc7e4818904a601ec39b873522e61fdc8e5865320d241948f292891efa20a483041f9a462414a022c0512036014c00390390052095c0fc80450f0e1cec740807b20a6063c9188fe283f3001c48e9038808b014480d8007207200a40fc8f9f008a3a347f1404580a2406c0298257000e40e401481f900f21cd43a18f9f00ee401c918806b20a601147e4837b0b021f8a022c1ff00a2406c0228125003e02ac16780ee83f3014480d847d0ca64192051d173000e243203bc0a300a3001c81c805104f63cfc48e80072072014413a9007068601dc7e480072072014413d8f3f005209e48158275200e091c100934517263e7c7f185e1208e1e5c7be4077800e40e4028827b1e7e09e48158275200e411c216826280db01b42604051a6063cfc003903903f23f24823842d00a240ac131900700ee01942604077a08e4c0c028902b1e7e09a40fc8fc9000e40e42168263200e0e8c08d89b31cfa06ca028d3031e7e46ac7f18051000e40e421683a303f23f2401980770e6e45cc8e5906908023df48f292df200d100600391ef20710e8e9818f3f03f23f240ca8189205646ac7f141f98bbe07e49648f3e83f3411c0039039005210b40fc8fe300a20e8c803933326aa40ac834818f0b5e01dc39b91730816118c23290610b0e3df21d1c25f208e07e47f18051000e40e421680290bbe01e439b91730aee41846be906c83f3411c2ef8201000e40e409291ab00d2474c81584c1059209a4803923120a6066c0fc8f9f0bc210247be41f9800e40e42168029009e07e403d8f7d0e6a00fc3a19267003d0d0e97d8736845f0a04016c027200d001e0038047005a4ce482d40a3804e406a016c007096a41a401680498daa414a016c4af000d008e123826b085d001e00380490746401a003c0071f3e008c82d8fc91cb2396c79f8025014608bc21d9053094e00b2117cf3f2036014c82d826d00f21cd43fb940702c5028e011905b045e028c832422f800e2462116d06d04231fcc83440a384da012480385cd0cde028c39d8807208e10e42fb85a522e241a4138902b0db612b482940a38046416c02490071f92411c136843900fa06549a1902a8093001c7cf802320b63f2401880270b52098480d80491e7e08b483085bf0146200c8cc8a0f0fba08447be82a120d21004823820b8de64192051cf3f20b60984051847d041508b679f80272036416c13080310cea3ad48cc8803014630542e6936b20c9028e21c90468093009c80d905b0b5201243bb880f0146418433a82a720c201942f5847d0886109483286110d0e18ac374906d244a1c3a051c5bf0a3d01261308a0f0fba4b847be40078146001c2218f3e800f028c2138049200e009c80d802320b609847e48031268a001c39b873b20c2466440385bf0fba084415090690802082e83285cd0cde3052051c049200e009c80d802320b63f2401880a305920b54832820b20c208b40038f3e845b008c82d91dd20561ffc11640078046416c024900704c23f240188eb50ef61cec013901b268a001c21d8fe31c22414a105c049200e009c80d802320b63f2401880a305aa41942f282c90b7e105400591908147028c83092951efa391c063c679208d028e13086751d6a0a9c70d40499f92012401280a280930124051c3a31e7d01262e380490046416c7e480a3032a40ac9a1901b1c1e1e1c39d91c9084e1052051c26d0686406c8cd9171087e09c4478905280473f240518f9f0046406c013844080471ee479f8025009e4ce40cb8043200e3df412f82a5015a008c07782c91b2609e4815822f1c961dd49b94023815a00943a287470e7e466439c80c7041604dc01140a380ce028a217c42f2055028e0518441a00e065e02493388147411c013901b092a028c829925d1e7e204c13c902b045e12b47e4902b063e081c1a689b9246206ca051cfc9004e406c24a8441032e3cfc13d803d0145065e270806f04be10dc0cb89f9137e09e40de4495a4ba0474021933888930624118c11f0ef108be0cd819520a612bc7e4422d8dae41a2016c49f08f5009e0138f3f005a40e43dc905b208e19e41178f9f08fa) (ReplayFast.packedGroup 6 0x180ca464017802e007419192250301051e47680d900ae150c00292a501920a8426e8197028e0e1c88481af02f5065e47680d9000a032415084dd0402004400b81ff032e180c05095110509065e47680d900ae156c95282010022005c0ff82cb051105ee100801703fe0a1c142860324c24a920a3c55b040207fc0f891f5248e069c142401b80ae23b406c820513ea51240a383d107c604c4885801b281e23bc383869f000a065c4a8401b91da03640a3910b00ae27d41f18005048a006ca8894cc81bb21c44c0401b840a006c8ae8011028e03748859449026227d41e88005040207fc341867d1c021a7c1a08285022626340cb892280af0364002859b0b22015c46281470c7e1c440ff906320120a9c064414782f627d202bc8ed01b200140a3910b1c2607e402b83732999015e47680d922165124098800504e6457410286650402004400b82830c0602841278113049a1a0c33e8e011f42407483382e30d3e015c80b85d5032e4742126c24f0c06384c885944902620f3c2a48205000a080447786fd0d3e12c434082e3032e24ec4438973124626041af84ef213107e6709910b000a08040ff83730509065e0cb827511ee24b41d583650f59065e43e82eb10ed051e06c8e1301b200142cb85910b3a1ad41268147032e0fb40fc800707ae0ebc35f920d123e1c0c42387b11d8d0936100898911c6252c1d4835929ae155444a87a9284a24d488a8649202e374a0cbc0050b22167435a814703f20f5c0cb41f98d4a24ea0cbc0c907723d0c3d5911908e60aca0a3c59b0b2207fc80280c9054e0a848d640d981b2001612d800481b322ac4a888ed04c603640cb824d0dc607fc06488c303f20f248a0817b065a051c6f3888d117e26620a3c20103fe0d4c0a3828683f321fc06483ad07d2379c3d5875f03f109364a8826301b2065c38981ff2012032415282a71b42269444b853726ed065e12685970b3a48940cb897c849b2444180820502f624fa06cc8ed01b2093415c945910b50c06383832c85732444102801100360382126c2b9116223b40ff8989049a02ec5238767107244f489289390d3e0db48cb424d849a0db4603885e849b26242c8859d03fe24ec35a86a5200a3dec15280c881b3254406c826311da165c2c8820103fe09341438c072a120c04455886d10d221344848939122a24c41c385ac860322ac0ff820529322144466832d06861a0c7bc424d86a622ac468896710b6025c45b40d981b22544126896a81b3098c476895111560c0410288fd0686081419980d8868702ec062945910c9036600881ff003603647b64333865a0814008801b054a0a9c1998f7901b3036460386ed06a6303c43843338d060e541a994cc865b081400881ff0036402406482a501c23dfa180c1ff0e2625bc80480c9054a0a9c6d042b9840a00144a8427585d60322131c25b07ae0014131427387ae098e1ee83db11aa51ec491425b85420322122c55b0489093617c80c8848b150490e422f84120cb2116d3511ee50846762882d107650ca105d2b326a2372a0fcc5ef1331066e6b29008832f1afc0b1c6bd000d031e9cf8d8e814714148db407f9c2632a203dc49309ea137a03bc2191d39014e7058f1480a33d04129901c808b08dca8340338d16184c346402d80a201148228033096a12c40164033832e3f04817803300a2091c140827504fe0114799900f20424114016844524623f6c7468f9700ce11f440c904309861e12028c051266616ec9918197005a12f2028c5bb26223ccc991903d204209a40cd8051032e40bc016904511d6014c260900e80a3019c035811b037626ca022c28104ea09fc799900f204201149188fdb032e40bc0148e8d1f2e019c25980498d9a001a022c2811e6609d4807805304fe4084123903d11d2065c817402d8b7607fc817903d005a0a0413a827f1e66403c810843100523a0439b873522e61fdc329807f2086001c3498075081a4102016c02d22e2403a016d03d205e4c44799843126aa3f040298253250e0dec39a85810fee38ac3298f9708fa410a011c055015a4b3a003c02d20b6001c81c80230856411a011c04500463cfc003903900520144403873b268a3e7c40191730092406c016905b0b4e411c40b847d04163df2028c045005a416c003903924fe41940118f3f00524d3c02789188093001c81c80231e7e00a4016905b0b4e096a017c0291b31009e19986948047411c01790610046406c0139007005a416c2e88045000e40e433c8e7915263df47cf82b9240100be016905b0046406c2e88045000e40e42d386750bee09144018f9f22e6411c93780010ffa058a011c045000e40e402f802f0b96411c011906108c60e6c803827324a9008e016905b004600bc22390530b9a4194016905b0daa08b2017c02d20b6031c0039039008a00b482d8d97005a416c0039039006600d47e4900704e64d54834802f11e5011602480451e7d0126016826d20b50116022901b00be091c3394045805a095482d402f87ee41a4011802d20b6111c024402380463cfc0039039005a416c8e788030e6e001c81c80231e7e00a4016905b04da49fc9a28926804700bc80d805f005a416c022805104c2008c01d900680a300bc80d9171008a1384017901b005a416c003903904e609dc803902b00a23df4823867900ee419405187cb0916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124c1ff83fd1c2646244a6921303060d6491188e503825134a4d4063a21600141598381000a13b4278806287030e0427884e5221622421c0c4e5134d0ace00282b307010aee15d81dc870313941c0437d87fe0ff40e087a506f90e06278889107da265a1bec3dd08850ace159854d0a6a0ffc1fe81dd231251549068387074e02ec34f94690dde20b43e781c108350ace00284f1111e0acc1be88790c5211aa1bed09110950ace447848300c7105c4444005800a22b424f82b300c50ae61e593c885670ae429a854d07f60ffc1fe838108e24b0c2b4837d0fd644643778e3d1c8a10fc709919b1c5e12bc1598e03064e233a238c5350a9a0ffc1fe92c306fa14647c989790c5224048488860857314d42a682b888cb47342b443ed8a6a4624a2a80bb08ca242a15cc5690fd644648ac847080c700144b1849f115a0ae403184c911a60fb44ae4063915a0ae403188e51346127c1f6c53307010ae61f6849f0a9a14244c58899134614cc15c4509915a14242a486e30a3f070c902842108b601fa15cc36505711426a2488ac87db0fb424f88ad000a14240a6854d07fe0ff4a24898b1bf24b4447285310382268c3d187eb0ace120c20b899487db0f9c45680050a120534a2483ed0a2313e496b4509a216269a282c55f09290ace2af83fb1d7a0f8492b80af03e20acc02184d52061137627c9054899714ac2a487d911dd05660ac85a30a5513262af8ebd07c24574a24833303e112562a480ff03de173ca3b80cb020511c6709894287030ffc1fe81c10a9e4b0a031c55f00c507b624d8177028646a2002c8ad10ba00141f6910b23120774a2a8389070e034406581ed070211c44d18533135511c61f685350a72266a1c0c0bb07da0fec1ff83fd070226ac4cd88e1121e07042a986290f9e1f0423843818a960e0424a88e483db0504078824503d9131e07885c8892b02ec06880cb01aa106c122832288cb0fec1fe846488370fec1fe88c908ca2372078c0f701e2006a002c00507da224c20d8533111d0e061ff83fd03824b0a002c00511590ae61ff83fd0ad20e043f4837d0f9d0016002849f057212544a944b38a6a241c8ac438187fe0ff4166838125850ae60b382b911ba14cc20d42b982be48dc03382b8800b127c26384b307fe152c26491690fda15a429a84cb000a2394245898a800b0ffc2a584c922d21fb42b4853311ba152c1ff84c922d21fb42b4853312f20f3c00244cb893e152c1ff84c922d21fb42658568898f0ffc2a584c922d21fb42b48533117112ce1ff854b09921f6c3b8948a894f01fc90b449f87da25a2245c3c1000b0f84002444da27611ca031c3c107c2018a20dc4dd0702122a1f6d22512c6127c282844d07da106c7eb943b1c2612cc28484e907fe1af425384c707ba1f5443988cf10460d7c36e450991b24dc444444b3a6f63f5c1fd84b30e16381c94a903a8967265425988e48a0b11341f692251fae22d445e889d09670f74253444d87da127c20d922524320c040af88bd089a45a4420917b25aa229a24fc49f12a5106e91285510aaa22f418088de87db127c2848979083612cc28481bf0a0a13a426e83ed11b914167eb8509131d106e2598551037e48640af8505089a14f48b48841083621bc9c992d5126d12ce28484b28a1754744334509837e489429d89630a123f5c1ff83fd0aa2137428287a309d2057c41f92191b1e2362284d225093e3f5c4ba897f09d21372282c3ff07fa15443eb844c89bb0ffc1fe85510d7a1f82266c7c90ece37aa25ac6b700f511ae1fd83fd0a7211ac23944b3a44a265a03dc55700f5110e22184ad898a1c0a24fc49f0afd129e274848a893f138427a849512c5093609e824c892b0f5c245c3ff0d7a4f8c2a8876c88cb11cc31488350f8a11c2230c55b0c8d11361ff86bd099911161b294c2888707041ff83fd0a221dc40f34441875e526a21dd1150ede1ea4422949b0da64ff2217c0990369103630f8db288170ebc95886cd29350fb61f691691082363a10cc2190bfe0a32157c2af06711026355801e8803151c03f84be87d7445441d83ea87db142c28486bd098d04ae1dd812a87470f2c06a913e8737019c40c422d8a821bfa105c20b04590e5e09e82ca872b0f5c1d78f930a6a0fa436986d9273e4f521bdd4611ba50d0e6ef8834800b00142b04341800a236a199c0050bc10226002808880eb001403a432d800a1b1a031c00500c50c06002879085bb001422642cb800a306a15cc0050f690ace00290a6854b001442b4287800a554213ac005257109ce002916a84c70014aac425b800a46fa127c0052a0909360029348848b00149104231800a4c62102c0050cbd080e00288828403001475841ff800a47c20fcc005242105ee0029404828f001432b4103800a51d206ec00523050366002946e81930014a36407f800a461202bc00527e500c60028700803f00142cf401b800a007a008cac5153a0bac5564005800a004406482f512a1005e0188230802323b406c80570036005c0088005040607fc41586ed05ba05ec064895105d624d4492801d89da3e4a008c0d9002e015c00d800510be001406482a10022080c00e957b10da09cc1f1854d02061924382883f223201fc1cb401780ae0364002801710d2080c0ff882b0dda037200bc05711da051c00b819781fe53d20bdc20103fe) (ReplayFast.packedGroup 6 0x3dd48178ffb1f2e0b3c17e44d5882e033c1b782170542470488686ed04673ccc7fd9179083e134c144900f0c0a001c2eb85a104650f860678df90abe0f840f8841723821354376426d84da094c85547d19b620a5413882371bee3a7406b8d6902f51f3634586890b6a105c20f860a8b7b16f41a747cba36a481c15e44499fa23fc487c84491eb51d561b7828a8a4f0efc8a285270cba45c48aa4527877e509c14a83df0a4e1c3c37186730d361bdc23d469b852a0efc3aa46998d361a64360c41f0d811f2606e81bc86730ce415e47c18dc6151490247b98b6a52b23dac399025e47b2307c58f0c1d1ece79791368f5b018405047a5968645645994791a2f21e423cbc2c30d9618f23cad19104c91e4613285dd05150996145826505091e265238ce28bb30a242ec91908f0f10c471a4755a2c61d5415f4259a07e408412c900e8f0b162c4c847838f0243a433790ee8f0319ac33a90ea8ef34e141604777842a45d489b47718a6a14cc57546cb8586170415e469b8aba105c36580030749149e293869b07491ce629a853319a11b2e34d84df0842463a067c0cf14651ace88a948a8b53121c91442138a8a1e22106c665062a0a8412382150c060bfc804905d0f2616a410641e183c240ea071c2e309821a1a067c0cf09f2038a0f0d1990425038e06784f701c61acc39081e08d67158c07195bf019e4b6c27b8722819f1acc35b80cf143a105c8fd852e8d671ddc071800720aa1ce43b886b30d9641aa3bbc0e31af21ce239bc7170e6d1dd61e28ed68ee3124c20f893305491c062a685088d6b14d429b8b6a8a5f15348bf42658b761812071c417019e038c1328a1d13ce28a44ea876d0a9e378c2b489bd06771fa4195c4f9074d09960678a1d04ca038c2a685690fea1ec4380426584ca0cac39c426589c2033c07195690a9a1ad42768a51121227a2071c739019e038c195849304c9038e3b6873901c60cae31c8545079a1bfc35686a7083e0a92071c0e30926033c132c5630e2655a439f84f924461adc13240e389c2071400184930aba470420f84210a5e158c3898739019e0f5c071861b09da2944a288e8481c713848e0841f0926488c360858f29822874344847d01c60e1c1c982c3067612f409884ed14a20cac515476d89da29023b2c5ff0d0d1d5602091f28e7f0dcc36b902c8d6b28b451589e309061ad239cd2db0e6f105c391452f8a8a14bc399c54508b2116c01880dd09751c9e23a933c8e474434824471f86e61b5c94f471b86da3aa2380ca33144e279437cc3d51b111bce01884ca8ddb443481e46dd8a9e1cca36dd4f30daf1b5c1b2835915751b5e562835f19b11b1e27889b0819f033c20ec5490dc6070c2b1867d240a116420f8030819f033c6ec841d0d2b1b5c736441d819e07868e095650db5033e1e585471bb21b74736814d241a170c0f080cf0cda1b1c34a841d2882035a363c547083a1b1a36ec4f70a8e158c3899565079641547099109026213c44dc89bd0656271a363c3cb02962e1c36346db8a9a15a43fa87b114660e5451f46d7a53a4832132c2b71492099451446d587ae0f6c65642658d4a0992369c51701710b9e1b68215010e0b9a366c7f50f623622336c1750cd91b1e0f080d7819e035a362c639227d1ad62b58693874e1fa2342c2151a0919f670088ef0c721c5a19fcd850c721c2437c8393057e4e44054833f293d19ce2e6944922ba04f40678421003519b60b7801a8cbf0af416085b527050506a34839102e605041184657842a44dc16086f522e915f6998857c8c670d941ac8ac08c571d7c3d594d68c27413467440d781ae006a126d17b197d0526a248149049a45722fbc16b0bdf1d5400445e98a6e14cc5b9458780d2161a2f2c3270dc1007e31d8633003d17862998d588bab0ecc0e945d18ab6251a2e6c3cb2a1d172e38791768b3b16742d345c98a6a15ac8b68472816b1d7c05a45c78292035c92b45bf842a1d922d9c12f0035008e388857a800b001401145af800a1fc22d6c0050e45002600280088b57001438d45a7800a1f4a2d2c0050ff1167e00287d08b3b0014393459b800a1c7a2cbc81f05c5082e10592b28b23180c3434589a4ea34e22c3d12f0301160629b8b7e8aef0f0493545618d4a20ba126c0cf0499154e34f91ae8a630d94166450b8df218e499686a904020a942fc86848a1315ac3fa87b129ad132688a849f8f521fa441683e909d61b64aa0405384464e2c0294471a32a1ea21fed48b07fa374a235c53d0eba20b49278db28887158c94243ffa47237ba1fec0050d4a0154a50913d23c220dc08f81390e6205ac52392c50ea50fb63ae87e9105a291c95a856a86fb025c08b4005800a127c29b81bf07fe0ff42a692c307da0df44b183ff07fa127c0029473107e0fb438186b70ed6522c0af94310a9a14dc6e980e50c9206fc961841b89c2540a1f6c41b07da110c6fc88d288870fb424f80050a6e0ffc1fe94730fd6304428588de8837221424f854d000a14dc1ff83fd037e13c496143fb8d6e540a1f6c49f0a9a001429b83ff07fa51cc0df92c30f5620fc4a983ad07ae4f5436983e884eb0f0c13a43a7892654021c0c6cb0ddd0016002849e83eb157c08181f4800b001445642b3a21a15aa031c5b70b6a23ba002c2b3000a13842a6838100c613c444c89a30a6650ec4c5920d1cda)) (q (ReplayFast.packedGroup 6 0x186c5d48361251e2e2221ecab914f61534297856b0fd61fd488c87b108150e3e39c843d071e153c1ea856b0fd21fac3fa852f222a1d7c88c87b103ce16a42058b42871f0e3c5db443d899629ea198c499002a169c2ce83310a6605642788d9d19490cc62ce8499002a10f41ea854f0b4e15aca9c87ed0fea03943ac87b129b61894278836506620eac62580cf01aa14ac098819f00de045a312c1590931167624c80150b4e2acc299870102b22aaa24cc5a7093214dc2998b3a8933130c2d38015087a0f54265854f0ad61fa43f587f5222a1d7c3d881e729b616a459983310756126459044cb87aa153c559887b14c614cc2b595390fd21fac3fa91150ebe1ec40f391072b72530c08f805511ce00ac05f85ee887b00542d381f5176229ec29983d70a9a15ac3fa87b129b62ea4222815915f500562d381f50a9a32f45578bad07ba14cc8d88b410ad6174c3f487eb222a1d7c88c81e702ca058400a8cc50b92313c21e80ce80e344943478070887b331449086b92886328c0389023166d01c65238db3018602fc30e86250b39005637185a703ea32f40388b370386152420f842129f60054018845b00fe132a038caaf175a1534299856b0fd61d7c3f787bf0fda1cb41ee87e9222a079c0388deb293a063e627904d194501c60b083dd0a661b7420b8cbb09de330c49085630e2e17c421e8189031e01c437080050d3e073c7008b368b530eb4883818b2935169e2d381f50b5219cc369867d2a851b4e33e85330a6e2c1427881591b3a2ef233ec4f107d652fa339c5a903ea15342b587e90ce60fac2a6856b0fea1ec41ca8bd28ce716a41e985a70a9a15ac17587e90ce60fac0fa854d0ad61fd43d894db0a9a15ac3fa87b10fda1cb408686490ac613c41b2844515fe154c0ac8b968aa718e433e85530d0d19ce2a6856b0fea1ec49148445113516a62d485370a6654c434d8b628b5319cc2d4469b8386152400a86e30a3e107c37946998402080a2d4c1f5178d169e2d483d30d3214dc299877114da056455f85a71b111a660fa8a7f0ce7153c2b585db87d61fa22d4c1f50986153456a8a810a660f6c8d88b41038215ac36e86490fd21fac07280e9222a3a840f384550f461a44091816b0eae124216cc0e505aa0b622d3c7af0f8e15b4276841715b9168e0618599823e0012004c74f001102d61e2920b0b3202d2253cb011cca2eea169c11b20864b1c80741f583ea0b4c25385a3144a0ebc1eb8331136d168e253800d096e0b4a253c2d3094e07d465c8aad071f0f5c1c74599842a0dda253c2d301fe07d40889569094d125616a810c85b33ec4167917921450b4e6568a3303ea54c42b180ff0e260f6c8d88fb322f20b6485241f583ea0b4c24a800d07ae280c4db84d587560cc224ac55f092a2ab427894df166907d60fa82d3001a12de1758a0683eb03fc2af849505a607d425b84d50a4f0bac59244b7896e131e1758a6083eb03fc2af849505a6131c26a85270c720f4c19882ef07522d14588928f042a368c06980cd03e9149e179889a89ab0f4c1d68330898f299c25bc537094f043416882d522f23e8a169ccad1466157c24a84a705a613c42b687eb0ebe108c68444a785a62b5454f85330a9a15ac3f5875f1bd629a428289bc85a7033c20e80ff09322d4c1b986d70a6e3ea416988148933413422144238bb62d4a1f0d0912ad10e3e1d7833189e20d94796431382aa1cfa17ec79b0b4d0afe78d8b6a8467046408e80fb0149085e02b913683db015c08c41558abe07b40aa80d1019603c408181ee82ab157c0f68155098e040c07880a682ab0f1c0aa81d882233604191839302ee05e4165942d094d029e88e83930da6173a050c00d1445027e1e7854928ee47e48d987c080eb482403a400d819e00349e980cf013e003405385630142197429391fe814f033c04f87092aca003432e92b7082e47fc2a691c101ca15a43f494b713c9027e04f800d019e158c3878673077e4514053869b2b5e149a053c0cf001a0f7c14a8421267d027e067800d07be0a542b1809f290a1c3c3718ee90c36013414f83310b45027e067800d22f6108c04f80a1809a39c41c6409f8a8a1b8c1ef8295077e0e943e086990e4e11dc8ff400d882e033c0068df90a9a50ec50e84f9013e0e9c4f2409f8fd247ec2b5402f813a180c3aa400d819e0034050809f297645e450c8a3f0a6a5604017811113c9028604f94c7019d027e10b80cf001a008420b80a7042a0da404f8421014102d688c80b4842f033c00694bb147e14d4ac0854d0ad21fac88c8a27288628fa088d06f1f4a039425b40b78076027e01c8f2f25a500360069179013e105c306910d207e095480740b5a7b202d204fc9ff13e627ec02dc5330b5100be1ed8a18805b193c784400d882e003200ac6e727e90036391802d082e033c01783e123b6016c9039137077e1f2c1c7800d25ba1d448868111016e033c1df87cb0b0a4b7400a80e508fa107c04f95650c7a1664189922b07a21b7481f90430cde27b204fc09f0aba4b742c2801f0dee1262017d179082e44340174095a336378415f402f9f2e403c1678a18805b105c3c8800d805a0034067836f082e1eb2016c417019e0dbc15091c1221a1bb4799823322f200b48cd900f207e00bc817400d819e0f8412383e7001a085c26a809504ee00dc01e910d201e) (q (ReplayFast.packedGroup 6 0xe74a508b2e8f5b00543d2c73907be040432e94710f37046408d8781806e038239cc3df052a514a339d38922b11596a8e8a7a8aa70ee43148deb018a1d743b192ef0f421e3c9ca4289811a0a2228fc3c101aa20ac9ed925680e308042a94015802a01c451b401580e232c400a80710a3e2ba4a5c8417108a2b743398f3a8a3f00540388d21297221143e390a905af122420b8d1283eb105c33941c586a61b8200ac0711962071400a807103ea0b5c1c290490aca41549988d22870b14dc5ab42d78e12348a0fad51d17962b2427883db2a663e9407286492542348c1e187090d321bea0e2c01500e22b24a8e8bcb038a105c2a380030a3e4b420e2c535071e44640e083db0a9a130c27881f51036510ca998c191dc6192416b87c701ca1ae40b08ea108aa1e8c248878d070a0eec5ab407180e21ce40e28a3f0ecb0ee431495810a3101c600a873900e2120c0e2951d0ea21d5e29983b908e618a488c8519071e1d2239cc739001a281a3aac41716dd1ce603881c5002a120c39c8751882e346a39cc73909061d3e20b8c6e8e73424439c951d09e21d3c3a4c4170e911d3e241874f082e29aa3a7c5331b7a0e3a39cc54d090614cc2b487eb1b7a105c5aa44f794b611cc509407180e2560427b903c8da3003436844f78e7200541e08071001a070c2ae854709ee4424788800308b649ca39cc071001a0714368ca3f13a6366c503463789e22a2a2e9c70f209101c620b807085b318dc77f40718a660054038854d0ad61fa416c951d0e910b6627083a680e300540e2807105b20c4ea8e8baa85b314cc1ed8fa50c9245e439c407185b232e41898e130ada1fa488a948b1ba6015429983dd1f4a30642e987eb22321d7c5568161123601c459a4313997215b43f59119062642442398c4c862715b43f491152916374c02a853307ba3e9460c85d30fd644643af8aad0f4a0c4c0b080710da10b6629983d90dba0b3e16c864901ca0b3a3a6c53307b21b747d2864905b11d2627684f115051b4655c8f0b19550b4e81086d1207d0b3e16782d28e73410c168900e8e0329842068aa88def2a9c2398af489ab187c3118aa884eb187c3118c78838b00540e287090786151437e862f04e90c4e4518f0b122d09d620f8274838b105c3718533002a0c4c2a284930dda157426a81c508f64d7a376c483090e13c457044d589c215342b587e9074e13549148be509de2a2a189c4170dda4434189869b0ada1fac3af800d0a610c4e20b86ed221a003429992290d36037c1898f748ddb105c3768483090e3462376c533002a54743768cb70bb62f42379c89b1bd631da2edc54d0bb615a2376c5332a3a0f0c9148bab024714cc914854d0ad21fa488a84c303824ba489c948b1ba6107c02a86ed08aa1a4409192c28ddb1f04335804c8d23151429985690fd61f0c22a8459258600c434886ff0922186c3a4929908dd17e6904907e8aa717e4345453193b637ac50944d589e229ea198c0c922690c4e3a689ce844f0f6c53d401d890e271200ac417044e0cc42a98015003a13c42a68531062614d469143139b761fd43d885db09a90076575801d15b9089e1988553044e00542b18713062627042788f9314ad1b9e0c59002844f1b9c00a83310aa653ac1138b788dcf154c564418d8a6e063220ec525083901d691f80748d8b19dc3c0468f8c6e1d92312c3c527ed16761e686c48a2f003451c4339a28e0a541ef838d077e0ce20efc3d503bd107628b8f8e84ab09546b84015802a10742a983310d1e1a6c278859d0c4a153ca6f8b3b0dce03940f4911505d61ea459594db209a2d22373c4f129be151434c86d305d62caa369c3cd0c721bfa34cc6a70d5a1a62347c41d0662154c2ce841715662b7454284ed0cfa1a6c536467d8a6e532220ec3310aa60714371867d0a920f3c20e8505274d19f656494eb16ad005600a8553082e19cc198867d0d3616743478bed16ee153c29b83ad08791a3e24482f3198d19f600a8553082e19cc278910d066214141b2867d091211b45bb467da9d62db2339cadd09122ba2312d4eb160916761e983d51761154e00a8483066216743398625082e14cc278855307ae19f42a784990ad2176c664467d9f262f9a2a9c4f10a660f5c33e854f087a15a41d585530bb631422a9c36509e2153c2b487ed0e5a10f41d6856303ea176c3248553167119f61b284f10a66158ca758b030a9a07d46dd843d0c921fb41d5872d0aa62e72339c59d002a120c19885630ce61c4c3478313082e449c24191310a6619f2347c533001a0f5ca91867d8a9a10f2339c59d0a6600542418331082e19cc0068a0b23820f5c2a6836507560b32339c50529d62d52312c015090e120c49745a987a653222d3c41715c1167600a8483082e2b1a24cc535093114c65428bb12a862fbc1e984988a5f0eac21e452b875e0eb45bc4499875e10f62788530883714dc1d682cc871f153c41f876b0fd61c0ca18948b1ba615a435b864902be039420d43319a12005424184171a0d07d62788fa4819f0f2406486fa802b169c00a8331098607d439c843d071e12641ea854f0ad61fd43d894db019e0e5465544d5872a3342067c54f0ad61fd43d883d5019e0e5426a8c5a819f408c06744cb8c3e53fa24cc73917622edc1eb854d075e15ac2e487eb0fea2e5488c87b1019e0354a7f94db07d2) (ReplayFast.packedGroup 6 0x1a6c0fa4015813e00542a683d70932348a00ac015013e34220c6c3ad0a6e153c1ea818d0ad20b343738ee2870b122469841f5813e00541c2854d286e1fd43d881f485af0d941d58dcc83eb34242228b5680db040432e929b00da0b8a00ac2d7013e270416b809f094e00541ef856303ea130453641f5813e0b5c00a94c5150a0f742a684a711160b2429b81f508f215ac36e8aa30fd21fac1db91150ebe07440e9948b005616620fac09f03e90b5e00a917b094e0b5c27b852f094e158c34d85d28a5f105c88644f78ac6129c00a82d707be13068bb81590e1d0b5e00a809f0982129c04f82d71a4113065e582c907ba13c42b68b5712b21fac29b875f08f23b8c8378c7104ce0584060800487fb44f4416911507f9129e253809f146d129e00a84210fa61e92247c6231a9510f624787ce8437086c146409f802a45ec04f422f86be0ec411742ff8a9a0f5c21e420d8bfe1912071c56329b1027e04f80e314fd0216042811a81c7038c04f82ff01c608342b1871720910836071809f041a007404f80e3041a0034299854f0ad61fac88c84c10d3614cc2a7856b0fd61d7c006809f094d130632186f709aa4102106c20d05ff120c24385a6841b08343f480150fd644643af82ff07be465414a8159094f2a746f58a6685ff0f7c8ca82950a9e158c37b85cb094e1c02106c54f0a6615ac6f784830b4d038e04f89bb041a1a6c00a820d05fe341431c81010cba1084071420d841a027c299852f09ee1302297c20d013e14cc26084830a5e105c550452f841a1bb2260c3dd0a9e15ac3fa87b10fd644645a08ac508162b42106c20d013e0054a4a800d153a1d944e3420d802a027ca4a820d098213de2418757082e2b8a260c54f0b922b42253c5330ad617243f5955b14e9083639c8a9c82cb196c9e741238dea411204fc09f02461304253412382ca048c4f24165813e048c2b187370246027c0b2820d0fd2003441d94310c9244546e980e507821524788915d01663a82106c7eb223200342b1870f0c8613dc3b4848721e505962a781c10fd61d7c3f4883b222a027c091800d002a0b2426185630a62121ca458dd328621c0c0b2816101ca1924ac0841f1d42105c391870f07861a420e2c5831491066641d911522e2228204fc1230b3a048c0068533013e06644f3854d13c20f5c2974199813e1fb439687eb22320834091800d002a0f0436390c10cba1c243458e0107e617b434f81c4813f048c10681c3001a027c2b185470e2606641064547841a048c1e0801507be1fa48ca829b001a151c788420d824608342cec54d0a6656042b4420d824600343f5875f2afa048c006820d02460054a4a86d08aef0f2c14a80d50d95078614a882a831703cc07c801a8247062c091856303321a6c38941999c261cfa0c9c2f9164906361d68199031a526c3ae81930e39066688383ad031a0664a4d418b83c2048c0c58577041a13022bbc4a70fd61d7cab683650aed09de59182f9169d062e09181e1002a062c2b187170e3e167439082768b3b1fac253c54d0a66129a13bc5630e3e14cc88c8bd3016a2c042658b0a8317158c29987170e3e13043908277205a1fa488a8dd328c2062a13bc27706ed13062a78533286d09de3f487eb222a20ec3af948b114250c413c827720ba3d04337818911364c0469744a79bde18dc2b441e183c2005417fc1010aba503408c811b08b61e02106c7eb0ebe13c421183650419078634280150ac6048c17f81e10e26413409182ff0a66153425387490ad1129e3f587f50ebe1ec45dc877f094d0786816873f03c240a217fc1230d0a1bb482682fe83171fa43f591150ebe522c0c581cf06ca2d4a17fc0150b3a034c31c8d050dd2153c15086650a660b2436b90270fa2091c17f8793101a202c1508665222a20ec4509431046e130430895b520491f4698b85450da51bb600a85630e261cfc0f086ec8d0b048c00a83770fa20dca0f0c1e10d0a1c4a3e8c1010cba1eb4010827705c508362a785330ad21fac3fa875f0f62108ca618dcd07562c920f0c315048e199416482a1052a08541e2820d05fe16fc8048de103c21e4a2bbc4f10a9a14cc2b487eb0fea1d7c3d8956d07ae0fa423683ab15f1147e546835b1579048e00a81230a3e05661ef911702b20dd473487d28a3f158c00a81230a3e15da3e6c3df22ee4f44387451f802a0f7c091911702021974950841702360b8c45292d087470a543e6851f07be445c8bb83c107461f4433f91548fa70f0488d91fd05951f3606a83388f970f04709911b23fa0dd473482ca8f7f040432e944e8f5b040432e94f90ddb19743e641238f7e00543d6812315fe15345e9869717a20ffc5cc46978dc615341ef83bf052a378c34b8bb889df1924a3341238dda1eb43df801507be13bc1c58b5f0246226a376c7ad0f7e1bb400a4697a90a0a7e8978ee90c3618ec026829f1e1a015c07c86968ddb0f7c37687e90fd646543af838b052a37ac63b8c790247121c27881228ddb153c29985690ad6105c376479da92a2c32277c54f0a6646543f48def0ad213bc3aa43ed877614cc1f64293a9420eec6cd81bf09e214cc2a7881b0fd21fac3af9119148e07448928db3017e117c09986a10c3a4b0c3ce849105261e341ee87a08257187c09547bf8dd200542b187ad0e1e4f4c9cd83bd0dd2190c831861f0c52)))) (q (q (ReplayFast.packedGroup 6 0x45a180c2cf1fae0c022b2c3cd0dfe497ca4f44b58ce2416219ac335293d0ce61e6863b0b6e1bfa180c301067212142f8903f0bba0f34302932f0c7608b2180c301096a26fc2f8903f0c1a1354287c5dd0c0913561e684d48603040408d8ac7090a1b6c180850f0c1a1814141884e8a1f1214a7443018cc20c0226ac63b00ed12d624289be86732b4c1798ab0860317ac17142cf86020b3c3874301859e2b9c5798af10c3e52041678ae715e62bc430f84d50602204455b864f06710c0616784d5298e2a245798ae715e229c48a78586859f2b2426a82cf15a2143c55386f71b3620b4539911510760c04545948b1b1e1c0c0af84b515d9143e56882cf0c86143c2b2854326f60f041808f11016216744da82ed136d16764da89b108e620b41ef91948acb187c2b2450f8a1e0c0430f8a9d08e620b441d8a7f286219c4820450f94ce187c2068d9b1b42030c4168837222a1cc4980850f0b0e547453c450f90ea0b249c9850f14f1159606f8f79135e03144da42cf859e26ea19cd0630cce419a167cad127c20b3c5748a6d06722acc2b2951d15091596a19883f108a1d7c3b7837b148d0ce69f08a6d2726453c54242cf959e4f845688339059e1594a8e8a5c8acb1034416883b0aca4af4a8e9225150d0b3e568833927c215542c38a630b6221142ac876f1ba60b3c242864714d5161e2aa861f077610346d09165105a20dc061887b222a1cc4a458dd30a8f166498043398c3e01349f083bf07be0a549c9914706a6161c52e83bb081a368441980bb0f3e458c19c82bd0a8e29f22c3d14f14cd151e10380930d4a454a298c779073216f227bc11f0b5d135627b85310a8e2bcc4e38aeb27c2190c26a85828a8f26ec29884f70a8e2b6456a93e10c3e190c2c145478a62151c27b45838e22418a2a3c2f9159a4f8454e453183ae13da287d48b0b32374a27bc9bb159e13dc5628acd05e64e4c55644f79592143c38884f68a1f29fc568853915962b3c4408a67158a187c2658da1105a375c06191152916374c0b4800489ef15e4566416782ce2f2a273c54d0eba1d7c3b3883b0fd620e4a1894ab0ad5129e8268c8e85ff07d46ac424d849a0bfa24cc29b00350bfe00a80291a390b5e63d8deb16c101ae07f832325423be4756806b04b501c61e18545287e1bec31a862f0d4e01c4018410d890e04341ff42b7990a49d4641410d8c46143a014c0290a660adc086418d87320e2c1a5410d821a00a400a8533094e0b5c639410d85fe00a4299801509320adc51c904d27a214cc6938487021a48a43248cb3271e2d640c68bcc893300a400a84990a660ada24cc4991471129e3d787c728f912661eb854d29d612648488b7e85ff00a42998015094e0adc27b8a390a6653ac17f8b4b07564f4463244a7805214cc00a84a7056f139c35e82b6894f0f5c2a684a709ef14cc1d482fe894f12646804479941237ac4ea43958a1a28e20c7c47313b900a6014818f049b0054286418f802a28e2014c395031e14cc00a854d005211e40eb8487049a139c2b387e9107613da126c24d05da424463f4029872a063ca8e854d002a075c6f787e90fd61fb488a87c30eb21434243853324520f0400a8563196647a41a987cd179a121c29992290a9a374ca45895f18e601540b08623244e34a48ae9449017604c423783f909e2115c0cf80ef0052166c3a24395894e0e540c7951d09ce152c29985690fd220ec68784f7a97245ec65644a7872a063c29980150a9a129c6a18b65090e0ffc2b5922918fe1fac65f875f07c603f471382b5052a399429082df0b0e33a2253d51d072b00542a6818f0a66129c4828bc70a66241427385690fd644641ca8bd107fe1034243922917322f4c34b8baa894f342c2a684f1179a14cc2b487e910760f7483794311a4e2d640728649090e48a41ff8cb323fe31ca211c1ef034204521d1c6590d150a4e07e93b10569063e149917b002a063c1498479074603f471382b50a264b448b381250596017408d43a387be36141d185330a9a108c27385690fd64464299890517a611cc5cc44238a9a13dc3f5911907be36141d184228527005414986c3094d0a4e29980150526153427885690fd220ec685890525aa2eb2297cf350d150a4e0c780152a3a0a4c286c6c302c50a4e2a6829309ef14cc2b48adf09831f4c042c0fb01090a4e14987e8884734a42398c7285271b0c00393ef07d62f320c7c18f002a0a4c5a9951d0a9a14cc39c8b5909ce24142b48af90fd64464239879c8527063c00a8293098214cc2a684f10ad21fac3af87e9107603f41f18d0b084614348c044c1aa3a0a4e0c78015052611e62998d0b120a2f1a149c2930f7a1fac3af8deb0a66241439c8b9885270054a4a854d059214cc39c84f10ad21fac3af8deb17420a4c64c4395920a2bfa0c7c533002a13041ca8533002a11e42a684f10ad21fa43f5883b0ebe37ac2998e65297a13dc96a818e89ef37ac2998e65297a184c63f44798a6615342788de30ad21fa441d84791a164cac66e43958a6600541ca84c18a9a13c42b487e910762cd496a8b58872b00543618395094f058ca8e8d0a872b153429984f10ad21fa43f5883b072a11e69b88445a5aa2eaa1caccb31a522f346de874c87031af454a4015802a027c56441f5875e0f5c2a68f93072a127c3d5883b22320e049ea4015802a) (ReplayFast.packedGroup 6 0x1f4a064c1592a3a03220acd28502b10a760aa85cc82b3032414e81591bf217320acc159053b0324a8e83730ba62b64675835f253d032663a80c90bee05641e1914505ee30a20acc18701dd032663a8bcf0b4e17dc0ac80111c260f7c1e18d1f16b6188c1db8deb018a4dc43ae87631a4a46543c782f7051e0e6414e841f055a30a40648207240505662d385f7159a0f7c0ac8cdf0b620ec41ee81c11a3e2d6c3118deb018a4dc43ae87630ec2349441d91950f1e1cb4a18828f082e0ab433787a11a2e0c6c27986e082b32b349b881591a4916c61af8cde8b4f174c686419d86ca0672265c53b149d0b6e0778405032e0b6c0088cb5099616f44b289a90b6204c405d863723b2169a265c94529c2169a16dd3d1209a2d320cbc31529c2004420293d101de132c2a28639179e065c16d856489972d6c4b285a7196911be2a2869f0da5115e35e939d25a9101663a8011080a132c23784568b9b1b0c7b2800688df00442378cdf1bd61d7441d80110e06084c7b244cb98ea0c54a7084cb0b9a442c17a8b1a8b9b2d6c2a483cf2212457473483968a8f0d642654405880a32d2265c3d71bcd11be5ad944b19bd10161758c7487f303740da430b841230a2138c1c110761e8438186b9061504fe23780ff01a6022c08a40ef9a3e343400880ef027e34ac1388bcf05270a54149427185f22e8a09fc0ef002204fc5fb8cd50a8e09c41778c4484e3025c1fc413f81de004409f8613012e0bcc202413f84e2199a077c2710022132c695866701de0bec61440ef81de0db409f40ef8b9a0a840778b5a8b9b0f2c2e680d503b20df409e818a899709c438a80110996358c66a83af0a72151c8488b810b7a375c0e992b52091151e1758c9a89971554333864b0996151a325c0d50796076409e85cd1d320454308821781f6006a09fc217027e18922a3cb83167e0ebc8b244cb8a7615541eb82f319ae24ac30f84cb1b4220b441b80c3222a1cc4a45854703d116b614a913f057a52d408a45a3819a015c336808103750c1e6188cc105e2351a138cd0d04e20c1c6954309988a0bbc66a43078612184c8ec917b05924f442d1830705f62e422d2c1012519168e17d8b1a88df3604191839302da05c4122805727e10c261848c4505ea326a183c1c1060d0c2617d82f9181109c600883090ba609c422bd17b179d09c61e693d10dc609c2077c1c10592259466f810101de02ec1be42718e2e2d6c4b28270880b2ed41fcc32301fe05b40b88586861334ac1798cb4860f0eb41eb94c30f5637942d140ef8aaa0eb429d83d703a61d743b1911510761f14a4581e928620154326864b0cd619c41fc846f08ae03bc3a287470e4a1e8418483070b4a10142d645a38aaa0eb429d83d7298608fc0ef875b0f52030c08f9115000a07a2173cb87042d09c629d82e7075a0f5c1a9823f112a02ec1388df685cf040416485a30cb653841c8821505ce085c1a380190cc1168e2aa83ad0a760f5c11f8fab0eb6168c0ef468f8a0606f2149c2b507c603f40b681710526015c1be46858102006a333cd5b2905085e14a82168cc304fc0a7801a8cb70a54a7091d9225e085e17382168c6f08541b687b28c270bec1798c168c230a5c9f845f798ea0bb465a45d39a560be463a42c5869a1bd416245cf801204ea0fec1fb03fa1e82113c3dd044d172635283b5018d16769d793e28aa7015c97a811c88cf150c2ad8d81064603fc1c385cf22120344065812502064a0c2544441877615448b2443d890a17c433d440b8c9e4d6a16dc3931b010b3e07d945e80230b3c56693ab0021096e1cd8480820f0a442a940b58d7a2a92022c6bd15dd004656682cf002202d456280451591035e2aa81c1087a37d2022d2b714fe197414a93bd15a214e402283af01ae1674a2782db1129035e8ca82e50f5220b4072840b1ae901162aa83af0cba0a5434780450dae110444a87a90f5608e441d919522320a949fe839105b64ac435b928b08cd011632e8045052a16fc89b861b017653fc6d0883914ce1ec408380d70882096c1a98624816b2b2456289bb159a0b3c05a801088cf1a7c34e40b5a77a17242e993e10bee16741eb94c30b8a35dc3d5861b08ce482c05a837925e242c22fbca6305de297a2e9cab905de2a6a2e5c3630b4d02d61d783e9016a1eaa2e4d3bd15a20ebc29c83d70b92172c05d85b11b4235dc3b3861b06a620e4377869f15321b5a2e5d3bd15a20f5c2e485cb0dae174c6bb45cba51e172c30d83530b89174e36b83730b8a119c81045cb842a44dc3bb8daf1e5d17269f08a668b7b0fac3ae45a78a760f5c6bb80c3017e530c3ad87a9222a20ec1e3d2d50b4d004656682cf002226ec5648ac5153a0f1c2e483c7272629fc2a085cb0ba60f242de86fb0dfa039435786a91ba6051c06c876b0d1617ec3af8deb05ea297a2e9c5cb07ae174c36b8de68ba72994805857914dd172e38385c995a2366c53345bd87921bec37e86af0d52051c06c868b0bbe0b8a1e3c3ab2726150ca048ad107ae11cc416883905ea445441d87b107d20f1c0a186d6878f03e4734811b14ee017c4504143878e3ab40a182cb23f116be17589b4860349149fe42cf959a0b3ca0d83008afb1c2c2be430186022b3c2d78ac48b6314ecadc45af85f22a722d3d48b1ba6047c07485f68b3b0d8c5474301959e0c04564458780ae)) (q (ReplayFast.packedGroup 6 0x89e2728cbe80d712dc00e824d044e384c53185370292005455a401d80d6007416e951d19590b7600e806b05ba286c6fc846c85bb00741268aac803b0b74a8e801d00d6336216ec2dd0a2e003428642dd803a0e0416e8a2e87030e0400e806b145237e451c8a0507b650ec4e886bd083228c43848a2d01be03143618f90883328146fc8a390b3a28b21c0c01d0b650b761768a0481b30874ab5401d80d6007406c951d05b90c16272957685bb546c0e2c6c3000e1af468540f796d20bb459340d9803a01ac06c81c51bf203dc51c41c581b214dc1ed81c5001a08c60a48a38838b0f6c06c81bf14120edc148823114724b5441f91190f320c14601836d1b8e07145214231970e05cca34823107220e1c41e8c02834314dc0a4c6bd2a1503669a98d9f13a90076035801d01b254741268e1314d1036600e824d1c2626ba00ec01d02925474221801501b1052600e806b049a0f6c2a680150a6e158ca8e871315b62b5456b80ff0b3a0eec9f186bd09ca2a7c41f884522321f1c25481190de2159c6c083232506033430d846307220e4c361805d034204b42df90df05ba43f200ec06b049a00740a4932b137905262a68015147227044e3844b07d9007629b89c5245200744e040f789ca14dc1c0406b80d603dc6528533098e0524a8d8418898f16b465344b7849a2aaa20dc4ed083503de035814901ee1066035824d157507b6272838081ef03fc19194f502da05c40f682eb05de2ffa035c14900d6106425b80f7166912de20c824d1c26298a20cc4192a3611b220cc015049a106425b8ab488db1b0c9f78006883313c42728ab487c320ec235406b80d60522067c08d023901ae03580cf01ee0bac09f8b2483df025c01040cf819e1b0c00386bd05d604fc63940cf8b6207bca3481730a2a053c1c883870cb613841a9846c80d70f9c2b183e100d64a1205ac6bd1a4d01ae1f0904d049a02d400a83e10646131c2a4806b2892195432c81a10042033a06cc0ff01b102d600a80b5002a0bac7bb40b58a6e2a5417580b481b3158c358872124be19fc94586c322f244d406c841915be141c7ae43e18c260f841268045802a07d4577804509ca2a52309c24d0ee207d41758aa88b630f140f7946901a6087c1c982bc81ef44a4a1580d1019603da28ac1ef029e07bc0b9808b036905260a48a17029214542d8944b143a084c2d68a388b6309344db451582920c2451244b78b6236920a4c4b70a2a184c32b814905d6281232bca1d05d628142d685168c2712dc2d9c24d137116be29985ad8b62304228ac4b7061228c225bc5150b5a12dc0068a390a96512c50e85af0ad216c63f4883b118116be2728a388b5b384c50e83d30b5a003428b89c30d7a30622d6c24d0b5d159601b92148a2b384c51f8a1d03e90cfe6088a38861314d40fa429f89f21f2214ec629018a486c23941ab811606ac2d942418e1e422a11dc00f001606120cbd04120ae10ac81a405f83420c8a018c6110035007e02f8031079a1b8c0cb801f052a52141ef829e803f017c3908031032e017c00f87090539007e1b4823b061a007a11dc36904820e4c887401fa4be1ac432b8e6100ae0c3c041801f04761e9a183c3070c260c220cbc1970e42017a0cbc1970e2d01b6364800680bf01b4a8e8cdf00be00c403693d116b60cfc1ef82951a3e2f3c29d91952a2d0cfe018806d2976337c018806d27a2017ca8e8b5b196a34ac68f8bcf0a7650cc9ab8e6485b7040410282e280db01b40cbc0310a8a1b4c356843d0c720a9410085dd0d0d01b602f81870e3d017e018805f079a004419f803100be4134018805f0c72065c0368d04832f34340188011032e0b6c68f4197827e2f6c5f58197178103be31c8545087a1b4c35680ee887b151435386d281df0a941008f0480bf03bc008805f06e70dac1b94245970e108402b405f80620f340778011048a0a541ef914502023ae499f805f02350e8e2a28564848b34ac01880ef048a547405d93d1196a2f3ca19883f0ebe337c68f8b5b076614ec0e9429d9a560e8c65a424580620f340778011048a03bc008829d00624bb41b782c1079a0b0c0f8811d079a022c04083f7034a49a437f85150f690a7630d829c87470bc4614429d9a5600440778cb503e25474a2c829d05e22e4214ec64f2866210c178872f187610f461a4245a28a04042d641f1813204720f7d46b170e03c207bc2450a2a144c0f881ef072203dc0788273025d00c60188c7481931c24791403180620a7499580c8853b34341d1868f030e46f41eb85b1053a00c2347c3a30022546c2e6466f88d2046a1d1c3a31a19196e0d985f7812e52221d1c3a3237a17dc70980308c6f1974a33403198ea00c406486370e120f0c9cd93910cb5199e04c808b23a9196e65a82e9185118de01883a3830e0e8a317cb8d01c2037492c450581e651c2202d36f29850e8e68684051a3d00c663a80c90a0a337c68f801107861c2431b8b5b026e37ac3b0879f0a8a50fc37d862f0d3e00c4a178c290bf60e8a31bc69b0b99141663a8cdf1a1a141431b8acc8c9b0bac59f463786ae0f5c2d845f79e4216c65ad8de71a3d141666f8acd0a0a17dc2d88bda8bef4dc434d8d248a0b14142e645d385ea0bac60b45b1a0161a6c5f840c9819234aa2d3d28d0c190dce1e1929107dd0c6e04c868e855b0404aaf415981f6) (q (ReplayFast.packedGroup 6 0x28748bd81f513dd061634f91b8829700540c282131c2607ac2708185002a052c1b5835304ae153c0a981b502be0b4c1f9c65114850b4eaaa81de84df366c5eb4257802a45ec12b814a83d7061400a814b06d6158c2884185829645ec51c84e5002a0dac51c835304ae06140f58a32830b06144fb425786d6559a0f5c2f5140d06162a5861707aa0614166418f8a9e0bd40cc9523093e28520c2c3ab180105c638483f282970054891917b002a052c109815324be1ac40d9834d047650a20a5c18f22f600540b8814b2856524498981b3030a135c27e80070c1a0b4a0b8c18f09c245ec00a815309f2140c0d98a390c1a05c42a581eb0ad21fac88c8c2d185630048998b10831f13848bd9485031e0084390418f802a158c3898f41205a40a40c781b302be102412b826f203a4c7482e440983d620c20c7c153002905c67e5901300d2061492a800f262905b615a817102da03f41f1808b012e063a1d0c7e91076230435a437388f2290a198c3d502910a2e29a83bb094d09365a980c918d900561268015046f07bc565421b85160a3411b858504360a2c00d92411fce08e492483a1093a0cc2199c24302350afea5287ea84e708e416d426d8076555a122c26d1e99086e046821a83df130c286418f89324cfa06cc39901b20e82064c3b70a6e074204fc295078a4c7a022cd370912352a018c029006201141de801d013e145c99580c906d6173c205854d07de34a41c883d1179a2d646e7876b0fd6079c0f4856902be039427081bb023206dc04080cd04e50326018824d1595027e0148031008a027c0648a391a5231cc0f78b591b36347204fc045006200a4995818f048a093404f8aa4831f131c0228031005200749958e1309ba102c5378b2d11762dfc2788120813f366c5774029898e0114018856300520dac05483730e1d00a6122802900b62bb2018c0450812027c15f818f1e4600c404f836b077a12dc1f7418f803a131c199932b0a560034503855d07b2153c04f818f222a20ec0f393210e05063e3ae882d1bd6063a199c09f06d60ef42c48f2322860e441998031970e0084045808100610cce199809e8b134cac006852b139227846cd89ee8a5750ec04f42d3a21a0b4a25bc39106651026022801506d62e1c1de840922860e4427c81530666448c0db808b096d102615f8015030e131c20483d9008a4caca1d956913b2295c431861309da105c52542bf808a0afc00a4515970e052ca1580cb01a20b2c33680810365139e22581e6894f139c0e8412187720482204c01d17950cce27c81530a290bfe0458684857f158c1098f9884330ccc0dd404584320284263801d057e0bfc02284090a9e14cc2538d9f0a5616242cf83eb07d9167e1e9853305de5324621871b1aa116260fa8b7e8a57129c29982eb03ea3262253d04d05d631ca204c533081207d45fa440985d641345d040458a6600a41758aa5209a011217fc2191a150afe10c80a1098e34e415f85e905fe0bac25342bf9b3e09161268ae481af1574299838f0ebe446415f810f1bd6074c6428db307da117c06b4031848a00c210cc59f0b12131c00a8219042614cc2d484ed0a6607d43a842198b3e162426383d90a9e005405085b10b5a14ac27c85db0a2e0e9c0a987a907d20bbc1a98627042a1dd404b8ea50432465c31885fb0811189e24f8c3e8bb7005427c852b098e0f642a783a705d6127c64a4589802a084ca9884f90b3e153c26385b10c4e162420b85db0caa0e9c1f6465589da2d822c4c21309f2105c2c4854f0d2615a2328c00d13aa29246cd8a088c4f0054109953107b2061c69f897716c6184c27684171a61184e1dd854f20de3b8c2b4916f089517de6f2844a8a17008428545cf9b6e145a2d9c4ed082e2e722cfc01d0b3e16cc2d6954303e916ce2d68bd28b63367c00a459f803a2f5c00a85ad09f2158c20b871317aa13b424190e682430a441ec854f038215a47718c191f4a14643f486bb0d72194431387a10b3e04843c5458989da34da2c0c5350a6e2c3226ec24d150d102e29a8580825718841dc840a8143028469384c71c2616c405082f30a9e350c5b284431a8a0eec2c440a1898e16c40508e130b5a04ac17984dd09c216cc276854f002a105c6a68d5507da0bbc88a8c37220a16fe04b815f28fd16ce276875489bb0f6433e8309170904ae263812b1a962da426e84ed082e34d226ec3bb0a6a260c1ec854f1dc641bc2b487eb0ebe112c0c3824c8257153c26e85b309da105c1c28d37025634c22d9c4ed082e2d8226ec5630e32137400a4385890e0e122d8c01d098e16c45f982f317b116c600e84c71c2616b42d882f316162fec29b81f48b632c042d884ed082e2f522d8cbdd0a6e00b22d6c213002902860508a388b471a4c6f74549874e1d72263c06b194112de33685a30c21111629a87fb09124eea0f7d14307220dac05483bd03de4d82035c06b096e0dac1de84450a6a00745d5854f098e054c2a4914307220f441a3834b08da087c34f8b8709f2168c0db92ed02be186c37581e68a930dac0a983bd228611b41c884f90a2b17dc89144c7803a11145d58535098e145c27bc3491821131e0358445096e50ec62689cf1b36287a25bc4450a6a07d4656444b80aa13dc0e8444580d632e4109846c88331fa441d8444870300ac2e742dd97660f5c0a485331761) (ReplayFast.packedGroup 6 0x153c2b487eb05ea1d7c6f58c24817b0eb429b83d503820c5400a8187036602f423581fd222a184c88284e10b7d02f618a8015030e02f427081eb02be44143b5875f040902f629b83d50a9e15a4a938ee30fd601543af91072b7237ac05e40d9811206341d6853707aa0c5400a8d9f0a9e061c0b2816b01b231e41a982432b0a0b4c27087a9030a07fa0b5c18d075a0f540438045002a054c358925f02d6086e27091b9097a0d4c333884882cb02240c683ad0a6e0f5404380450a9e0c5400a8187012e06cc4248c79048606e412b4089831a0eb40438315002a367c0c384f90426022410d8165047102f608f80c1017a04ec3a5899f0b5508e617a8c2c8437005410984f903d6057c882876b222a1d7c23582059bd6348a044c045010e005427c818d0a9e0f541098089220a057c3df81eb812e51fa044c3ad222a02220c6c18d010e1efc02241b9905a20dc88a87310409063600a8d9f284e2d4c00a8087284e31b4022818d036634446cd8d088367025c1b686e307921c8492f8dc70cfe1a0c31a86c30722141410d418d802a021ca13836d012e31b42a7815309f2084c0dc815f1a220f740f3911508d505960c282b681b311e4aaa83d50a9e0c5400a8153030e03642b484e123721a7c0b286ef030a0acc41641659822326206cc4792aaa1fa43f587f5222a1d7c3d89105067656141b18c0c808b0634022830d031a0c5400a8d9f047255541ea8165008a153c0c3847903d603640d982e5220a13840c2833b18222cb219dc3d50a9e07fc24f430d85f20bd461542e58a9e06cc2b481fb8a6e2c920d9c7f50f6230040fd83631d2906360b280151b3e509c6368b530a6e08e40c681b31b36304469c42398ac6051c00a421d83d2079c02a811f02761d2c4a785aa82cb011418a80151b3e061c27c821302ca555410e823905f2061415b82f516390ade29a83d50a9e11ac159c1ff0e39061600a81530ebe1d9c3d588392b0a55041a9818484730be417a8c48843b31dc17d8c0083f70bec59741eb993e0bec6064165802a367ca1382130a9e07ac0fd83b902ca20b441b87311a1e0c5400a94270d6a153c88a818724ea2d8c1ee820583ce07fe88a81c103d207f422541fb96d6352c1ff8d3e83d7153c5938c8507760adc63e4045862a00540438d9f284e153c0a9856306da025c022814703d60f54aaa81fb03fe081427584e10372057c2649104840b0be469741ff8fd61d7c88c82f91a5e14d4a7f924f069907ee1ea854f030e11e406c910502be06e42708c7904862c920f5c6b518da06346088d0a836730446a2418d8fd6446468881658ff6343a0a3d4272509011600a8087012e0db46cf854f02a613e410981b902be01141ea9555220a445406c82f9093e34ba06cd1152aaa022624f8c78808b0054a138d9f0426022427c854f02a61ad42b580d9008a0ee40a39197097a105c8cd41478d3e1bbc359882c808b105c02240d9990637bc63e40898fd21fac88a9119220a343c6888b53226631b2043c1fb010e28e40f58c110a6a14cc69140878b6207ecab4808903f6063406c8087222a1fa42a785692aaa10ea043c01525ca0f541b6854f02a644140f4815f01ca06dc0d9816509f2021c21240d983f655a40a38a3901b230420a3c0d9002a02240fd854f028e1ad4972876d0ad1051e0fd9569077a005427c80d903fe02240c6836d0a9e054c2b48239077208144168f490de21a7c30d9197069612f410e830f2336051c2c8423983f613b43a842058656005206cc7e91466022400a836d02a60f7c1de883b222a4654450823901b107fe0fd847903d60cfc0fd84790a9e07ac2b484ed0e9d07ae3f4883b03d6363c51c41eb867600520c6ca07031a0be451e418d802a0634a1d8a32831b005404481fb0a9e063497295690565063600a808906da07ec0a987e9222a06341f383d5220a057c0db84f914720e840a4418d83d61fac0fd9119031a28fc8998a3c831b2d7c3fd889a81b30364355818c83d707ac63641fb8d6200540a9808906da0d446e39197031a0e44187830d043a08140ff82e4837b06f40d984e12b0505c62a7856b082e56a20b5c54f0a6e15a43f5875f0fd2445418a801502e2061c0fd827107aa0eb4a939105220e56e402a811f005602b40a4816a84e313dc63f41fb8a9e14dc2b487eb0ebe1fa488a8315002a05c40c384c318da0f541d69527220a441cadc8055023e00ac056816b82d61d4c2cd81fb04e110268bd87b70fd61d7c6f58bca87e700540b8854d0ad21fac3af8deb17ad0d3e6f5875f0fd61eda0b8c3c906d605c21a6c2f91135095e36c86ee84870f541dd854f038215a4a938ee30fd61d7c2fb414b8a9e15a43f581c1077637943094089802a052c04483c902a6497c3589375069a55341a781b107220c3425e8243007a07fa0c7d48b000a374a044ce130812052c00a849914722e1c0c784ed011229420c7c01502a6063c204849914720fcc1b584e123721a7c8bd840b04ae28747a483a71059095e4f7825713911266272840884df09bc5ef440b8812063c0a581eb081511e629a85371661102e00a84e509da28e463d8b870113022406f85fc8813384c0c7917b081207ac50e854f0ad21fac3af8372881327bc4e489e104af366c4f541eba84e00520c7ce1303d6063c4e582f51399063e1ea818f140227c46cd89fa83d7))))) (q (q (q (ReplayFast.packedGroup 6 0x5245b284f9082e0e9c32a8dac80d7041c2a68b9b175a08145eb806b0ad615a42418bd5082e54ba07bc009021a026420b8147024214cc07b813b0b7a045a09dc4c70276402c62a413b8a8e131a07bc417008a03dc175813b164504860a38417024214dc0a985a905d613946474153898e402c6654147882e041c02282dd05d62e5c8058ba0821b00240a3810d04e6054c17585330b7a56e405d837d04de120c1778c0482a70f5c263815318a2120c3f2415382a6131a139cb3505d614cc594848304df1254a9c410d824214dc08685a905d6569a12bc4ed19e104362a783d7098e043466341478012041c0228205048609340a382eb172e2e742a684830a11051e2638b95175e15342418146849b08145818af915f6120c0358ffc8487041c1028bb117c22e7c035854d011108e6276904e843b55a40fa8b788437086c57e41478ad61fac3fa87b1028d086e5cb8bbd1b362f120a3c75f2b72441c0df81468013002494686370cba1e6c009845b0bd64e020f7c909191906362768b46830b057c0ef410d86b2106a07bc1ef098d0026004810d0a9e03dc5b48c831a7a14dc6f5875f0fd608742b440f7830a043400480f70436063463e805b189d063629b854f07fe32f40c69228843714dc016818f189d03de07b8b36831f153c29b8569005a030203ac07525150616086854f0012061429b818f0436320c69e8deb0ebe1fac10ec56b090634d420b84e51a85086e0c78185021a002427085370a9e086c63e84871bde44e43f49115074e522c2628c7e843714dc164854f07fe03042b5818d870a105c2728d38823f00ac09a818d105903063f4911529161fac3af8537076e032413380c1023d063e004810d030a14dc2a785690fd61d7c3f482c9008a086c0c78c5e84371fac3af87e9222a14dc16483b70192099c015948b023f047c0c641ff8a3a14a4127418f876617545f18139026a063688a81c107ba07f40c7418580122d4a086c009020e2c045cd853717ae1334086410f805a2eb2004c185021e002427284e11a42349c2a486f282d735346cd8d5480130614087818702d614dc17c800905f20f542a784e509da063464386cd1bdd063604c8417191e14dc2a78def031a1faa004c54f008a318c2438def2a721fa43f591150ebe00248824185820e2f440878107040a061417c8107173e07fc2d98ba083ff041c2a584e31bde2e743f58099031b1d7c08bd5bb022d043e08785370a662ddc17c8b2a821f06341ea854f0ad21fac3fa875f0f6207fc0b58d89008a043c63441ff831a153c2b487f50f621fac3af83d51dc6549c0c382f91b1200220c6c107031a07fc5d2834f17d9081629b8533160907fe08382f9173107be8058b3c8277402c596400980aa011413b88f9220e56e4015811f027602b400441eb99ca074e20b8ce8821b2e6c5ee8bd7018a04320e8c4ad291506ce2a788c683270f54366418d820e2c2c0c2c10705f22be20b5c1931135050620984bd2716012a083c10703de05046fc8a38828307bc0838a3909f205cc210804528d6041406e81b5036e0504048837082d3124c27c87330f8105968058a08828f0ec41eb92811b99041ea8d82bb028e05948bd801d1a3a31cc5ac8cb3037e0f6c0834165a2f600742598147aa36051c0b2917b1a52342c6398cb3297a0bb469341658576546c0a380451a3a3374639854716b1054e1ac8de6828f051c0a9917b003a14dc0b284e52a3a0ecc0df86d518da32b49f180c5052220fc3cc875f03aa0c7418b845682cb54746844153828e0aec8bd8b3516be2c945a982ed297a226a0a3c3d703420aec8bd85271669048659582eb1675043e17c8deb19f103a65fd82f917bd039e0a9831a817b18142ca8272810f1c3c9c8406b8fd61d7c1759574808b00546cf80870a6614dc0358315008a00745824087862a011401884e5062a011400e806b0062152c20c856880d70c54022803109ca00546cf80e7017a021c18a804500d61ad4175847881cf00546cf8315008a00c42a585690fd61d7c03583d91dc605a43f4906f01d2039c05e8087002a061c0a382eb021e2dac4578120821f043c0ff956f04ce261c1c0414787b20c5400a8187028e2cc47c98b26828f043c0ff81d103a6244c1c040bd862a011401884e5002a50ec0439569062a00541b583bd008a01ac1ec81531dc6057c05e865b07220fba05ec315008a01ac00a943b010e061c1ec8a3f13a621643094087862a011401880bd09ca021a05ec315002a367c05e804500d614dc2938b52810f0c5400a8d9f017a011403583d90062152c0c3906f0ad2039c3f487eb222a1d7c04382eb16a6093413380c10439021e00a8d9f010e2c9205ec0150ac64cac1b58dc7072219a2043c315008a00c403583d903410116022917b010e00546cf8afe810f02f4043804522f614dc06cc1f517a502f68bd8045002a084c5cc840909ca2f32043c045002a45eca138d9f17362c04043826e811313b42b44087802a509c6cf8b010a6e158c1098bd909ca0fcc0a34045802a367c0c68089008a0c245af4045831a02f40448087008a00546cf821303660bd458840bd802a367c592808981b202240c683ad0a6e0f540438045062a00546cf81c1030e02f40b2823908d60adc0fe818509c2184a0b2c087008a063404480d9017a0eb41ea801502a61ac492f821b0a6e) (ReplayFast.packedGroup 6 0x30ca0b2c5370a9e13b40d585690fda1cb40b285f1185505967ff831f0bc9054e10482f71ffe17d468c406b81d218340a984ed00d6063c61041538a9e33cc1ff8257031d01ae27685f5209613e403540e98c1a0f0ca1d814102a22c7417680e882a350ec10482f716de17d40a884ed09f242220a8cb7d0d7a1b0c8474141969e0bdc587406582a6140c0328009008a05041b78603013a0a346fe8452828305040a8816507620024a1d81070b0207bc10286a522b220cc3cf89df06ba08241948383053a27aa102c14102a2041c4f741ef801250ec0838afe82cb0024a1d8107008a086a0a0c009020e054c04c8503251a04740f7836f171601140a9850301320024946811d03de0dbc0a0917102a250ec08382050435054e0838bc9001250ec0838151008a059427680092876041c0a88581008a15342b487eb0ebe44646f58153043508ae396823a82cb2bf458683b109da070c5824151801201940838709292a4e440b24065820e2f44083806502a215341ff89ea82a3041c004943b13920196032810717a10196004943b008a158c138939106de09cc281856f02a21c3c33483c30a8a0f7c115806484e709c404b800906de158c33483df0f210506111921f26fa0502138c0092876041c17b8af70a9a0ffc5c74065812e0a3414285df23220194126cb8d022908ae1a2822b0dfd092e2a68ed11755090e8a694b884770d74a9e4227a2320e3c51c421993c6031451641858a9a0612102c2091e56094c7fa41ef8132086478f412b81324a3408e80af01c200fc0da84170475032629b854f037a06ec098815f2022032208fc6210ff60a2c095811f1b41030691480c0838718a428c41ab8a9e0afc2b44193a32a36b20c2cb1d163e111458a416597560ba45c540e99622451459a40c58a9e14cc062824a80d714dc2a785690fd220ec6c7818f19fd0026004806b18d9002603580e900121db4272813a8013002429980e900d6041c4f3854f0ad21fa441d8d8f029b0cac51c400980120114083806b221606aa074c06b001201142b18185029a442c90b80d102ca03a40e18193060903a6321871901d2418a0b2c4e509da34e40b28d30830b00240a6921701a206140e1c1650d290616022810700d6002488581ab2a6206142b487eb223211cc68841abaa622f5c6738d3f0a9e11920c9c099029a0774281831b070e0e2c1b8860308a637f4a47945322f106162a5854f17b103a6314848e80d701ac0748a0680d7064c0748009008a01ac0d581c30a6601140c1854f040a1ebc3e3856b0ad2120c270818503dd081637c81c3808a31720d5cc63121232520c2c099029a0c6c0da83530309064e074816882cb053473681ab242e104c065866c81d305942a782270a6603a41028045144e0eac0c986f907aa1ea488a81e901ca44140af883b09c20d64a1293d50c920fea0b2c205020e05940748009079e1b8c0e1855d029a13e49068e6d094a105c20e41ab829a13e424981dd242e06dc0da8389019602040d540f78a9a03da113c0e90012041c022806b044e153c102920d1cda484c12189091459090e1d58cfb06b252a40ef420581d20814004422793d608160a684f91cda485c02180cb0d2a19b421741718a9605c20d9c3d3176d064e1d583d5036503a602280e91472064c1a48205201628b2102c5331821064e08385af13d503a6004910b01d2089c0fa910b1a5103a60838009221607741c3838b01d2011419885350a66402c67d417189ca231a074c04502e203a40c94171aa8605c2074d5430ac61c4c022864320c603a43148204844f14d42f0419385f22fca0b8c193044e0bac0b84227840a0f5c2ce4205977a1af427282b083270baca298bb682e3514c5d94165861227ba07bc3d7059901ae88580098012039407b806b020e279c1b9810da96e1d72035c06b00120394086853701ee374c3b5875f07ba1b742a780891bd6120c138841705ad01ae004810101ee01aa086c0f7021a275208bc5030375043607b80090202043207bc00901ca011407b81bf0a6e0eb40b281170a9e0f540f4876b222a1d7c3d491072b723a540b88deb054649ec5164171822e153c00480e507aa07a488a87a902ca01146c48a04822f041c08b816581ee00240b2854f01ca0f540f485372a4e0eb42a7843a82cb05940b4c1071731059608380f7001204040b283d71b121eac3af8deb0486402c20b8be882cb01145cb82eb098d054e8ac8bee828f45645e94121978652e426340f780120394083804501ee27242a783d503d244543d48121139903de00480e5028e153c07b4147820e2c140228afd00120404805824d082e2c1a090c3ab29360d644e840f787aa07a488a87a9008a040407b8d89164503de17594d7098d00260838009024203dc4f3854f0a6e0dcc3ae875f10761fac2b4876d1b1e04ee20b8a38824303dc29b80090242011409d8a05032628340b88165147104ee004812101ee14dc46b854f0eba1d7c88a883b0fd60e3c88293d50ad2131451c4121820e002408bc04513c618acabe40f78012274a06bd44309da1caa004c0f70a9a0024035810d0a6e022408b827109f2105c06b8c7b083e10840b4848309da3b9208bc5371bd61d743af911510761fac1c78dd3286215a416a822681130f740a48d3909f2105c1d38d310fd20222086c06b0a9a2cdc5b183d90a66)) (q (ReplayFast.packedGroup 6 0x2c04010c0211e4500be299800900e203a4062811f005e563c8be411f801201c4074928d0a660314301856308fa14ba062c07101d2002494680e5027e027c20b80c115fe03145ac85c929762d7a062cb3716ca2c4c27285c906ba2dac23784568183002409580c115fa1c6c08f40c1aa4e0304062412b87ae15341d483592a6a2c1c08f84e50d7a0ac40778b0c823f2bec1778af68213140c1fc410786da198431240e996aa2d5c038809f166a0f6c2a684830a66002409f84ed0ace2bfc3f487eb213620ec88c80310e0a45e45ac8b4505c21084a21834129aa2d7a071c6390745027e32e810129ea513a038c89b00e200241df809f1d3203540ec85c7022a04f406bc053042d027e06b809f01c62cd45af82432885038e06b809f00e2158c263870f272202a41b582f1161d035e04f800901c601c204fc89b00124f4404f80d700b62cd204fc00900e24f4414a83df013e153c8ca87e91bde2d5a06bc00927a22d5a060c4e50061027e9e8951d15fd01c6004918916a6226c038809f0a9e0ea45ab8def11961fd204fc09f00120bcc09f8afa813f00241498afe80e301c444d4087829200c2038c071010e027c2a78def0fd644648888b5e813f0874043c443168901c6004801d15fd01ae1cc833480cb034c04f4031862a00c2029c0cd0c21011609f8008803b0a4c00e4009808a014c0048107287607ec032806b00e228544f0854f010e0fb488a883b140a44f441b91190f8e15a41c780e8810f014c004943b00d62732038c10700a60024a1d806b00ca07ec0228c9518c604ec5cf406b801250ec083807100a60024083943b00ca01ac0fd8087008a061c06080d718c2240c59485c907f9035e2a784830ad61fac88c9159008a047c59140c180a6019463c406b80d62e72043c045192a318c5cf8c870a9e035a035c045172e2be45d38b9f0906153411c406580a60024a1d81fb020e01944f083dd00d6021cad5406b80a60194004943b020e27842a781fb00d615aa032c00900a650ec0fd804500ca04240608099082e493427b812b191d04261e185450e12525437d93910d4e1ab4084917904024074833824905a22ff2060c0650a9e0024029943b03f613dc0a08c89190e0304645414180ca014c004943b03f613dc2a784ed0ad21fa41958c728257325c02d8c54818313e42d140718a0604aa032c16900a70304032807100a614dc1ee8087882e08c2038c05300ca002402280c100e250ec043413b8b92089c8ac40878a6a27442e4813a80e30304004943b13ba014c04380090e1201c2062d30f169503060298503001250ec083812a810f0024a1d808713b60024a1d806500a6021c50e89d9090e426c09d40878012014c032943b0132105c043924d113614cc24382ed21362cf2043c00928762d5a029c06500a6021c0608a4b018a37ac27084e50eba0e9c51c40e983a228e2060c065010e03042a78537030e03a408fc53709da0f740a540e989da1cac89e40c180ca021c02980c101d2047c0a040e980ca021c02980e9028313b40628a5681d30304032854f010e14dc0298009020e01141e187090a8a1bec34f84ed018a08642b489fb04561fb2060c053147a021c0608064810f014c004943b13ae021c29a805300ca153c004943b008a03a43f5911922b22742074c56b09062762043c087001250ec0748b5f023f505400440e98012014ca1d89dd010e014c0048045287627440a889ca81933e2c7fd4087801250ec5aa805300ca226c27684890ada01ae3f4851b0299014e032854f0012032429b805306de025ca2c808729e9014e03280c9076e14dc2a7811f00a601ac0a0876b0fd615a4270913d0d4a20cc41b91e10f3e1cc409882670176046407281e503d2057c1bf81b706a60594194406b8192014c6cd811f008a33c2029c11f001201ac02280e900a6054c80481658412308a0a9c7091a35014e08f8065019201ac0048045040e014c0848d4f09c20312074ccf501d230720a8c2090211047e08f80c882830edc3af911904ce0aa4378411f80ca14dc2a784ed0ad21fa43f591150ebe0dec13340e9a92a0ba426340c9801250ec5aa800900ca153ca1d80e9019214d42769443106e1f1c2b3848316ad0326035800901924e44384809706de0194a1d956916f2120c84d82cf16fe5164a7a80af053d03a6035800901924e44384943b008a03a2064c009287603245aa410987861c24a0c40c989da00240648109023e14d4032854f28761a94a218833106e1cb43e38567090608ec58b411f801250ec5af4109801250ec02280c901d32d441dc818d03862d22064c00900d650eca4a8b1105d22cd2043c0bb01ca099c3ae875f222a1fac0f2856902be0422035c0090ac601ac043806b012e00241b780652876158c1e1866923d20f440748537076e03240de84e1026206aa074c89b05da2cd2035c065008a01ac0748537076e05040a88c1d186e047c61c4151818231246cd8c3c818314dc2a78489018215aa0a0c06501d201ac0c380450ac605040a882090e1e402402984e1031e05aa0a8c3b70a6e153c67a8cf30ff60f740dc414180d6158c306870f0bea4172074c06b001250ec074959d030903a602280e904460894029800b0b164212074c045001250ec0a0860d02a101ae00480650a9e01141e185450c1a504c07483b700d6054c0b28c3707fe) (q (ReplayFast.packedGroup 6 0xf849f140bd81160222050c5b520fd021e04393c3014200141eb900b16f645246af40ada96210145fc40a1800a0f5c0c38cfd128a340c6338b4d0d7a15449f1883f108a1d7c3b780a1027e2f02050c3bb0a7a0f5c2738d748113015c08e4087800a4fa400f4085800a345a038c0050481016e0028a3a80ab00146864029800a337a006c005001900560028f64801b0c2c63a4009a116001601480150012003436181630012001428b404587aa06ca018c6bd16b100be40f8636805b18dc080928d103d00a60028014804306dc0dd808101b9001601485a50009007600c8106800b00a4002801d098e0f640178537029200c420b8cdc803b0024002801d0052105c0108031177d001601480050a9e00bc29b83dd251a07c407280bb03d2492c2ea4005805a0014014951d00a900b601783b30052026429b84c309ca00840d5846d02620f6428193ed1dc50086002802107b60c4a010c00509ca152c01780210a6e4f8c42287c70ace54745e8848717950016010802900e20014263802d0062074c179841719fd0016010807107ba02140028029008a021c02d854f005e14dc0444087882e350a022c417197d001601783b30a9e061c37c8359008a1ea43d581df0ebe0012042c071005b0f7401640718042002403884c7010a02841ed802c810b00745e182f3177500b60d0802e804300a404c802f0a6e0024010854f005a52ec08e811b0176039404284c707b207a4837876b09ca1d7c0188788810b04342ea402d804200bc014842707ba00b404281a1006207aa042c021010a00b41ee802f034200c401780290a6e07d420b8d00805b021401083dd005e00a404c802d0a6e052420b8d4512f60ff2042c029001218e42a2843d0da61ab41528201268100b61ac88b6804300a40048099005e02b4042811d017600b400e8021177100b629b85d50ebe1d9c3f58839182244f40164085815a00bc29b8009017a00742638087010a07d45e240bd815a0024014802f027e105c29b80bd175a07b45ec40bd876614dc1eb914902e22fd2056c009297600240148099005e14dc038801d010e0f5c2858149082e2efa043c4c7177602161ed808680e30024014802f0a6e04fc0388bad07b6105c0a48bd880e3002409f802f076614dc1eb817100ab105c5e640458a9e0f54038402d9a5237e45e9402980aa00a4004802d052600bc68c8bc90a6e344c24383dd029215342b587e906563452016c029005a32bc02d8d12805b00a402a8d18805300a402a802d00120a548a38353292e0f7c2a68293005e14dc27680450e522f4424485670fda1cb436f86b70d7a2f34080855d2762469a022c54d0a6e064a016c54d001200a41498055005e14dc0c384ed005a12242f885670fd21fac3fa883b22321ec40228085015a0f746c7814b19c634a41738198815b14dc0608008808b01542b187170012417430684d5017900b6276854d00120a4c0178537030e15a43f587f522321ec40168085008a0f740a58d2e808b2f740fa8bfa805b00bc29b854d00120a4c2b487eb0ebe1fa441d9115030e2f441ee948b1b1e374c0028d2704263382014c02900aa00bc0c384ed2a3a01142a6853707ba3b8c837856902921fa43f580310ebe0014263802d19c10116276802f0a6e092c5e840298a9a01540178537030e13b402285690fd21fac41d875f00520f74771906f1b1e00c400284c701d200b467640059076445429b81bf076617545f181fd015a00ac09a8004805315342b487f50f621fa441d80bf29ae23040148120817f043c5ee4055813e03140048055297602fc9db802f0a6e05240188cdb005e4edc29b81491792346c4aa83fc817f547402ac0c5008a02fc017915b0a6e052401880c300aa33940fa8cf480ab14dc0a480551a6e25c41fe40558a6e07d402a8d4e81872f540fa8be6817f0314022802f22b6002429b8187029200c45e480bf19ca131c49e8cf10b9603bc60e40bf80122f248ad8537029202fc02a8d12817f000c699854501de124c36980e30d320e7c23d40558a6e05241d6854d037e0d64a6b823f0eb6077ca9a80f70f5202fc061813500aa49dc0fe85ee818b027c004813f018a52ec06c802f030e13b4263853707b605240188ce302962ee206cc009027e00bc0c384ed0a6e15342b487e90fd6445441d875f223217545f1913d028e04e465c896d0212348a062c0c50ac603643898009027e00bc27684c70a6e15341ed8f090ad2052432487eb00621a2488c861b1b6633bc0748bc4818b0364004813f005e061c27680c50c360ecc29b854d0a3215a43f487eb0fea445441d875f0f6217545f194d7027233145ef8d3f130e042605f83c681d3131c29b826f0b52120c271803104ad036606c84ed098e002409f802f0a6e15341ed856902921fa401883eb177103660048639027e031601784ed076614dc0df8009030e15342b487e90fd61fd488a883b0ebe1ec42ea8be329ae02ec01581350582466c06283dd1ba6522c6f280ad000b0f1c00240c5975a2f5c96a8f8709f22f62060c0d917be48bc5dd4085805e44f4a6b8d10805f0024325802e80e30d64a9a402f81d2002420b813f251a03940178b05261e2dca017c53301d200240388099023a033420b8085013e04fc94680e5018200bc26380c5021200845a2410996ca4b54422876f113e057c08440c595fa) (ReplayFast.packedGroup 6 0x5474081c3d700a903ae02e80290122004402d951d00aa0f5c26580ab01bb03fc0884071803e016a02ec05b00ba0244008805b2a3a01c402d951d00aa0f5c0aa802b003e0374084813f041a171206ec0dd00b6547402a80eb0f7e085c0fd40eb80b603fc08c805b01ba547402a815501fe007c05d80eb07c6514c32e947107320e2cabc95910f5903ae08f80eb03ed037602d951d00aa0bac0b840c187561132048c4f90122157c4a34091a8d6041408580dd28d20e44a358103018205cc6fc81b728820dc404881f88207042c082817307f10306060817328d60a1c0da40c1a8d62e1ca8d833703f202446fc81eb04020bbc095402b805654748bd80e6805745ec0ce951d03ca00ac0d88124805700ac0ce81e50c3254748bd801d002206c40d1818f028210341da8137106e1cc40ea8d81064602ec07f8053070e0e4c0818115057a030404694b4805700ac02ec05301fe3604191839302ee05e408192d30b0d00aea8e819d22f60794092866500ba02ec01581bf1b41049608681a3037611040a0405daa3a19948bd8323003e017405c8215043102e61e282c10a620af202ec3c5003e049402e800b029e060202ec0f10172045402e801a83cb079406a82b901fe014c1918417022a040c04691a483cb385c28980d5057203fc21141bf85e6043a0d8c2f303a506a60c9835502c906768bd951d003e04820cdc3431b6500861dd8211004106563908377058900862aa802082fb150419c417b9fbe05ec79c409982fa02620bdc1891f8505d60ce8b7e819b170c11640b9852e033405c845d0f2d05be7fb83fc827f007c0f8413587ae0c02016c02d05f60bdc0b440e781ce05a417981fa824306a417981f681fb1c3c6e840e785da0be408640d98cee43da063cdd129c900860df861f0041030e0b6801f02f502fe0988db4817b02f462c8629199d02f6310861f18a5027e3b48e0703ca05ec31181f4813338146b681891c39024e8138f39032a3f0a038c1870411013e00f8718805b05240a882f9026900ae08f82f3021100861dd840d1b6a3684416802b222a07f40f3859903d1007604980210c96013c01680710132027c7528609109e177c30280bf02360b3c00e80d6813f0264016802100e2046c08080fb22f2052c40c9012813301c4073402d8126007c04c8097005a1c64109408ba5524a2a016c099012e020402980931d320084016804f04c60f14038808b24820d1c8cd82ff255e08f40a581a7257e021412c86cf085210d410d90b2804301c4029802100e2014c0ba866d01160a7a049c0530126027c0ba866d02de02f204fc053012601c40104093877e01c41f783910152192ca8e801f0e1e06e400f81c301fa081c30c83bb0b92031c9e6802880e306c409f864b00e20dac00f81c3037200a4061820680e3027c038864b0362013c1b69179027e007c1f28713002a1b0c0a590af1e4a094c1248f6b212a026419782af0126036204fc09f00e306c40cd801f00e204820d2c6c50f0619c433c90fe82434244027410f821e187c090419b803e0db41b58719029608940cd82450b4e040410c419b844a0db41b5801f02961c64029809905fe069430695490336127411082db043108961b6917084471c4c34641b1836205d40d2816f0111084e306821320b906c60d8805309f206d421080dc8363157402980990102025c17f92690362126ca2084df06221b02010c4f9004108761c492d8843709ac128825d04d240cc8068ff9260a3cc2002c005233908660028306842f00142e9401f800a007a008c0050021084e00285f2841b00146ad4209800a46f2103c0051a49081600289648403001451041fb800a315a0fbc00519ad07d60028a5883e300146b141ef800a35720f6c005170507ae0028a4483cb001452941e3800a12320e9c005196907460028d1e8387001469641bd800a355a0ddc0051a8106e60028bce836700145ed41ab800a2b620d4c0051a91068e0028d3a834300146334199800a33da0c9c0051585063e0028cea831b00146814185800a2bca0bdc005142105c60028c7482db001464e416b800a32420b4c005190105960028a9682a7001460f4151800a30220a6c0051721052e0028c28829300146184147800a311a0a0c00516cd04f60028b74827700145a64139800a30ea09ac005188904ae00289fc82430014666411f800a2cfa087c00519a904360028cc0821300145c04107800a34aa07ec00502122d4c1d780fd16b22d6c1eb9401108e1ec408385011d8e299a084c00516b61c34002882716b5041e0028107236e2d6a083c0050a7e2d6a07ec005244a2d6a07bc71127321c3a077c0af0226532a075c3d703ed03a614a94ed227d038e345868908b2083206cc2d9251e1a2434686590c1503162dd885281830e1c97540bf878a0db4a67886b107a17ec187817a815b00142e640ab800a2d6a043c81f00f311dc99e404f80aa0096002802527863492012c0052786007c04382a10e2602b40f180bf06b2030416482b501fa389c0b680150d863edc08a851d0a263dac864804f05ea06a40d190fd1faa13a401280790e6a1d0c07580ab0c5d0306002801f0182001478e82eb2962335a05fc005003e340c1eb859d19ed02b6002801f017e02b45c18b09018718642e440ad87ae00141ac86bd01590306002864c817f00141eb8d03169a)))) (q (q (ReplayFast.packedGroup 6 0x29e9bc83870a86076c2ad80f1014e0cb2060c0c11a4104b6a238010812b150c70b8c9705d6334a018c1cb104e00c404a90910e0e384c0c18555024e0394a2386332a6d049e08d806f02321554709853f0ab250844a384e10c66004409d813103be44240af838925ee01841654095812a049c5d985590c8e00ba04ad091024e0bac5d04031904e1c1c29f8b7f031e04d4583917b23ea11842e88b3d09c22dcc29c82eb164a017c2548d8106460e1c1c99283025a025425f869f0062209209ac8270aaa07043838b7f075e063c45d8559128e29bca4d813503be50943d487ab0d721aec0b08649222a44646e98b7301ca14e424092b129fe1154351861d05fa1e8a0c7c35306c60d941ac8b1914de50e45a541438a86050a0c5cce10c46339a0c2c1d704ea348c3108c70828305440a090d6806b3fec23f80351e9d03e621f84af01f210920c0d0e10e823fba015c02b21b2439c0a88f60805700ac86a81411ea500ae06780851eb500860158021037102e605d8131042a02e2010c0ab003e070c1ee802103a105e606a865e82ef019c04d417389f21404056416f8bc611f4126842482d308248164025802213ec0124167822628f20b2c2cb242d03360a580cd02d20ba4086415d884e078a03ec42700f90216218808482b710cc042415589e602120a8c42d0109053e21580848293100c0424141886e021209bc4e9010904a621c8084822717c4042409f8c36027a082c6810bf100961f3802481d7044c2b240c58bbe031206bc13f2a7d034e17682f9197d033e2148084819b085c0fd82ef02a102de0388712814702ac0dc820502de00a204dc5dd011f01e42124065811a020c00d404b889e028a023c19104be1e1c7f6403980ca034c067806501a6012c01c801f28060044a0d851f043e011a025c03906a6019400f80d328060044a0d80b70a3d00e603280d3009600e408e404b80ca034c025803d0239012e00f83cd00ca034c9de941b28060334160821d020a012c047809b06f209b437a857a819b034c075409b810a183404d4047819a011c0ca40cd82b6012a04dd01f204210ac8124075890a0212032c0650232035c032838d020a1b8c094801f286a026c37a863b020a03342ac93bd0dc601d204dc01f00ca047408291b7019a4ef4160809b00d6028e140860c81370474228806b84163484035808ba08219e482b406b8cea053a032c01f020a01ac8db80fb06820f34032822d0dc6128423d406b8282007c1e68065045a014c08291b70236026c05193c501020bfc04b81a700d6022c097409b803e050403280cd0ab24ef40a4809b0c8e0044042860d026d026e0a480110236050400f8065019a4ef404d808502aa04de09b814f032d055600f93bd020a0ce428741378bda065c33a81371f8210ac7df413799c204dc44d414fa06640fc33b84631a41052600f83cd00ca1ac41164141803e04141e6806528b608b2032c61b0c7601340328141003e4ef47eb850f0dc6007c2ac8105236e3f5c9398475010a17c425a903e8283007c082857b0dc6041400f93bd0ab2033431d86f500eb186c02684bf029e149406b8074810302048f34065803e04142bd814901ae019400f93bd0c76033408286e30dea12fc292814082930194066810502921bd40a7c497097d0526a1a801e80eb093c03a40658dc6007c08293bd0c3601340aa8011029204c469080bb236e017c270889b0a76073c3b08759029e01bc712819f00ca018402b4065a55e01920a7c04d029d05568db81ad029f046c09480d680bf017c2544149819a007c45486f50af105060ff8074819b0f3400f8fd723aa033420a413f820a150402d413b87aa1cf2039c073010903ce07981a9035504ae25f84011cb9049e15d84668247048c82041258cea4172087c5570ae903ce079836106b6063a079c14906ae054a042c085244a03ca060c3d7018103e6828841481e71b0c00386bd1a29031e00e805a8153043c0fb400d801a00a2050c0710385024e0dc805d80ba02b2032c35f19c1009e1e192a280330f7c00c8295228e009c21380030afe14040498375225e01940c58332812700648a3829507be04aa013c019052a0f7c013917d0249009e00c914727c20a541df80a90e1a0f7c7da8027244a024a013c53f09fe191c9e385210a460e9401384b9024e23fa013c41108261f7c01384ba81274e4c0bf8237080e34647ed86770cf219c47ef8fdd01423f8200cc09327860f7c00c838b0f960fba049c019053603ca00cc53f2782031c9cc8093003203ce080879a8127489406383df1f6a02a4386812525fe04ac9c9817f0022190c079809315220d7c1ce40f3813602340c5881f05bd0366830866b01b1031e084853f07be00fc06387d301c20064079933f25fe4f040ae40c787be03e45c682df1c260f0488b81dd283902a605483df07ea031c1c5836f0249031e1ef80c707be0fd41c580a90257040411a924c824b0f7c0808332823f059c68e411182220d7c1ae81648223054c1b38192821719240cd410982020462082c541003d02fe10680be81d700ec08e40dd81ba03ac85d8c3e81d7188410740dd9a42302c3148c48812306340d0813b1b36066202ec05d012201c402d951d00aa04140758185031a03740f684cb03dd03ae02d80dd01d6041402d951d00aa0174048819900221b9409e410580b6) (ReplayFast.packedGroup 6 0x316a02fd0f5064242f2018c7111ff63e347c2832100620162013c5b70b6a009a024c0490b6a16dc2ff80278e1e009c38b40598e223aec1ce4047808e005c00c9020809316e42db88fe808f17fc2db85b50b76006400b8ffb006a3384022c321208900d606b934b221e1c42011c5ff020e005c2dd85b70c421a940d0919704121c3c1f84017808e01242dd80191ff60a0c2dc85b7048e48c40118f4f21a23f3400b8fec8047011c02484e10b7600647fd85b50b6e18042c58247004600d48788181002e3f3a01ac0190b760a0c2dc80351ff6168412380448047011c02485bb00320a0c7fd85b50b6e3d547ab8f29054e0c9c011882e808f16ec00c82830b7200d47fd82790b6a18042c785a1048e011c02c8f55008b3ad43bd87bb081e008e022802300b5016602380852142438475a87730fee194c871847d1f5e38ac2eb881d21c9011e86590cd1e9e427475a82a70ee61dec3fb873b0ca6433c23e8fad1c564dcc2eb90d324e2011a024c4ab0c0206bc02f800300b2012202fc4d1254d016600c8e428093006414185b904f216d42ff860102ee01244d682e30236410402c8a3d0cd6433a02cc2830236016c0118a1e809311d493940178312005a011c045004616e42da806302fa037c10540238a7e1804022804904f217fc01181cd00bd008e2ff80450092008c13c80190b7616e42da85b70bfe18042f680590f7203245118769142a2c9451e810b05c5017e001839b08f613640bb84db0e22043a011c543004501262ac8279003216e42da85b70bfe18042c6858b06de0da402487b9077e01dc02c848b0cc6255c23b9041135a28f430f8a2480b3036c4548818809316ec2da85b70092037c064809f142a0c645024049a6f64e6424594910c1e463403d8818808b180402f801901020db400883690b6a016414183530952026c1e2807700921ee405d85b70b6a035c30f8d11008a025204dc0810c02017c00c85b70b6a035c02c8275009102562db85b501ae34442dd85b90f724ea406a81311aee2c344548174810318042ff805f06d2000c2db85b501ae016400c85bb0e3243cc77e861f041a04846d18eec80bf18040a48283003216ec2dc85b70bfe091c7fd805f010212f400f92310e1e1122040c01900b20a0c2da85b7010243c433591d721e9020630085ff0b6a006414180590b763fec02f8131003e020404d861f041a063419280948137000c7278f55010a438408d84ab00f1025600f87b901aa02ec055853b03aa1d9c41c94d30385017e02f808080930a0c7aa80850091020630082cf103101be352867280bf16e42db88a880b317fc30082830b7216dc02f811a8093393c001828321e601bc87040198b7216d42db85ff0c02162c0018019020e348451e8049019e118c0a88e4f00b20a0c7af8f6900df15cc08d82cf013501660838a3d08c6016445492be80b3393c0a880cf00063d7c7b482650ae6021c08d4049803217fc3008a3d020e000c2dd85b90b6a16dc123806f012e0234041828304f600441638155206e4afc818923109a6012485a90b9212e41ec7f58573054e01643938821216d01be2ff8019147a046c30085ff0b6e16e400c805f820e22a41cd40198c0201d40e8801900de017c30080750b7216d433b808118e202540088097023611f41cd84fb028219c47b3409580ea17b40aa885505f2339c167814305da2d8c65e8da70211020633b805f0c0201d42dd85b90b6a16dc150900120be158481a40198c0201d42dc85b7003222a40e84031a696443a00cc06f2a3a017c374860100ea16ec2da85ff012a006409e81bd01020f040bc81370022141c08f817f041a3fca00cc09500de180403a85b50b16163c35f88270032029c35e8030814f1af45b940958c0201d468e805f00de1ba430080750b7216dc2ff80950102004428394a1033212f41b4884f017d02060408818812b01bc2da86010b16163c35f88270d7a006606c8019020901be02f85b90b6e17fc0378095147216d42ff858d0b16163c35f86bd20c2027c1df80770cc6036204ac8a900b501be02d853f0dd2008a02fc60100ea16dc02f806f00b618b452b406f8c0201d4037860100ea017c2db862d1a4501fe2ac85ff0b1a162c046827b01d6038405880b30902198c8fb82de80bf180403a805f00b601be00f81ee80bf180403a805f1486295c2a0833905f2283202fc5b50c0201d42db85ff0cee017c6888039045a31f41c3838b05da32f4080866f05bd017e17c8c710072160a018c03102b2046c03087d30063017c03785431c2e31fc018810101a5017e03780312842046c02f86490c9e32fc223859680bf01bc02f8bd90aaa0f740188d390a86385c63f86230e0a210c397807f00ea557c17b8c2e80ff0bb417b867b197e30bc156811280bf150c07f81f300be4422037c3e700621994a0b871100fe00441b283e700621994a0b871128920f5c098942109c2150c70b809505e63154080811b00de1cf41d48e1318c9025617c803080ff51248ae8081072d00c6018807f27720712018c03100ff029c6b0857d1a860254065944900fe150c70b8c971c2633841d8805f01f6049c5f940a79a4204b47098ce106be150c70b8c970d4a11cc06088331a861e7c96887d3026208bc1678c40812b384c670854326f64de40ed8d43070e0e2c0a28157014e2fcc04a847129ad)) (q (ReplayFast.packedGroup 6 0x86004867f002a0084006881f0fce0b8c236402180060054011861b009a01e400a80670006008c30d804d147211ec6df8162803f00341ca4009803e008400487850bba179c30d8054803f0054011861b0006013c00f4055824601b481f401f8012007c0b3903e80a3019c047404f809a0144027811a80a303ec047404f801a48d2025d2bf0736046a00ac02b00290126160820b11f631c2023d1c701b9001607c8004808b209c0024043a812001201ed225000900d63238004806715c4002403189f60012016c559000900ae29f800480531c1c00240238ae60012010cd6b00721e1200ec01d00423d640a78f628043056c0a890ec803b436c7a8812921a5006627f8004802b46dc00240138af60012006c4f5000900260168a36800b0054002800d00110016009805b20460074006805b009e0074006810701560064009800500e2049409082191b4202e46da401d803a0034083802100b5007601a805b00e2003407e839300260f1406a81d9067a20aa00cc01507be01c400680fc80270014006810700e20834321808a800b004c002801904f200d2009c005003209e4009804280330034038870f000a177c0098019001a03148d1907d003a0dd41de939b2719007600683f12206044400e40198026003402d8023003203cc027902c8033008c00285df001a181c4278018804700a4011800d000a177c062907d1d7e0062014c00d0431008e0098378803f183400b860480270014234800d0bbe004c00b860500b609e400f924d2321007e034801e8027005402d8005018e11a42ef94a724aa0454009800b27d500160028023002a00a4006860d006a012c22883f7266612f2011c00d002a008c004c0570011008e01180150052003403880fd0056368a014c0290009008e002802300530a0c01e40238062015c02240058bda0034083805b00e200a401e8023000a074c01983c1008e09fc0bc804905da030a024c00d020e012429c82ed02d501261b7801106d20d4c02481550982016a024c00d020e01bc17681a0808f00340838071028e04e4015861f1c2601c40a3800d02a652bc8c940338052052c002803d06d2028402e80a2800b008c006810701ce008c006810700e2048401e802306a60034083805d0066186c02380ab1b6620b441d8005021a50cc0d9400580ba00142e240478b6a016c1e580d500924ccc0ec4033816e011c006810720c60bcc0194047801a041c77881a2804700f402d8051004609fc0238da327f5011e03881c302e2014400681070c42015c831402380ba00a40a68071028e00f41a9800d00aa50c441f911900ae011c6d980ab1022008a02bc00d00e21c3a02ac4ef00b501462da800d00e20144459863f0c2a511400a4051801a01c4a6c801480930034038805b0c7a0a64415404780e2051c00681070c3e04e2022c00d020e418c33b90488087003402d804f02d100f600a8035801a01c49794033801a01c40544031801a01c49e5402b801a01c43c2907c80530034038870f00a1003600a80a100b6003406380ad012600a41de914306d60e4428a80ab1b9e20fc3b594311ba6192407290710f3500a6049800d014200a4055853d015a031c038809109f20e9c9ef4029a8760052006c0930022005402d802b0156384c3e9911b212200a416780bb001a0dd47b8402b802a028402e81cb01460ef418a855507ba0704050805b26e2081c0e88d9b02e200ac41f876b28621c0c6e9948b0c921adc072815f0842467c957820300ae0b62015c53d07761d7c88c9301148e44946d981330176117c350861b0f460b0c248828f0f1a1e62011c05b00e21c5400c83cb01aa008c07490c6802b02dc00a401d80e2190c10690c4802b005400e8107014201740e885390372028400a8055075e082408183e90f521eac41d91190de2186c9df8688803b074402a8209020602841d7913b2221005602d801d002a041c02a82f902e1005602d801d007a016c00e80710e2600542ae802b00b601c432e80e3281900ae20b805b012e0074038802b04461a2c01986450b8210842ec402b80b6025c27c802b004e4ce200ac0710e26016c00e80150d8600c433290fb006a00f602d87bf019900d60c3805b048e025c7b5803502a204a486f91011032002c956403582ba4cd403e4031802a016c03886c3003a190c1069060804f00f4013402986be00a2016c0751479009e021811c804b01cc79582611e6d008e06a83cb03c215dc3be81d8803f027408b4019805a041a00bc017004a209a00bc5bb00323fec01280170b6a16dc2ff805b21e643e485f801f054e009c104801d004605b2013c3f1001100962da80192082005c00c85bb0b7216d42db85ff00923fec01380310e22018c0be803501ae037c01280452041009602380252041011e0c58c5e804b0d9401240358192082c6384031806217fc1df809f00be17fc2da85bb002e180400c80270b6e18b401883bd00b23fec02381090069017e2ff85b50b76005c3008019004e16dc3168031077a01641df83c11ff6011c06f807f249a00d6082866b00bd00c62da85bb002e17fc01385b7045a1c449d281850bfe16d42db86010032009c1168711002e16ec2c580350062037c03f8b8d23d21e5201ac5b50b6e17fc00c8027045a1c442dd8ffb008e005c2c6858b055600d41f7805907be47dc02f864f017a) (q (ReplayFast.packedGroup 4 0x2bc00284af094612c4033812a800b003408e811b015e00e4a2480e1171a009c212847d0b16164c2f380430c8200740d280b48003009408d811900c200dc00280010c1a005c2874005a5820012000c025023601840198481023202cc01b801b2516001c01480e10002004401881ad012e069c212812f2a921ed42c583890451000608d8119006e01840c380a5048e0a840d292970012368c8c0871107ce45e400680ed016a4184181879323323ad4751800121b6427c12a90dc801309f410a8ce106be0022014c025023601840198481023202cc01b801b028a03da012c02f005203d407d80330046000c23b802508f6071c296804d0b0a006c01f8031103e096c1448046807f02640084025805e00a401180030a52008401180030a52021c0bb80fb099e03fc07a8007003605cc0b280111f1200fc077804102f60a2401280dc807f009c003806a805f128c0148023000600bc296847a805f03d407d811d007e006c0a280e08053001c07d800f01ea006c1a080230006008624b847a801f003c2a94007802a00340034009a04240940a7901e800f000c00a802300121a0c014867f0042186c026881f005e013c91a8061252e421c029800708f61f9c2364007800e125c00d80650076471c613404f8c36013408d80fb08f6014424b8089210d) (ReplayFast.packedGroup 3 0x1007a0e52000c00d002a002c0028045011a020c0118003000e01940e38009004200f40258011246a000401c800f0f35001e002804500060054011802d039203d422d80090901001600b811b08fa0054002802b0026001c00d4017807a012a007d15d079e032ca05400b80160052006c02d0069002e00f801902e6002c00680610149003600c8045000e003408d804b08fa001400d400b802e006400680d1006e012c00c8045000e002c007800d000a05bc00dc6870001005e00c81730466009c08e803b008a001c0244011a5520044003868680234afc954868a8013018439392a8800b00e409f811d0236)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35502 : (runProg 6 (evenMask 217) (s35502,get4 s35502 0) p35502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h27 h60 h63 h64 h80 h88 h91 h99 h102 h103 h104 h106 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s35502 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R (R Z7406 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4797 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1712,(R (R Z5315 u27 27) u91 91),Z1712,Z1712⟩,⟨Z2670,Z6170,Z2670,Z2670⟩⟩,⟨⟨Z172,(R (R Z4073 u27 27) u91 91),Z7519,Z172⟩,⟨Z1031,Z4926,Z1031,Z1031⟩,⟨(R (R u103 Z2027 103) u104 104),Z5459,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2871,Z6394,Z2871,Z2871⟩⟩,⟨⟨(R u103 Z336 103),Z4327,(R Z7842 u64 64),(R u103 Z336 103)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5062,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R u106 Z2281 106),Z5641,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6632,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z562 u91 91),Z4534,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u29 Z1475 29),Z5183,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2490 49),(R Z5998 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3500,(R Z6951 u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z35,Z3854,(R (R (R Z7436 u16 16) u80 80) u104 104),Z35⟩,⟨Z927,(R Z4821 u8 8),Z927,Z927⟩,⟨(R u103 (R u99 Z1809 99) 103),Z5348,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨Z2749,Z6238,Z2749,Z2749⟩⟩,⟨⟨Z189,Z4130,(R Z7605 u104 104),Z189⟩,⟨Z1095,Z4956,Z1095,Z1095⟩,⟨(R u106 Z2165 106),(R (R Z5509 u27 27) u91 91),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u60 Z2947 60),Z6434,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4377,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1322,Z5088,Z1322,Z1322⟩,⟨(R u109 Z2320 109),(R (R (R Z5676 u27 27) u91 91) u102 102),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,(R Z6698 u64 64),Z3320,Z3320⟩⟩,⟨⟨Z593,(R Z4614 u102 102),Z593,Z593⟩,⟨(R u93 Z1497 93),Z5216,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,Z6036,Z2522,Z2522⟩,⟨Z3589,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u65 Z67 65)⟩,⟨Z985,(R Z4849 u8 8),Z985,Z985⟩,⟨(R u99 Z1847 99),Z5404,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2783 u102 102),(R (R Z6312 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z264,Z4174,Z7714,Z264⟩,⟨(R Z1144 u88 88),Z4985,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u106 Z2188 106),Z5537,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6524,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u106 Z489 106),(R Z4434 u102 102),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1349,Z5111,Z1349,Z1349⟩,⟨(R u109 Z2358 109),Z5738,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3375,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4742 u8 8) u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),Z5242,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2555 113),Z6080,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3671,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z4007 u8 8),(R (R Z7481 u16 16) u80 80),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u24 Z1002 24),Z4906,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1935,Z5433,Z1935,Z1935⟩,⟨(R u103 Z2832 103),Z6350,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z298 u102 102),Z4235,(R Z7798 u104 104),(R Z298 u102 102)⟩,⟨(R Z1196 u88 88),Z5017,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2242,(R (R Z5594 u27 27) u91 91),Z2242,Z2242⟩,⟨(R (R u60 Z3078 60) u64 64),Z6564,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z513,(R (R Z4490 u27 27) u91 91),Z513,Z513⟩,⟨Z1430,Z5138,Z1430,Z1430⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5858,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3454,(R Z6868 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z722,(R Z4769 u8 8),Z722,Z722⟩,⟨(R u93 Z1582 93),(R Z5268 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2612 113),Z6126,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3737,(R (R Z7303 u16 16) u80 80),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨Z894,(R Z4802 u8 8),Z894,Z894⟩,⟨(R Z1734 u42 42),Z5322,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2677,Z6180,Z2677,Z2677⟩⟩,⟨⟨Z176,Z4083,Z7546,Z176⟩,⟨(R Z1038 u88 88),Z4932,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2047,Z5467,Z2047,Z2047⟩,⟨(R (R Z2890 u88 88) u104 104),Z6406,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z343,(R Z4334 u102 102),Z343,Z343⟩,⟨(R u29 Z1261 29),Z5068,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u45 Z2297 45),(R (R (R Z5654 u27 27) u91 91) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3305,Z6644,Z3305,Z3305⟩⟩,⟨⟨Z567,Z4546,Z567,Z567⟩,⟨(R u93 Z1485 93),Z5194,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2505 49),Z6006,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,(R Z7009 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R (R Z7440 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z933,(R Z4827 u8 8),Z933,Z933⟩,⟨Z1829,(R (R Z5358 u27 27) u91 91),Z1829,Z1829⟩,⟨Z2754,(R Z6262 u104 104),Z2754,Z2754⟩⟩,⟨⟨Z193,Z4138,Z7614,Z193⟩,⟨(R u24 Z1111 24),Z4964,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u106 Z2174 106),Z5517,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2979,Z6442,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),Z4398,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1329,Z5092,Z1329,Z1329⟩,⟨(R u109 Z2324 109),(R (R Z5696 u27 27) u91 91),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z6756 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z601,Z4702,Z601,Z601⟩,⟨(R u29 Z1501 29),Z5222,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),Z6046,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3614,(R Z7120 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u8 8),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u65 Z71 65)⟩,⟨(R u24 Z990 24),(R Z4857 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u99 Z1854 99),Z5413,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2787,(R (R Z6324 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z270 u8 8),Z4195,(R Z7732 u64 64),(R Z270 u8 8)⟩,⟨Z1148,(R (R (R Z4993 u27 27) u91 91) u102 102),Z1148,Z1148⟩,⟨(R Z2211 u35 35),Z5549,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u60 Z3054 60),(R Z6540 u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z496,Z4454,Z496,Z496⟩,⟨Z1355,(R Z5118 u102 102),Z1355,Z1355⟩,⟨(R u109 Z2365 109),Z5745,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3390,Z6811,Z3390,Z3390⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4751 u8 8),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1533 93),(R (R Z5248 u27 27) u91 91),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2574,Z6088,Z2574,Z2574⟩,⟨Z3679,(R (R Z7200 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4030 u8 8),(R (R Z7486 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u24 Z1006 24),Z4910,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1943,Z5439,Z1943,Z1943⟩,⟨Z2843,Z6362,Z2843,Z2843⟩⟩,⟨⟨Z317,Z4258,(R Z7803 u104 104),Z317⟩,⟨(R u24 Z1202 24),(R Z5025 u102 102),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u60 Z2250 60),Z5602,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3158,(R Z6606 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z525,(R (R Z4495 u27 27) u91 91),Z525,Z525⟩,⟨Z1450,Z5144,Z1450,Z1450⟩,⟨(R (R Z2458 u16 16) u64 64),Z5958,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3460,(R Z6877 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R Z748 u16 16),(R Z4774 u8 8),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5279 u102 102),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2616 113),(R Z6140 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3758,Z7316,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R (R Z7416 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z907,(R Z4808 u8 8),Z907,Z907⟩,⟨(R u106 Z1752 106),Z5329,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2682 49),(R Z6202 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z181,Z4099,(R Z7556 u64 64),Z181⟩,⟨(R u29 Z1044 29),Z4941,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z2107 u42 42),(R Z5476 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2907 49),(R Z6418 u104 104),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z347,Z4354,Z347,Z347⟩,⟨(R u93 Z1299 93),(R (R Z5076 u27 27) u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z5661 u27 27) u91 91),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R Z3312 u124 124) u127 127),Z6658,(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z574,Z4567,Z574,Z574⟩,⟨(R u93 Z1489 93),Z5203,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2510 113),Z6016,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R Z7036 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R (R Z7446 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z959,(R Z4836 u8 8),Z959,Z959⟩,⟨Z1833,Z5368,Z1833,Z1833⟩,⟨Z2764,(R (R Z6294 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z226 65),Z4146,(R Z7689 u104 104),(R u65 Z226 65)⟩,⟨Z1128,Z4969,Z1128,Z1128⟩,⟨(R u106 Z2178 106),(R (R (R Z5523 u27 27) u91 91) u102 102),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u106 Z2991 106),Z6494,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z459,Z4406,Z459,Z459⟩,⟨Z1336,Z5100,Z1336,Z1336⟩,⟨Z2329,(R Z5708 u102 102),Z2329,Z2329⟩,⟨Z3337,(R (R Z6783 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z611,(R Z4734 u8 8),Z611,Z611⟩,⟨(R u29 Z1505 29),(R Z5226 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2531 49),Z6058,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3619,(R Z7148 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3990 u8 8),(R (R Z7471 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u24 Z994 24),(R Z4866 u8 8),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1864,Z5421,Z1864,Z1864⟩,⟨(R u63 Z2802 63),(R (R Z6332 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z284,(R (R Z4206 u27 27) u91 91),(R Z7745 u104 104),Z284⟩,⟨(R u24 Z1155 24),(R (R Z5000 u27 27) u91 91),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u99 Z2220 99),(R Z5557 u102 102),(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u60 Z3061 60),Z6548,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u106 Z500 106),(R (R Z4470 u27 27) u91 91),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1359,Z5125,Z1359,Z1359⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5777,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3422,Z6846,Z3422,Z3422⟩⟩,⟨⟨(R Z694 u16 16),(R Z4755 u8 8),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1553,(R (R Z5254 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u49 Z2579 49),Z6096,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3704,(R (R Z7271 u64 64) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z156,Z4050,Z7494,Z156⟩,⟨Z1017,Z4916,Z1017,Z1017⟩,⟨Z1949,(R (R (R Z5445 u27 27) u91 91) u102 102),Z1949,Z1949⟩,⟨(R u24 Z2850 24),Z6378,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z328,(R Z4278 u102 102),(R Z7809 u104 104),Z328⟩,⟨(R u24 Z1208 24),Z5047,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u60 Z2261 60),(R Z5608 u102 102),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z6614 u104 104),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z543,Z4513,Z543,Z543⟩,⟨(R (R Z1461 u91 91) u124 124),Z5155,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2467,Z5974,Z2467,Z2467⟩,⟨Z3467,(R (R Z6935 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z773 u80 80),(R Z4784 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1654 u88 88),Z5298,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u60 Z2645 60),Z6148,(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3762,(R (R Z7376 u64 64) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3823,(R (R Z7420 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z922,(R (R (R Z4814 u8 8) u27 27) u91 91),Z922,Z922⟩,⟨(R u103 (R u99 Z1797 99) 103),Z5336,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2731,Z6224,Z2731,Z2731⟩⟩,⟨⟨Z185,Z4115,Z7581,Z185⟩,⟨(R u93 Z1077 93),Z4948,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2121 109),Z5497,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),Z6426,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4370,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1311,Z5082,Z1311,Z1311⟩,⟨(R u109 Z2316 109),(R (R Z5668 u27 27) u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3316 u124 124),Z6680,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z581,(R Z4602 u102 102),Z581,Z581⟩,⟨(R u93 Z1493 93),(R (R Z5210 u27 27) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6024,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3555,(R (R Z7075 u16 16) u80 80),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3879,(R (R Z7451 u16 16) u80 80),(R u65 Z63 65)⟩,⟨Z969,(R (R (R Z4843 u8 8) u27 27) u91 91),Z969,Z969⟩,⟨Z1837,Z5380,Z1837,Z1837⟩,⟨Z2775,(R (R Z6306 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z244,(R Z4155 u102 102),(R Z7696 u64 64),Z244⟩,⟨Z1140,Z4977,Z1140,Z1140⟩,⟨(R u106 Z2184 106),(R (R Z5530 u27 27) u91 91),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6508,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z476,(R (R Z4422 u27 27) u91 91),Z476,Z476⟩,⟨Z1344,Z5105,Z1344,Z1344⟩,⟨(R u45 Z2337 45),(R Z5719 u102 102),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3353,(R (R Z6788 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z615,(R Z4738 u8 8),Z615,Z615⟩,⟨(R u29 Z1509 29),(R (R Z5235 u27 27) u91 91),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2551 113),(R Z6072 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3635,(R (R Z7188 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4001 u8 8) u27 27) u91 91),(R (R Z7475 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z998,(R Z4894 u8 8),Z998,Z998⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5427,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2819 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z294,Z4215,(R Z7753 u64 64),Z294⟩,⟨Z1167,Z5007,Z1167,Z1167⟩,⟨(R u99 Z2229 99),(R (R Z5587 u27 27) u91 91),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u60 Z3068 60),Z6556,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u106 Z504 106),(R (R (R Z4477 u27 27) u91 91) u102 102),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u60 Z1426 60),(R (R Z5132 u27 27) u91 91),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5805 u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3434,(R Z6861 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4759 u8 8) u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1567 29),Z5262,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2602 113),Z6114,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3722,(R (R Z7296 u16 16) u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4063,(R Z7500 u64 64),(R Z164 u8 8)⟩,⟨Z1024,Z4922,Z1024,Z1024⟩,⟨(R u103 Z2019 103),(R (R Z5452 u27 27) u91 91),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u24 Z2859 24),Z6386,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z332,Z4317,(R (R Z7816 u64 64) u104 104),Z332⟩,⟨(R u24 Z1216 24),Z5058,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u106 Z2272 106),(R Z5621 u102 102),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3206,(R Z6622 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z556,(R Z4519 u102 102),Z556,Z556⟩,⟨(R Z1465 u124 124),(R Z5163 u102 102),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2484 u80 80),Z5986,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3493,(R (R Z6941 u16 16) u80 80),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4789 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5305,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2660,Z6158,Z2660,Z2660⟩,⟨Z3767,(R (R Z7401 u16 16) u80 80),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R (R Z7407 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4799 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1725,Z5316,Z1725,Z1725⟩,⟨Z2673,(R (R Z6173 u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨Z173,(R (R Z4074 u27 27) u91 91),Z7520,Z173⟩,⟨Z1035,Z4927,Z1035,Z1035⟩,⟨Z2041,Z5460,Z2041,Z2041⟩,⟨Z2877,Z6396,Z2877,Z2877⟩⟩,⟨⟨Z340,Z4329,Z340,Z340⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5063,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u106 Z2283 106),Z5645,(R u106 Z2283 106),(R u106 Z2283 106)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6636,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z563 u91 91),Z4537,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u29 Z1477 29),Z5185,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2491 49),(R Z6000 u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3501,Z6956,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,(R (R Z7437 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z930,(R Z4822 u8 8),Z930,Z930⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5353 u27 27) u91 91),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨Z2750,Z6240,Z2750,Z2750⟩⟩,⟨⟨Z190,Z4133,(R Z7608 u104 104),Z190⟩,⟨(R u24 Z1098 24),(R Z4957 u102 102),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u106 Z2166 106),Z5510,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u60 Z2957 60),Z6436,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4378,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1323,Z5089,Z1323,Z1323⟩,⟨(R u109 Z2321 109),(R (R (R Z5678 u27 27) u91 91) u102 102),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3321,Z6704,Z3321,Z3321⟩⟩,⟨⟨Z594,(R Z4615 u102 102),Z594,Z594⟩,⟨(R u93 Z1498 93),Z5217,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),Z6038,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3591,(R Z7099 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u65 Z68 65)⟩,⟨(R Z986 u91 91),(R (R Z4850 u8 8) u102 102),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u99 Z1848 99),Z5406,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2784 u102 102),(R (R (R Z6318 u16 16) u80 80) u104 104),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨Z265,Z4182,Z7724,Z265⟩,⟨(R Z1145 u88 88),Z4986,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,Z5538,Z2189,Z2189⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6528,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z491,Z4447,Z491,Z491⟩,⟨Z1351,Z5113,Z1351,Z1351⟩,⟨(R u109 Z2359 109),Z5739,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3382,Z6799,Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4745 u8 8),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1530 93),Z5243,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2556 113),Z6082,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3672,(R (R Z7197 u16 16) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4013 u8 8) u102 102),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1003,Z4907,Z1003,Z1003⟩,⟨Z1936,(R Z5434 u102 102),Z1936,Z1936⟩,⟨(R Z2835 u127 127),Z6352,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z299 u102 102),Z4246,(R Z7799 u104 104),(R Z299 u102 102)⟩,⟨(R Z1197 u88 88),Z5019,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2247,(R (R Z5596 u27 27) u91 91),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6566 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z516,(R (R Z4491 u27 27) u91 91),Z516,Z516⟩,⟨(R u60 Z1431 60),(R Z5139 u102 102),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2435,Z5864,Z2435,Z2435⟩,⟨Z3455,Z6872,Z3455,Z3455⟩⟩,⟨⟨Z724,(R Z4771 u8 8),Z724,Z724⟩,⟨(R u93 Z1593 93),Z5271,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6130,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3739,(R (R Z7305 u16 16) u80 80),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R (R Z7412 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z904,(R Z4803 u8 8),Z904,Z904⟩,⟨Z1735,Z5323,Z1735,Z1735⟩,⟨(R Z2678 u124 124),Z6182,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z178,(R Z4085 u102 102),Z7553,Z178⟩,⟨(R Z1040 u88 88),Z4933,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5469,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6408,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z344 103),Z4347,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R Z1278 u27 27),Z5069,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u45 Z2298 45),(R (R Z5657 u27 27) u91 91),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3306,Z6648,Z3306,Z3306⟩⟩,⟨⟨Z568,Z4547,Z568,Z568⟩,⟨(R u93 Z1486 93),(R (R Z5196 u27 27) u91 91),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2506 113),Z6008,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3519,(R Z7011 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R (R Z7442 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z934,(R Z4828 u8 8),Z934,Z934⟩,⟨Z1830,(R (R Z5359 u27 27) u91 91),Z1830,Z1830⟩,⟨Z2756,Z6270,Z2756,Z2756⟩⟩,⟨⟨Z194,(R (R Z4142 u27 27) u91 91),(R Z7622 u64 64),Z194⟩,⟨Z1114,Z4966,Z1114,Z1114⟩,⟨(R u106 Z2175 106),Z5519,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u106 Z2982 106),Z6444,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u65 Z446 65),Z4401,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,(R Z5093 u102 102),Z1330,Z1330⟩,⟨(R u109 Z2325 109),(R (R Z5698 u27 27) u91 91),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3331,(R (R Z6779 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z605,Z4703,Z605,Z605⟩,⟨(R u29 Z1502 29),(R (R Z5223 u27 27) u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2528 49),Z6048,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3615,(R Z7127 u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,(R Z3975 u8 8),(R (R Z7468 u16 16) u80 80),Z87⟩,⟨Z991,(R (R Z4859 u8 8) u102 102),Z991,Z991⟩,⟨Z1858,Z5418,Z1858,Z1858⟩,⟨(R u63 Z2789 63),(R (R Z6326 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z275,Z4198,(R Z7741 u104 104),Z275⟩,⟨(R u24 Z1149 24),(R (R Z4996 u27 27) u91 91),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2212,(R Z5553 u102 102),Z2212,Z2212⟩,⟨(R u60 Z3055 60),Z6542,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z497,Z4462,Z497,Z497⟩,⟨Z1356,Z5121,Z1356,Z1356⟩,⟨(R u45 Z2383 45),Z5748,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3412,Z6815,Z3412,Z3412⟩⟩,⟨⟨Z671,(R Z4752 u8 8),Z671,Z671⟩,⟨(R u93 Z1534 93),(R (R (R Z5249 u27 27) u91 91) u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2575,Z6090,Z2575,Z2575⟩,⟨Z3690,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R Z4034 u8 8),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u24 Z1007 24),Z4911,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1945,Z5441,Z1945,Z1945⟩,⟨(R u24 Z2844 24),Z6364,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z321 u8 8),Z4262,(R Z7804 u104 104),(R Z321 u8 8)⟩,⟨(R u24 Z1203 24),(R Z5027 u102 102),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u60 Z2252 60),Z5603,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z6608 u104 104),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4498 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1451,Z5146,Z1451,Z1451⟩,⟨(R (R Z2459 u16 16) u64 64),Z5962,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3462,(R Z6883 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z767,(R (R Z4775 u8 8) u102 102),Z767,Z767⟩,⟨Z1639,(R Z5280 u102 102),Z1639,Z1639⟩,⟨(R u113 (R u99 Z2617 99) 113),Z6142,(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3759,Z7343,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R (R Z7417 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z908,(R Z4809 u8 8),Z908,Z908⟩,⟨(R u106 Z1753 106),Z5330,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2708 113),Z6210,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z182,Z4103,(R Z7565 u64 64),Z182⟩,⟨Z1065,Z4942,Z1065,Z1065⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5477 u102 102),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2921 113),(R Z6420 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4361,Z380,Z380⟩,⟨(R Z1304 u91 91),Z5077,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 Z2313 109),(R (R (R Z5663 u27 27) u91 91) u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z6660,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z575,Z4574,Z575,Z575⟩,⟨(R u93 Z1490 93),Z5204,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2511 113),Z6018,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R (R Z7068 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R (R Z7447 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z960 u27 27),(R (R (R Z4838 u8 8) u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1834,(R Z5373 u102 102),Z1834,Z1834⟩,⟨Z2769,(R (R Z6296 u16 16) u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z227 65),Z4150,Z7691,(R u65 Z227 65)⟩,⟨Z1131,(R Z4970 u102 102),Z1131,Z1131⟩,⟨(R u106 Z2179 106),(R (R Z5526 u27 27) u91 91),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2992 106),Z6496,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z460,Z4407,Z460,Z460⟩,⟨Z1337,Z5102,Z1337,Z1337⟩,⟨(R u45 Z2331 45),Z5711,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3339,(R (R (R Z6785 u16 16) u80 80) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z612 u80 80),(R Z4735 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),Z5229,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2532 49),Z6062,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3620,(R (R Z7151 u64 64) u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3991 u8 8),(R (R Z7472 u16 16) u80 80),(R u1 Z91 1)⟩,⟨(R u24 Z995 24),(R (R Z4871 u8 8) u102 102),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1870 u104 104),(R Z5422 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2810 u39 39),(R (R Z6334 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z285,(R (R Z4207 u27 27) u91 91),(R Z7746 u104 104),Z285⟩,⟨(R u24 Z1156 24),Z5002,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u99 Z2223 99),Z5573,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u60 Z3062 60),Z6550,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u106 Z501 106),(R (R Z4471 u27 27) u91 91),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1413,(R (R Z5127 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u45 Z2395 45),Z5779,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3424,(R Z6847 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4756 u8 8) u27 27) u91 91),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1555 29),(R (R Z5256 u27 27) u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),(R Z6098 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3706,(R Z7291 u64 64),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z161,Z4055,Z7495,Z161⟩,⟨Z1018,Z4917,Z1018,Z1018⟩,⟨Z1950,(R (R Z5448 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2852,Z6380,Z2852,Z2852⟩⟩,⟨⟨Z329,Z4298,(R (R Z7811 u64 64) u104 104),Z329⟩,⟨(R u24 Z1210 24),Z5049,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u60 Z2262 60),Z5613,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R Z3183 u61 61),(R Z6616 u104 104),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z545,Z4514,Z545,Z545⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5159 u102 102),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨Z2473,Z5976,Z2473,Z2473⟩,⟨Z3488,(R (R Z6936 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z774 u80 80),(R Z4785 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1655 u80 80),Z5299,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u60 Z2646 60),Z6152,(R u60 Z2646 60),(R u60 Z2646 60)⟩,⟨Z3763,Z7378,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3825,(R (R Z7421 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z923,(R Z4815 u8 8),Z923,Z923⟩,⟨(R u103 (R u99 Z1798 99) 103),Z5341,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2734,(R Z6230 u64 64),Z2734,Z2734⟩⟩,⟨⟨Z186,Z4122,Z7582,Z186⟩,⟨(R u93 Z1082 93),Z4950,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2122 109),Z5499,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2939 113),Z6428,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R (R Z4373 u27 27) u91 91),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1316,Z5083,Z1316,Z1316⟩,⟨(R u109 Z2317 109),(R (R Z5670 u27 27) u91 91),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3317,Z6690,Z3317,Z3317⟩⟩,⟨⟨Z585,(R Z4603 u102 102),Z585,Z585⟩,⟨(R u93 Z1494 93),Z5211,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2517 113),(R Z6026 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3559,(R (R Z7077 u16 16) u80 80),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨Z972,(R (R (R Z4844 u8 8) u27 27) u91 91),Z972,Z972⟩,⟨Z1838,(R Z5385 u102 102),Z1838,Z1838⟩,⟨Z2778,(R (R Z6308 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z247,Z4165,(R Z7707 u104 104),Z247⟩,⟨Z1141,(R (R Z4979 u27 27) u91 91),Z1141,Z1141⟩,⟨(R u106 Z2185 106),Z5532,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6512,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4426,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1345,(R Z5106 u102 102),Z1345,Z1345⟩,⟨(R u45 Z2338 45),(R Z5720 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,(R (R Z6789 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z616 u80 80),(R (R (R Z4739 u8 8) u27 27) u91 91),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1510 29),Z5236,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2552 113),Z6074,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,(R (R Z7189 u16 16) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4002 u8 8) u27 27) u91 91),(R (R Z7477 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z999,(R Z4899 u8 8),Z999,Z999⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5429,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2820,(R (R Z6344 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R Z295 u102 102),(R Z4218 u102 102),Z7757,(R Z295 u102 102)⟩,⟨Z1191,Z5010,Z1191,Z1191⟩,⟨(R u99 Z2230 99),(R (R Z5588 u27 27) u91 91),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u60 Z3072 60),Z6558,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u106 Z505 106),(R (R (R Z4478 u27 27) u91 91) u102 102),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1427,(R (R Z5133 u27 27) u91 91),Z1427,Z1427⟩,⟨(R u109 Z2412 109),(R Z5807 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3437,(R (R Z6862 u64 64) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z719 u80 80),(R Z4764 u8 8),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5263,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2603 113),Z6116,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3724,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z165,Z4065,Z7512,Z165⟩,⟨Z1025,Z4923,Z1025,Z1025⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5454,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨(R Z2861 u64 64),Z6388,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z4318,(R (R Z7817 u64 64) u104 104),(R u103 Z333 103)⟩,⟨(R u24 Z1219 24),Z5059,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2275,(R Z5623 u102 102),Z2275,Z2275⟩,⟨Z3207,(R Z6624 u104 104),Z3207,Z3207⟩⟩,⟨⟨(R Z559 u91 91),Z4529,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u29 Z1468 29),Z5178,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z5988,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3495,(R (R Z6943 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4790 u8 8) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5308,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2661,Z6160,Z2661,Z2661⟩,⟨Z3771,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R (R Z7408 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4800 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1731,Z5317,Z1731,Z1731⟩,⟨(R Z2675 u124 124),(R (R Z6174 u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z174,(R (R Z4075 u27 27) u91 91),Z7528,Z174⟩,⟨(R Z1036 u88 88),(R Z4928 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2042,Z5462,Z2042,Z2042⟩,⟨(R Z2887 u104 104),(R Z6398 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u103 Z341 103),Z4330,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1254,(R Z5064 u102 102),Z1254,Z1254⟩,⟨Z2286,Z5648,Z2286,Z2286⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6638,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z564 u91 91),Z4538,(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5188,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2493 49),Z6002,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3503,(R Z6984 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R (R Z7438 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z931,(R Z4824 u8 8),Z931,Z931⟩,⟨(R u99 (R Z1815 u97 97) 99),(R (R (R Z5354 u27 27) u91 91) u102 102),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2751,Z6242,Z2751,Z2751⟩⟩,⟨⟨Z191,Z4134,(R (R Z7611 u64 64) u104 104),Z191⟩,⟨(R u24 Z1107 24),Z4960,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u106 Z2170 106),(R Z5512 u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u60 Z2959 60),Z6438,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4382,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1325,(R (R Z5090 u27 27) u91 91),Z1325,Z1325⟩,⟨(R u109 Z2322 109),(R (R Z5693 u27 27) u91 91),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3323,(R Z6710 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z599,Z4686,Z599,Z599⟩,⟨(R u93 Z1499 93),Z5218,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),(R (R Z6042 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,Z7100,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R (R (R Z7465 u16 16) u80 80) u104 104),(R u65 Z69 65)⟩,⟨(R Z988 u91 91),(R Z4854 u8 8),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨(R u99 Z1852 99),Z5408,(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R Z2785 u102 102),(R (R Z6321 u16 16) u80 80),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨Z267,Z4190,(R Z7726 u64 64),Z267⟩,⟨Z1146,(R (R Z4991 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2199,Z5540,Z2199,Z2199⟩,⟨(R (R Z3049 u91 91) u124 124),(R Z6530 u64 64),(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨(R u106 Z492 106),Z4449,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1353,(R (R Z5115 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5741,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3384,Z6803,Z3384,Z3384⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4747 u8 8),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1531 93),Z5245,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2557 113),Z6084,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3675,(R (R Z7198 u16 16) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4014 u8 8) u102 102),(R (R Z7484 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1004,Z4908,Z1004,Z1004⟩,⟨Z1937,Z5437,Z1937,Z1937⟩,⟨Z2840,Z6358,Z2840,Z2840⟩⟩,⟨⟨Z300,Z4247,(R Z7801 u104 104),Z300⟩,⟨(R Z1198 u88 88),(R Z5023 u102 102),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 Z2248 60),Z5598,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6602 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z517,(R (R Z4493 u27 27) u91 91),Z517,Z517⟩,⟨(R u60 Z1432 60),Z5142,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2446,Z5954,Z2446,Z2446⟩,⟨Z3456,(R Z6873 u64 64),Z3456,Z3456⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4772 u8 8) u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5273,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2614 113),Z6132,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3741,Z7307,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R (R Z7413 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z905,(R (R Z4804 u8 8) u102 102),Z905,Z905⟩,⟨(R Z1736 u42 42),Z5325,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2679 u124 124),Z6192,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z179,(R Z4086 u102 102),Z7554,Z179⟩,⟨(R Z1041 u88 88),Z4939,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5471,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6410,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z345 103),Z4350,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1286 93),Z5071,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2299 45),(R (R Z5658 u27 27) u91 91),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3310,(R Z6650 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z569,(R Z4554 u102 102),Z569,Z569⟩,⟨(R u93 Z1487 93),Z5197,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2507 113),Z6012,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3521,(R Z7013 u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z41 1)⟩,⟨Z936,(R (R Z4829 u8 8) u102 102),Z936,Z936⟩,⟨Z1831,(R (R Z5361 u27 27) u91 91),Z1831,Z1831⟩,⟨Z2757,Z6278,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4143 u27 27) u91 91),(R Z7631 u64 64),(R u1 Z195 1)⟩,⟨Z1120,(R (R Z4967 u27 27) u91 91),Z1120,Z1120⟩,⟨(R u106 Z2176 106),(R (R Z5521 u27 27) u91 91),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u106 Z2989 106),(R Z6446 u64 64),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4402,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1333,Z5096,Z1333,Z1333⟩,⟨(R u109 Z2326 109),(R (R Z5700 u27 27) u91 91),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R (R Z6780 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z606,Z4714,Z606,Z606⟩,⟨(R u29 Z1503 29),Z5224,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2529 49),Z6050,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3616,(R Z7129 u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,(R Z3982 u8 8),(R (R Z7469 u16 16) u80 80),Z88⟩,⟨Z992,(R Z4863 u8 8),Z992,Z992⟩,⟨Z1859,(R (R Z5419 u27 27) u91 91),Z1859,Z1859⟩,⟨(R u63 Z2792 63),(R (R Z6328 u16 16) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z276,Z4202,(R Z7743 u104 104),Z276⟩,⟨(R u24 Z1152 24),(R (R Z4997 u27 27) u91 91),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R Z2215 u35 35),(R Z5554 u102 102),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u60 Z3056 60),Z6544,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u106 Z498 106),Z4463,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1357,Z5122,Z1357,Z1357⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z5757 u102 102),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3413,(R Z6817 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R Z692 u16 16),(R Z4753 u8 8),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1535 93),(R (R Z5252 u27 27) u91 91),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2576 49),Z6092,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3691,(R Z7249 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z4042 u8 8),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u24 Z1008 24),(R Z4912 u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1947,(R (R Z5443 u27 27) u91 91),Z1947,Z1947⟩,⟨Z2846,Z6374,Z2846,Z2846⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z4266 u27 27) u91 91),(R Z7806 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u24 Z1205 24),Z5043,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u60 Z2259 60),Z5604,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z6610 u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z539,(R (R Z4505 u27 27) u91 91),Z539,Z539⟩,⟨Z1453,(R Z5148 u102 102),Z1453,Z1453⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5970 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3463,(R (R Z6932 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z771 u80 80),(R Z4780 u8 8),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1645,(R Z5281 u102 102),Z1645,Z1645⟩,⟨Z2628,Z6144,Z2628,Z2628⟩,⟨Z3760,(R Z7354 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R (R Z7418 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z920,(R Z4811 u8 8),Z920,Z920⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z5331 u102 102),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨(R u113 Z2714 113),Z6216,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z183,Z4106,(R Z7566 u64 64),Z183⟩,⟨(R u93 Z1070 93),(R Z4943 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5479 u102 102),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2928 113),Z6422,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4362,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1307,Z5078,Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R (R Z5666 u27 27) u91 91),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3314 u127 127),Z6674,(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩,⟨⟨Z579,Z4583,Z579,Z579⟩,⟨(R u93 Z1491 93),Z5208,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2512 113),Z6020,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,(R (R Z7069 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R (R Z7448 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z962 u27 27),(R (R (R Z4839 u8 8) u27 27) u91 91),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1835,Z5377,Z1835,Z1835⟩,⟨Z2771,(R (R Z6298 u16 16) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z232 65),Z4151,Z7692,(R u65 Z232 65)⟩,⟨Z1138,Z4973,Z1138,Z1138⟩,⟨(R u106 Z2182 106),(R (R Z5527 u27 27) u91 91),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R Z2994 u124 124),(R Z6502 u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z465,Z4414,Z465,Z465⟩,⟨Z1342,(R (R Z5103 u27 27) u91 91),Z1342,Z1342⟩,⟨(R u45 Z2332 45),Z5713,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3351,(R (R Z6786 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z613 u80 80),(R Z4736 u8 8),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1507 29),Z5230,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2549 113),Z6064,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3632,Z7154,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3994 u8 8),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨(R u24 Z996 24),(R (R Z4872 u8 8) u102 102),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1871,Z5425,Z1871,Z1871⟩,⟨(R u103 Z2816 103),(R (R Z6336 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z287,Z4210,(R (R Z7747 u64 64) u104 104),Z287⟩,⟨(R u24 Z1158 24),(R Z5003 u102 102),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u99 Z2224 99),Z5577,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u60 Z3066 60),Z6552,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z502,(R (R Z4473 u27 27) u91 91),Z502,Z502⟩,⟨Z1424,(R (R Z5128 u27 27) u91 91),Z1424,Z1424⟩,⟨(R u63 (R u45 Z2398 45) 63),Z5784,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3427,(R Z6858 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z696,(R Z4757 u8 8),Z696,Z696⟩,⟨(R u29 Z1556 29),Z5258,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),Z6106,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3716,(R Z7292 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4061,Z7497,(R Z162 u8 8)⟩,⟨Z1019,Z4919,Z1019,Z1019⟩,⟨(R u103 (R u99 Z2015 99) 103),(R (R Z5449 u27 27) u91 91),(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨(R u24 Z2853 24),Z6382,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u103 Z330 103),Z4306,(R Z7812 u104 104),(R u103 Z330 103)⟩,⟨(R u24 Z1212 24),Z5052,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u106 Z2269 106),Z5615,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3195,(R Z6618 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z547,Z4515,Z547,Z547⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5160 u102 102),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R Z2482 u104 104),Z5978,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3489,(R (R (R Z6938 u16 16) u80 80) u104 104),Z3489,Z3489⟩⟩,⟨⟨Z776,(R (R (R Z4787 u8 8) u27 27) u91 91),Z776,Z776⟩,⟨(R (R Z1656 u80 80) u88 88),Z5301,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u60 Z2648 60),Z6154,(R u60 Z2648 60),(R u60 Z2648 60)⟩,⟨Z3764,(R (R Z7398 u16 16) u80 80),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z31 65)⟩,⟨Z924,(R Z4816 u8 8),Z924,Z924⟩,⟨(R u99 Z1800 99),Z5342,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2742,(R (R Z6234 u16 16) u80 80),Z2742,Z2742⟩⟩,⟨⟨Z187,Z4123,(R Z7589 u104 104),Z187⟩,⟨(R u93 Z1083 93),(R (R Z4954 u27 27) u91 91),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2128 109),Z5501,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2942,Z6430,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4374 u27 27) u91 91),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1317,Z5084,Z1317,Z1317⟩,⟨(R u109 Z2318 109),(R (R (R Z5674 u27 27) u91 91) u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3318,Z6694,Z3318,Z3318⟩⟩,⟨⟨(R Z588 u16 16),(R Z4606 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1495 93),Z5212,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z6030,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3561,(R (R Z7078 u16 16) u80 80),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u65 Z65 65)⟩,⟨(R Z983 u91 91),(R (R (R Z4845 u8 8) u27 27) u91 91),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1843 u35 35),(R Z5386 u102 102),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R Z2781 u102 102),(R (R Z6309 u16 16) u80 80),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨Z255,Z4167,(R Z7708 u104 104),Z255⟩,⟨(R Z1142 u88 88),Z4980,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u106 Z2186 106),(R Z5533 u102 102),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6516,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z486,Z4429,Z486,Z486⟩,⟨Z1347,Z5109,Z1347,Z1347⟩,⟨(R u45 Z2339 45),(R Z5721 u102 102),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3359,(R (R Z6790 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z617 u80 80),(R Z4740 u8 8),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1527 93),(R Z5238 u102 102),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2553 113),Z6076,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3641,(R (R Z7191 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4003 u8 8) u27 27) u91 91),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨(R u24 Z1000 24),Z4904,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1917 109),(R (R Z5431 u27 27) u91 91),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u103 Z2823 103),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4219 u102 102),Z7764,(R Z296 u102 102)⟩,⟨Z1193,(R Z5012 u102 102),Z1193,Z1193⟩,⟨(R u99 Z2235 99),(R (R Z5592 u27 27) u91 91),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6560,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z506,(R (R (R Z4479 u27 27) u91 91) u102 102),Z506,Z506⟩,⟨(R u60 Z1428 60),(R (R Z5134 u27 27) u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5809 u102 102),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3451,Z6863,Z3451,Z3451⟩⟩,⟨⟨(R Z720 u80 80),(R Z4766 u8 8),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5264,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6118,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3733,(R (R Z7301 u16 16) u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4066,Z7515,(R Z166 u8 8)⟩,⟨Z1029,Z4924,Z1029,Z1029⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z5455 u102 102),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2867,Z6390,Z2867,Z2867⟩⟩,⟨⟨Z334,(R (R Z4322 u27 27) u91 91),(R Z7832 u64 64),Z334⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5060,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2277,Z5638,Z2277,Z2277⟩,⟨Z3208,(R (R Z6626 u64 64) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z560,Z4530,Z560,Z560⟩,⟨(R u29 Z1471 29),Z5179,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2486 u80 80) u104 104),Z5990,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3496,(R (R Z6944 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4794 u8 8),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5313,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2666,Z6162,Z2666,Z2666⟩,⟨Z3773,(R (R Z7404 u16 16) u80 80),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3799,(R (R Z7409 u16 16) u80 80),(R u1 Z11 1)⟩,⟨Z883,(R (R (R Z4801 u8 8) u27 27) u91 91),Z883,Z883⟩,⟨(R Z1733 u42 42),(R Z5318 u102 102),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2676 u124 124),Z6178,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z175,Z4078,Z7529,Z175⟩,⟨(R Z1037 u88 88),Z4931,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2044,(R Z5464 u102 102),Z2044,Z2044⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z6400 u64 64),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u103 Z342 103),Z4331,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1260 29),Z5067,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2293 u124 124),(R (R Z5653 u27 27) u91 91),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3304,Z6640,Z3304,Z3304⟩⟩,⟨⟨Z565,Z4545,Z565,Z565⟩,⟨(R u93 Z1484 93),Z5193,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2494 49),Z6004,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3505,Z6994,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R (R Z7439 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z932,(R (R (R Z4826 u8 8) u27 27) u91 91),Z932,Z932⟩,⟨Z1818,(R (R Z5357 u27 27) u91 91),Z1818,Z1818⟩,⟨Z2752,Z6254,Z2752,Z2752⟩⟩,⟨⟨Z192,Z4135,Z7612,Z192⟩,⟨(R u24 Z1108 24),Z4962,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u106 Z2173 106),Z5515,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u106 Z2978 106),Z6440,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4386 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1327,Z5091,Z1327,Z1327⟩,⟨(R u109 Z2323 109),(R (R Z5694 u27 27) u91 91),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R (R Z6749 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z600,Z4687,Z600,Z600⟩,⟨Z1500,Z5220,Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R (R Z6044 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,(R Z7106 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u65 Z70 65)⟩,⟨Z989,(R Z4855 u8 8),Z989,Z989⟩,⟨(R u99 Z1853 99),Z5410,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R Z2786 u102 102),(R (R Z6322 u16 16) u80 80),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R Z268 u8 8),Z4194,(R Z7729 u64 64),(R Z268 u8 8)⟩,⟨(R Z1147 u88 88),(R (R Z4992 u27 27) u91 91),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2210 u35 35),(R Z5542 u102 102),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R Z6538 u104 104),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4450,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1354,Z5117,Z1354,Z1354⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5743,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3385,(R Z6805 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4749 u8 8),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z5247 u27 27) u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2558 113),Z6086,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3677,(R (R Z7199 u16 16) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z4027 u8 8),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1005,(R (R Z4909 u27 27) u91 91),Z1005,Z1005⟩,⟨Z1940,Z5438,Z1940,Z1940⟩,⟨Z2841,Z6360,Z2841,Z2841⟩⟩,⟨⟨Z314,Z4254,(R (R Z7802 u64 64) u104 104),Z314⟩,⟨(R Z1199 u88 88),(R Z5024 u102 102),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2249,(R Z5599 u102 102),Z2249,Z2249⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6604 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z519,(R (R Z4494 u27 27) u91 91),Z519,Z519⟩,⟨(R u60 Z1433 60),Z5143,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R Z2456 u64 64),Z5956,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3458,Z6874,Z3458,Z3458⟩⟩,⟨⟨(R Z747 u16 16),(R Z4773 u8 8),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,Z5275,Z1606,Z1606⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6138 u104 104),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3756,Z7314,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R (R (R Z7415 u16 16) u80 80) u104 104),(R u65 Z21 65)⟩,⟨Z906,(R Z4807 u8 8),Z906,Z906⟩,⟨(R Z1737 u42 42),(R (R Z5328 u27 27) u91 91),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2680 u124 124),Z6194,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z180,(R Z4087 u102 102),Z7555,Z180⟩,⟨Z1042,(R (R Z4940 u27 27) u91 91),Z1042,Z1042⟩,⟨Z2083,(R Z5475 u102 102),Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6412,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4351,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1287 93),Z5075,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2303 45),(R (R Z5659 u27 27) u91 91),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R (R Z3311 u124 124) u127 127),Z6656,(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z573,(R Z4555 u102 102),Z573,Z573⟩,⟨(R u93 Z1488 93),(R Z5199 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2508 113),Z6014,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3531,Z7017,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u1 Z42 1)⟩,⟨(R Z957 u27 27),(R Z4834 u8 8),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1832,Z5367,Z1832,Z1832⟩,⟨Z2762,(R (R Z6293 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z221 65),Z4145,(R Z7632 u64 64),(R u65 Z221 65)⟩,⟨Z1127,Z4968,Z1127,Z1127⟩,⟨(R u106 Z2177 106),(R (R Z5522 u27 27) u91 91),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2990,(R Z6448 u64 64),Z2990,Z2990⟩⟩,⟨⟨Z455,Z4405,Z455,Z455⟩,⟨Z1335,Z5098,Z1335,Z1335⟩,⟨(R u109 Z2328 109),(R (R Z5703 u27 27) u91 91),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3335,(R (R Z6782 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z607,(R Z4733 u8 8),Z607,Z607⟩,⟨(R u29 Z1504 29),Z5225,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2530 49),Z6052,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3618,(R Z7145 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3986 u8 8),(R (R Z7470 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z993,(R Z4864 u8 8),Z993,Z993⟩,⟨Z1860,Z5420,Z1860,Z1860⟩,⟨(R u63 Z2796 63),(R (R Z6330 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z281,Z4203,(R Z7744 u104 104),Z281⟩,⟨(R u24 Z1154 24),(R (R Z4998 u27 27) u91 91),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u99 Z2217 99),(R Z5555 u102 102),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 Z3060 60),Z6546,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z499,(R (R Z4469 u27 27) u91 91),Z499,Z499⟩,⟨Z1358,Z5123,Z1358,Z1358⟩,⟨(R u45 Z2386 45),(R Z5759 u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3417,(R Z6840 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z693 u16 16),(R Z4754 u8 8),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1536 93),(R (R Z5253 u27 27) u91 91),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2577 49),Z6094,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3701,(R Z7267 u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z141,(R Z4043 u8 8),Z7490,Z141⟩,⟨Z1009,Z4915,Z1009,Z1009⟩,⟨Z1948,(R (R Z5444 u27 27) u91 91),Z1948,Z1948⟩,⟨(R u24 Z2847 24),Z6376,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4270,(R Z7808 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u24 Z1206 24),Z5045,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2260,Z5606,Z2260,Z2260⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6612 u104 104),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z542,(R (R Z4506 u27 27) u91 91),Z542,Z542⟩,⟨Z1456,Z5153,Z1456,Z1456⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z5972 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3465,(R (R Z6933 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z772 u80 80),(R Z4782 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5283 u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u60 Z2633 60),Z6146,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3761,(R Z7372 u104 104),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R (R Z7419 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z921,(R Z4813 u8 8),Z921,Z921⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5335,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2720 113),Z6218,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z184,Z4114,Z7578,Z184⟩,⟨(R u93 Z1076 93),Z4947,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5495,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2933 113),Z6424,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4369,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1310,(R Z5079 u102 102),Z1310,Z1310⟩,⟨(R u109 Z2315 109),(R (R Z5667 u27 27) u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z6676,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z580,(R Z4599 u102 102),Z580,Z580⟩,⟨(R u93 Z1492 93),Z5209,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),Z6022,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3550,(R (R (R Z7074 u16 16) u80 80) u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3878,(R (R Z7450 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z968,(R (R (R (R Z4840 u8 8) u27 27) u91 91) u102 102),Z968,Z968⟩,⟨Z1836,Z5378,Z1836,Z1836⟩,⟨Z2773,(R (R Z6300 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z233 65),(R Z4154 u102 102),Z7693,(R u65 Z233 65)⟩,⟨Z1139,Z4974,Z1139,Z1139⟩,⟨(R u106 Z2183 106),(R (R Z5528 u27 27) u91 91),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2999,(R Z6504 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z471,Z4415,Z471,Z471⟩,⟨Z1343,Z5104,Z1343,Z1343⟩,⟨(R u45 Z2333 45),Z5715,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3352,(R (R Z6787 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z614 u80 80),(R Z4737 u8 8),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1508 29),Z5233,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2550 113),(R Z6070 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3633,(R Z7172 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3998 u8 8),(R (R Z7474 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z997,(R (R Z4874 u8 8) u102 102),Z997,Z997⟩,⟨(R u45 Z1880 45),Z5426,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2817,(R (R Z6340 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z290,Z4213,Z7749,Z290⟩,⟨Z1164,Z5006,Z1164,Z1164⟩,⟨Z2225,Z5579,Z2225,Z2225⟩,⟨(R u60 Z3067 60),Z6554,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4474 u27 27) u91 91),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1425,(R (R (R Z5129 u27 27) u91 91) u102 102),Z1425,Z1425⟩,⟨(R u109 Z2409 109),(R Z5802 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3430,(R Z6860 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z714,(R Z4758 u8 8),Z714,Z714⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5259 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2590 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3719,(R (R Z7293 u16 16) u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4062,Z7498,(R Z163 u8 8)⟩,⟨Z1023,Z4921,Z1023,Z1023⟩,⟨(R u103 (R u99 Z2016 99) 103),(R (R Z5450 u27 27) u91 91),(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨(R u24 Z2856 24),Z6384,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z331,Z4314,(R Z7813 u104 104),Z331⟩,⟨(R u24 Z1214 24),Z5057,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u106 Z2270 106),(R Z5620 u102 102),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3198,(R Z6620 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z551,(R Z4517 u102 102),Z551,Z551⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5161 u102 102),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5980,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3491,(R (R Z6939 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4788 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5303,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2651,Z6156,Z2651,Z2651⟩,⟨Z3765,(R (R Z7400 u16 16) u80 80),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3830,(R (R Z7434 u16 16) u80 80),(R (R u65 Z34 65) u97 97)⟩,⟨Z926,(R (R Z4817 u8 8) u102 102),Z926,Z926⟩,⟨(R u103 (R u99 Z1808 99) 103),Z5347,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨Z2748,(R (R Z6236 u16 16) u80 80),Z2748,Z2748⟩⟩,⟨⟨Z188,Z4126,Z7595,Z188⟩,⟨Z1091,Z4955,Z1091,Z1091⟩,⟨(R u106 Z2164 106),Z5504,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2946,Z6432,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4375 u27 27) u91 91),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1321,Z5086,Z1321,Z1321⟩,⟨(R u109 Z2319 109),(R (R (R Z5675 u27 27) u91 91) u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z6696,Z3319,Z3319⟩⟩,⟨⟨(R Z591 u16 16),(R Z4613 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1496 93),(R Z5213 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6034,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨Z3566,(R (R Z7080 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u65 Z66 65)⟩,⟨(R Z984 u91 91),(R (R (R Z4847 u8 8) u27 27) u91 91),(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u99 Z1846 99),(R Z5388 u102 102),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2782,(R (R Z6310 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z256,Z4170,(R (R Z7711 u64 64) u104 104),Z256⟩,⟨(R Z1143 u88 88),(R Z4982 u102 102),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u106 Z2187 106),Z5536,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z3046 u124 124) u127 127),Z6518,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z488,Z4430,Z488,Z488⟩,⟨Z1348,Z5110,Z1348,Z1348⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z5723 u102 102),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3373,(R (R Z6791 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4741 u8 8),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),Z5241,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2554 113),Z6078,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3656,(R (R Z7192 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u8 8),(R (R Z7480 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R u24 Z1001 24),Z4905,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨(R u103 Z2829 103),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z297 u102 102),Z4231,(R Z7768 u64 64),(R Z297 u102 102)⟩,⟨(R Z1195 u88 88),Z5015,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2238,(R (R Z5593 u27 27) u91 91),Z2238,Z2238⟩,⟨(R (R u60 Z3077 60) u64 64),Z6562,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z512,(R (R Z4489 u27 27) u91 91),Z512,Z512⟩,⟨(R u60 Z1429 60),(R (R Z5136 u27 27) u91 91),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2421 109),Z5855,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3452,Z6864,Z3452,Z3452⟩⟩,⟨⟨(R Z721 u80 80),(R Z4768 u8 8),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),Z5266,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2605 113),Z6120,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3735,(R (R Z7302 u16 16) u80 80),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4070,Z7516,(R Z167 u8 8)⟩,⟨Z1030,(R (R Z4925 u27 27) u91 91),Z1030,Z1030⟩,⟨(R u103 Z2023 103),Z5458,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2868,Z6392,Z2868,Z2868⟩⟩,⟨⟨(R u103 Z335 103),Z4326,Z7833,(R u103 Z335 103)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5061 u27 27) u91 91),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R u106 Z2279 106),Z5639,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3209,Z6630,Z3209,Z3209⟩⟩,⟨⟨(R Z561 u91 91),Z4531,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u29 Z1473 29),Z5181,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2487 u80 80) u104 104),Z5992,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3498,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4795 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5314,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2667,Z6164,Z2667,Z2667⟩,⟨Z3774,(R (R Z7405 u16 16) u80 80),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35502 ok35502)
