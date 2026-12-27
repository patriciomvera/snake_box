import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28988 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871082819614) (lf 57349) (lf 57349)) (node (lf 88859811120685952352403462) (lf 13690830888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 11953940565911115702338) (lf 738665108900970504) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7584161833) (lf 127557845188696) (lf 7584161833) (lf 7584161833))) (node (node (lf 9731907717) (lf 954875284275494988) (lf 9731907717) (lf 9731907717)) (node (lf 91276186993368266130636814) (lf 131953475846196) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100949364644900102929465414) (lf 1153029266142167052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443662517) (lf 8781478932684030279718) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731948680) (lf 1080976070419546188) (lf 9731948680) (lf 9731948680)) (node (lf 1499191) (lf 698140415009931276) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 127553281785876) (lf 6510288983) (lf 6510288983)) (node (lf 3375385) (lf 9076770962947600744504) (lf 3375385) (lf 3375385))) (node (node (lf 1261056277933637652) (lf 94568603549726) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1564851) (lf 140748495478820) (lf 1564851) (lf 1564851)) (node (lf 1585320401457348696) (lf 107763145932836) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391821))) (node (node (node (lf 1597579) (lf 1080949679992627228) (lf 1597579) (lf 1597579)) (node (lf 57727649128487) (lf 95669054717996) (lf 57727649128487) (lf 57727649128487)) (node (lf 12027736550504384708614) (lf 9076545756577952743432) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 135256305746036) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270128132100) (lf 15033983072) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62125695688749) (lf 112163071557696) (lf 62125695688749) (lf 62125695688749)) (node (lf 14295916691) (lf 91268994875406) (lf 14295916691) (lf 14295916691)) (node (lf 135805122822326) (lf 891813885987192880) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 3556941829) (lf 810733698323644444) (lf 3556941829) (lf 3556941829)) (node (lf 135802102669479) (lf 85221681004558) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 1071938082557263892) (lf 761883) (lf 761883)) (node (lf 3178789) (lf 1107994367903793222) (lf 3178789) (lf 3178789))) (node (node (lf 10478164998020038606868) (lf 864777995108745246) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581245) (lf 1071957876786708536) (lf 1581245) (lf 1581245)) (node (lf 1876131) (lf 11140956198) (lf 1876131) (lf 1876131)) (lf 3424599))) (node (node (node (lf 11074084997) (lf 123156241842216) (lf 11074084997) (lf 11074084997)) (node (lf 3154468875) (lf 131952938975276) (lf 3154468875) (lf 3154468875)) (node (lf 118760544960648) (lf 828737105475076104) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856946281) (lf 90167201628196) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112711552966797) (lf 10604380190) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 1153012773601722382) (lf 134704738771093) (lf 134704738771093)) (node (lf 17248985309) (lf 1107994367903711280) (lf 17248985309) (lf 17248985309))) (node (node (lf 954862087519248516) (lf 8264961085922410414108) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3825655849) (lf 10067337238) (lf 3825655849) (lf 3825655849)) (node (lf 1663131) (lf 135249997512726) (lf 1663131) (lf 1663131)) (node (lf 3211569) (lf 17180754000) (lf 3211569) (lf 3211569))) (node (node (lf 855771350710796430) (lf 8265105202209998159902) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 118757658558552) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 108863999754296) (lf 7852564549) (lf 7852564549)) (lf 3309923))) (node (node (node (lf 4764917767) (lf 1080962874132160564) (lf 4764917767) (lf 4764917767)) (node (lf 90673421238059478307651620) (lf 117659421818926) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162573) (lf 9395896332) (lf 59928820162573) (lf 59928820162573)) (node (lf 140753663541480) (lf 1153049058962374692) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 96216999387275) (lf 918829991159496750) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702322573477) (lf 698134917183275016) (lf 134702322573477) (lf 134702322573477)) (node (lf 122610110881943) (lf 972855590743834638) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326211) (lf 130849266565168) (lf 3326211) (lf 3326211))) (node (node (lf 963857191810515078) (lf 8855401011470265925660) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12886417590) (lf 15570526312) (lf 12886417590) (lf 12886417590)) (node (lf 1810637) (lf 8560117995003019984918) (lf 1810637) (lf 1810637)) (lf 3408193)) (node (node (lf 88255274414891845003001860) (lf 864790088797028392) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 7305586267904576503816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 17181474884) (lf 7449927719) (lf 7449927719)) (lf 3408241)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087408206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 639016) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115943859833552900) (lf 8560027915313891016712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957033582820) (lf 135254426697816) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 5033271307) (lf 117653516173379) (lf 5033271307) (lf 5033271307)) (node (lf 131403384971407) (lf 105565330604086) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843434573) (lf 140746884251660) (lf 62127843434573) (lf 62127843434573)) (node (lf 1103514964915290292) (lf 8560181054193896308774) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10134659219) (lf 14228258900) (lf 10134659219) (lf 10134659219)) (node (lf 93694038668630720082395158) (lf 85221546786828) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 17181081620) (lf 6510288981) (lf 6510288981)) (node (lf 3522841) (lf 9076870042139403075640) (lf 3522841) (lf 3522841))) (node (node (lf 1269787) (lf 7822203200455068467230) (lf 1269787) (lf 1269787)) (node (lf 1466523) (lf 1044926383417786406) (lf 1466523) (lf 1466523)) (node (lf 141302345490649) (lf 127554355527716) (lf 141302345490649) (lf 141302345490649)) (lf 3539279))) (node (node (node (lf 1089541) (lf 13087506460) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 918828887218683948) (lf 31339370061861) (lf 31339370061861)) (node (lf 1035945575395639430) (lf 891787497708060680) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856700463) (lf 6789149506826970382372) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95118293049483) (lf 774704907478728732) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416605737) (lf 8265096213702441074752) (lf 35737416605737) (lf 35737416605737)) (node (lf 46734814781461) (lf 108861181181966) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986913337) (lf 101162317971504) (lf 7986913337) (lf 7986913337))) (node (node (lf 99516339626131) (lf 954848888546983964) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 1044920335231418382) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 9076870022348193775636) (lf 680011) (lf 680011)) (node (lf 3326245) (lf 1153049061244076102) (lf 3326245) (lf 3326245))) (node (node (lf 846763051944411276) (lf 8855301933377975222302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 1044942876092203076) (lf 12684992669) (lf 12684992669)) (node (lf 1892515) (lf 17181229094) (lf 1892515) (lf 1892515)) (lf 3391835))) (node (node (node (lf 13221601413) (lf 918828892922937388) (lf 13221601413) (lf 13221601413)) (node (lf 15772000427) (lf 100067235512366) (lf 15772000427) (lf 15772000427)) (node (lf 127557845942408) (lf 882780299124572168) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129856913457) (lf 140748494602276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980976582794) (lf 105562780467240) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8929043885775664726162) (lf 1080981565829988430) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406036) (lf 78070694674446) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16376365244) (lf 7248412720) (lf 16376365244) (lf 16376365244))) (node (node (lf 5838725143) (lf 8265006121918684200988) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 1071941933532561430) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 747680004737122326) (lf 6510321741) (lf 6510321741)) (node (lf 3391797) (lf 9076870059731589120088) (lf 3391797) (lf 3391797))) (node (node (lf 8191210140077751713934) (lf 131951999451166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 864796144030826654) (lf 134150821412972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15638241477) (lf 12348915768) (lf 15638241477) (lf 15638241477)) (lf 3309929))) (node (node (node (lf 11208302727) (lf 12215148598) (lf 11208302727) (lf 11208302727)) (node (lf 846771849111306380) (lf 8264961099116549947444) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 135249326424076) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986896979) (lf 882796790993518630) (lf 7986896979) (lf 7986896979))) (node (node (lf 96217938911371) (lf 954862086713409588) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859493557) (lf 747682759421771784) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804653068487) (lf 1153052356020912142) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 140753998102576) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551422750854) (lf 774706000279437342) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 499755) (lf 16510050422) (lf 499755) (lf 499755)) (node (lf 6510338135) (lf 8560181045397803286550) (lf 6510338135) (lf 6510338135)) (lf 3522881)) (node (node (lf 125905692565637) (lf 864791188308672552) (lf 125905692565637) (lf 125905692565637)) (node (lf 140750441906360) (lf 9127198728) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 13288439878) (lf 16040927463) (lf 16040927463)) (lf 3277173)))) (node (node (node (node (lf 1335429) (lf 1597584) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295801989) (lf 747672308155727880) (lf 14295801989) (lf 14295801989)) (node (lf 16040943787) (lf 134155988795496) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 639043) (lf 13624254603) (lf 13624254603)) (node (lf 131404458745999) (lf 12214452278) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513262256791076940) (lf 81373390077966) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7986667575) (lf 1107976775717748774) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 6420178592157042720796) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 972862741059141644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 882786895388868628) (lf 14564384981) (lf 14564384981)) (node (lf 3473693) (lf 1107993268392165444) (lf 3473693) (lf 3473693))) (node (node (lf 221195) (lf 810734799580200990) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 10402529328) (lf 4362575917) (lf 4362575917)) (node (lf 140752589668568) (lf 135250937036836) (lf 140752589668568) (lf 140752589668568)) (lf 3293521))) (node (node (node (lf 4630585349) (lf 918841536971112478) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999397) (lf 954857684640317484) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638143175) (lf 74774038839304) (lf 15638143175) (lf 15638143175)) (node (lf 132507192058031) (lf 747687705345048612) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95117487743109) (lf 954848892573876252) (lf 95117487743109) (lf 95117487743109)) (node (lf 11215908654132681343016) (lf 117660629778496) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 102762089264516544363790356) (lf 9530343438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852597337) (lf 107757508788272) (lf 7852597337) (lf 7852597337))) (node (node (lf 117108525670533) (lf 774704903049543708) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 738675560972320788) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810643) (lf 101165136543766) (lf 1810643) (lf 1810643)) (node (lf 3309863) (lf 1071975465952673872) (lf 3309863) (lf 3309863))) (node (node (lf 8117414155484147122316) (lf 112160789856286) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 108862053679174) (lf 4362592311) (lf 4362592311)) (node (lf 1990819) (lf 655408) (lf 1990819) (lf 1990819)) (lf 3408225))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8855301942174068244526) (lf 1417261) (lf 1417261)) (node (lf 5302214667) (lf 1153049057083326472) (lf 5302214667) (lf 5302214667)) (node (lf 62129722499121) (lf 828752498637864996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 25840603750411) (lf 810742500590780460) (lf 25840603750411) (lf 25840603750411)) (node (lf 64324987297813) (lf 8855401042256591503444) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106488855) (lf 140747018207246) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419248833) (lf 17180524592) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 100615985488019) (lf 112160655638556) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543145) (lf 13154607172) (lf 4362543145) (lf 4362543145)) (node (lf 6241755165) (lf 82468741185558) (lf 6241755165) (lf 6241755165)) (lf 3359031)) (node (node (lf 1368227) (lf 918828887084204072) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 639585917098639368) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 17181376568) (lf 15369543845) (lf 15369543845)) (lf 3195245))) (node (node (node (lf 13355835527) (lf 107215269249088) (lf 13355835527) (lf 13355835527)) (node (lf 846771849111306380) (lf 8855355988668131672116) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120960038027404) (lf 8781388846397831544844) (lf 120960038027404) (lf 120960038027404)) (node (lf 1108019665060905138) (lf 1044926379994775590) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 783713206245908618) (lf 12214992950) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702859460757) (lf 891797947497889800) (lf 134702859460757) (lf 134702859460757)) (node (lf 9076798002144061571222) (lf 90169885884436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227913) (lf 9076689898154307928120) (lf 3227913) (lf 3227913))) (node (node (lf 3825393673) (lf 86866653413406) (lf 3825393673) (lf 3825393673)) (node (lf 516139) (lf 828752501791981604) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 8560262110191096102934) (lf 6376054815) (lf 6376054815)) (lf 3227973)) (node (node (lf 1026919682161262724) (lf 12214255656) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 9127460872) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 17181491270) (lf 16577847527) (lf 16577847527)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 918841536836894748) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 15033172008) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 7969741112153366380552) (lf 1630279) (lf 1630279)) (node (lf 62129722662957) (lf 16509747308) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1155085) (lf 14362001475) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 117659958689846) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839167571) (lf 7305586271203111387150) (lf 5839167571) (lf 5839167571)) (node (lf 135805928259798) (lf 1153049059096592422) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3556941843) (lf 7895918118056491204636) (lf 3556941843) (lf 3556941843)) (node (lf 105015777091751) (lf 1098963530625744908) (lf 105015777091751) (lf 105015777091751)) (node (lf 778333) (lf 140747420860436) (lf 778333) (lf 778333)) (node (lf 3440927) (lf 1153049061109858372) (lf 3440927) (lf 3440927))) (node (node (lf 1269899) (lf 7527091324072197799966) (lf 1269899) (lf 1269899)) (node (lf 4094009373) (lf 882806692436803640) (lf 4094009373) (lf 4094009373)) (node (lf 1892581) (lf 107763280150566) (lf 1892581) (lf 1892581)) (lf 3490133))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128457) (lf 116559775957036) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564237449) (lf 7231952413996934955016) (lf 14564237449) (lf 14564237449)) (node (lf 131957436268718) (lf 882795691481890852) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 112711552868493) (lf 819742003264143390) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 7896161338824648720460) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 17181032462) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693418338862694456) (lf 108857020432432) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 954848892909928580) (lf 8855220867485170778140) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655861) (lf 972862741596012564) (lf 3825655861) (lf 3825655861)) (node (lf 1827019) (lf 118757322850326) (lf 1827019) (lf 1827019)) (node (lf 3457327) (lf 1099005860212703312) (lf 3457327) (lf 3457327))) (node (node (lf 10551960982613777399830) (lf 10603839518) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4228309023) (lf 118755510911056) (lf 4228309023) (lf 4228309023)) (node (lf 7047258181) (lf 15972810800) (lf 7047258181) (lf 7047258181)) (lf 3514795))) (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (node (lf 26941055082509) (lf 11677581358) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 9395634188) (lf 1679437) (lf 1679437)) (node (lf 13577312604388730732592) (lf 9076680879959936892964) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 43433863667727) (lf 94567664304172) (lf 43433863667727) (lf 43433863667727)) (node (lf 93091568025198314593222676) (lf 123159664394326) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103366625961301253300994070) (lf 9076626824669780443150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3195139) (lf 140751984590896) (lf 3195139) (lf 3195139))) (node (node (lf 118208171532423) (lf 10469621788) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 1269840) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 140747555078166) (lf 15101304989) (lf 15101304989)) (lf 3359035)) (node (node (lf 29140078370853) (lf 1008901980485435432) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187618913452080) (lf 666607514862911496) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047274567) (lf 127556503011396) (lf 7047274567) (lf 7047274567)) (lf 3162479))) (node (node (node (lf 1122313) (lf 13087801408) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 8265096207105371308084) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806791) (lf 1071933684510490636) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852564533) (lf 140748628820006) (lf 7852564533) (lf 7852564533))) (node (node (lf 79724123619464) (lf 1080969473349779520) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 1071941932593037320) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 107762072190996) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 1071957873766563896) (lf 3244301) (lf 3244301))) (node (node (lf 5972860937) (lf 7084324430306089467934) (lf 5972860937) (lf 5972860937)) (node (lf 1564861) (lf 1044925283906158628) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 1153056754604359702) (lf 14967038111) (lf 14967038111)) (lf 3211591)) (node (node (lf 56628540203047) (lf 1008911876090232872) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728707) (lf 130851011411976) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 15972810832) (lf 16577781927) (lf 16577781927)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 94567664214060) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 116553870327848) (lf 100617059360903) (lf 100617059360903)) (node (lf 11953868503918561476612) (lf 6789140484234552836104) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282160193960349040680) (lf 14496399448) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 79174032212100) (lf 1080976073842098252) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943850287122169870) (lf 7896071254737473241142) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100948774286038799349235726) (lf 891789699281633292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443547861) (lf 9076626837863919976486) (lf 16443547861) (lf 16443547861))) (node (node (lf 9731932296) (lf 13691387980) (lf 9731932296) (lf 9731932296)) (node (lf 31339772698647) (lf 10403020812) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 9932996628) (lf 6510288983) (lf 6510288983)) (node (lf 3408153) (lf 8781695115361749106744) (lf 3408153) (lf 3408153))) (node (node (lf 10330573028832359645192) (lf 7084333437505344225310) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1564843) (lf 91269867372582) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348688) (lf 108862657576996) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457357))) (node (node (node (lf 1335443) (lf 1080971123422527516) (lf 1335443) (lf 1335443)) (node (lf 31338833174537) (lf 98967589650476) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 1153012773199069192) (lf 15503909063) (lf 15503909063)) (node (lf 62129856929871) (lf 17181868148) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 86321394720907) (lf 16107044931) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622121) (lf 963875879145553984) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 9529851918) (lf 14430134419) (lf 14430134419)) (node (lf 1112522164304265398) (lf 101160438923312) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5704425477) (lf 864776894657396764) (lf 5704425477) (lf 5704425477)) (node (lf 135802102669463) (lf 828747553117241358) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 1098959680724140052) (lf 778323) (lf 778323)) (node (lf 3195173) (lf 8560262136579375169606) (lf 3195173) (lf 3195173))) (node (node (lf 10478164998020038606860) (lf 7822284265248361283614) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 1107986671658254392) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 130853024677926) (lf 1925351) (lf 1925351)) (lf 3490135))) (node (node (node (lf 13221568645) (lf 1335336) (lf 13221568645) (lf 13221568645)) (node (lf 7181033515) (lf 98967723868206) (lf 7181033515) (lf 7181033515)) (node (lf 127556637982856) (lf 8781478916191355863048) (lf 127556637982856) (lf 127556637982856)) (node (lf 62129856946257) (lf 1071946878650023972) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6346382602072256233604) (lf 94567664025640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 131955086458956) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 828740400520232974) (lf 134704470204565) (lf 134704470204565)) (node (lf 17181868220) (lf 140750776483888) (lf 17181868220) (lf 17181868220))) (node (node (lf 1237015) (lf 100066027552796) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 738675561106538518) (lf 3825655849) (lf 3825655849)) (node (lf 999920077649821850) (lf 17181098006) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3244337) (lf 1108016358136594512) (lf 3244337) (lf 3244337))) (node (node (lf 999886538786652302) (lf 8855401012569777553438) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 127553751580776) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 12348686392) (lf 7852564517) (lf 7852564517)) (lf 3342691))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 123156980039726) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 127552744914956) (lf 59928551661581) (lf 59928551661581)) (node (lf 17181843688) (lf 1071946878650515492) (lf 17181843688) (lf 17181843688))) (node (node (lf 87420906365063) (lf 95667175931950) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573461) (lf 698140414741495816) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311441649815) (lf 140747018469390) (lf 119311441649815) (lf 119311441649815)) (node (lf 3350935) (lf 17180753968) (lf 3350935) (lf 3350935))) (node (node (lf 963870386419851410) (lf 117658213859356) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12886417588) (lf 1269868) (lf 12886417588) (lf 12886417588)) (node (lf 14832738461) (lf 9076626829067826954262) (lf 14832738461) (lf 14832738461)) (lf 3440961)) (node (node (lf 88255274414894044026257412) (lf 98961281417256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231151800) (lf 675614716265152520) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 13288210502) (lf 7986798663) (lf 7986798663)) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 116557896908867) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 963886874261880872) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295867589) (lf 738665112927502344) (lf 14295867589) (lf 14295867589)) (node (lf 7449976939) (lf 17181638744) (lf 7449976939) (lf 7449976939))) (node (node (lf 80396297311661228071944203) (lf 117660831105102) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 105015105872015) (lf 918834384776822838) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192783) (lf 972854492574449676) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023543) (lf 972868784883367974) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 14362476630) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 828747552983023628) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 729173) (lf 738671705970737172) (lf 729173) (lf 729173)) (node (lf 3375389) (lf 972885277557784644) (lf 3375389) (lf 3375389))) (node (node (lf 237595) (lf 8264925058224903012382) (lf 237595) (lf 237595)) (node (lf 1400987) (lf 91269867864102) (lf 1400987) (lf 1400987)) (node (lf 141302345474265) (lf 11006738468) (lf 141302345474265) (lf 141302345474265)) (lf 3178833))) (node (node (node (lf 872488965) (lf 89620801191966) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 7822338316140471222316) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564253893) (lf 74772159791112) (lf 14564253893) (lf 14564253893)) (node (lf 13503521126143666995278) (lf 7305658340891777351716) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 112710479093899) (lf 810733704497758236) (lf 112710479093899) (lf 112710479093899)) (node (lf 62125695672361) (lf 8855392024062220468288) (lf 62125695672361) (lf 62125695672361)) (node (lf 64327403610181) (lf 9530114062) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986815065) (lf 1071957873766367280) (lf 7986815065) (lf 7986815065))) (node (node (lf 117108525670547) (lf 1080949679992406044) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 85221681496078) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679963) (lf 90170020102166) (lf 679963) (lf 679963)) (node (lf 3162407) (lf 1153056757825585222) (lf 3162407) (lf 3162407))) (node (node (lf 990878240020267148) (lf 105563719991326) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548461) (lf 107762542280772) (lf 1548461) (lf 1548461)) (node (lf 1990891) (lf 12348489776) (lf 1990891) (lf 1990891)) (lf 3440987))) (node (node (node (lf 11074183301) (lf 918841537910636588) (lf 11074183301) (lf 11074183301)) (node (lf 11745452171) (lf 7527136368864564609070) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 972852292208951304) (lf 1663051) (lf 1663051)) (node (lf 62129856716849) (lf 7231952429390097743908) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046286980775231620) (lf 116557896908840) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 14362001486) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1044913185855242254) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248952545) (lf 130849266335792) (lf 17248952545) (lf 17248952545))) (node (node (lf 5838921751) (lf 8855301932278463594524) (lf 5838921751) (lf 5838921751)) (node (lf 4362543157) (lf 11007123492) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 7305658333195195957270) (lf 6510321693) (lf 6510321693)) (node (lf 3424565) (lf 1153056760107286632) (lf 3424565) (lf 3424565))) (node (node (lf 303139) (lf 783720896249823272) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 135250333057132) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 130854232637496) (lf 15638241445) (lf 15638241445)) (lf 3342697))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (node (lf 103365704237220) (lf 100067638165556) (lf 103365704237220) (lf 103365704237220)) (node (lf 120960038027460) (lf 17181016076) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577896691) (lf 891803990382477350) (lf 16577896691) (lf 16577896691))) (node (node (lf 96217938911367) (lf 12080775220) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 85221278351368) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1153056754067488782) (lf 135804116066455) (lf 135804116066455)) (node (lf 3383707) (lf 9076680890955053170744) (lf 3383707) (lf 3383707))) (node (node (lf 1543675913) (lf 819741997224230942) (lf 1543675913) (lf 1543675913)) (node (lf 499739) (lf 2097307) (lf 499739) (lf 499739)) (node (lf 6510338127) (lf 9076689879462610255894) (lf 6510338127) (lf 6510338127)) (lf 3547567)) (node (node (lf 810742502000967812) (lf 963870381587218472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 101164197019656) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 130855172161606) (lf 16577798375) (lf 16577798375)) (lf 3211639)))) (node (node (node (node (lf 1597573) (lf 89620666974236) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1008923970718318632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15369543813) (lf 6789149491433807593480) (lf 15369543813) (lf 15369543813)) (node (lf 15772246187) (lf 135255500439656) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 1597518) (lf 13624270987) (lf 13624270987)) (node (lf 855780147877691534) (lf 8265096208204882935862) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271052884099148) (lf 1153002877996924942) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 13798700558169410289718) (lf 140748629082150) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 7748434236364146507923) (lf 7084261378811794538524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1044920335097200652) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 81369229557780) (lf 15101272279) (lf 15101272279)) (node (lf 3522845) (lf 140750642348100) (lf 3522845) (lf 3522845))) (node (node (lf 1286299) (lf 8855247890182446678046) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 127553751547952) (lf 4362575901) (lf 4362575901)) (node (lf 140752589652184) (lf 17181212708) (lf 140752589652184) (lf 140752589652184)) (lf 3195219))) (node (node (node (lf 2483134469) (lf 107212987547678) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 963864884029276204) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564253833) (lf 1071931485487235080) (lf 14564253833) (lf 14564253833)) (node (lf 131957436268774) (lf 9076545771971115532324) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 112709673787525) (lf 10470162460) (lf 112709673787525) (lf 112709673787525)) (node (lf 11216124826914795126824) (lf 123158187999296) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 102762974726248130400632852) (lf 130851414065166) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852597305) (lf 1044942872669356080) (lf 7852597305) (lf 7852597305))) (node (node (lf 117110136348821) (lf 8855211860285916020764) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 747682760227078164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810635) (lf 107762206408726) (lf 1810635) (lf 1810635)) (node (lf 3326247) (lf 1098997064119550032) (lf 3326247) (lf 3326247))) (node (node (lf 1302559) (lf 954849988058923038) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 108862053908550) (lf 4362592303) (lf 4362592303)) (node (lf 8929278100447367282850) (lf 14496235568) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 13087637548) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 105564793733166) (lf 26941055131685) (lf 26941055131685)) (node (lf 15772262603) (lf 666609716033650700) (lf 15772262603) (lf 15772262603)) (node (lf 62129454063665) (lf 8781478931584518651940) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43432789794827) (lf 819749699845537836) (lf 43432789794827) (lf 43432789794827)) (node (lf 93089501971846011145191444) (lf 117661971955796) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254295) (lf 828740402130911246) (lf 65426915254295) (lf 65426915254295)) (node (lf 141303352131776) (lf 1044953867785797680) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118208171532435) (lf 954848888547295260) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543145) (lf 13154345028) (lf 4362543145) (lf 4362543145)) (node (lf 15101305045) (lf 972859988790083606) (lf 15101305045) (lf 15101305045)) (lf 3424567)) (node (node (lf 1400995) (lf 1080958476085461032) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 6789041405042750504968) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 108864805060676) (lf 1892455) (lf 1892455)) (lf 3244397))) (node (node (node (lf 11208417415) (lf 954868679756505152) (lf 11208417415) (lf 11208417415)) (node (lf 103365704188044) (lf 112162266251316) (lf 103365704188044) (lf 103365704188044)) (node (lf 990904631520952460) (lf 828739301008605196) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007157) (lf 91266713255974) (lf 2007157) (lf 2007157))) (node (node (lf 783713206245908614) (lf 918839886764146752) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322458773) (lf 85221278613512) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 91269397528596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293449) (lf 972878680488017976) (lf 3293449) (lf 3293449))) (node (node (lf 5972877321) (lf 963857187447570462) (lf 5972877321) (lf 5972877321)) (node (lf 516123) (lf 882795697320525860) (lf 516123) (lf 516123)) (node (lf 6375989279) (lf 9076843001849941131286) (lf 6375989279) (lf 6375989279)) (lf 3293509)) (node (node (lf 8412526040113556504708) (lf 918839882200645672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 118756383326216) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 14496235600) (lf 16040911047) (lf 16040911047)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 85767142006812) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 16107044904) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504854511682) (lf 8560036922513145774088) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722466349) (lf 2097260) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 24740957888523) (lf 14362894422) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071961176664227982) (lf 123157516910646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7718215763) (lf 7969669057857863204878) (lf 7718215763) (lf 7718215763)) (node (lf 135805928259766) (lf 1153055656166457382) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1946329093) (lf 8264852999531353325596) (lf 1946329093) (lf 1946329093)) (node (lf 105015777091735) (lf 10403037198) (lf 105015777091735) (lf 105015777091735)) (node (lf 761939) (lf 8560117993903508357140) (lf 761939) (lf 761939)) (node (lf 3473695) (lf 140750642577476) (lf 3473695) (lf 3473695))) (node (node (lf 1286173) (lf 8264961087021922041886) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 891813891691561016) (lf 12953559221) (lf 12953559221)) (node (lf 1925349) (lf 11140726822) (lf 1925349) (lf 1925349)) (lf 3539285))) (node (node (node (lf 4630814725) (lf 13087522846) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 8855401020266358947884) (lf 57728185999369) (lf 57728185999369)) (node (lf 15637979273) (lf 7305739390291907379208) (lf 15637979273) (lf 15637979273)) (node (lf 131957436235950) (lf 891802890870849572) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 95118293049477) (lf 918821195066474526) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691421747) (lf 8265096220299510841420) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 738668407435853838) (lf 121510599237781) (lf 121510599237781)) (node (lf 1693418338057388088) (lf 972886377069330480) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 954862087519248530) (lf 95667980976156) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825655861) (lf 85222084149268) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 127553416003606) (lf 1826971) (lf 1826971)) (node (lf 3506479) (lf 140753058463824) (lf 3506479) (lf 3506479))) (node (node (lf 10551960982613777399822) (lf 8265096195010743402526) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228243487) (lf 127553751547984) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 16509747248) (lf 7047258149) (lf 7047258149)) (lf 3539297))) (node (node (node (lf 2617368583) (lf 11677491246) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416805) (lf 8855392014166615818286) (lf 59926672416805) (lf 59926672416805)) (node (lf 42336231399437) (lf 101164465455116) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363561) (lf 8560181053094384680996) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961593105863866925062) (lf 1080958478233501740) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 101716973740197) (lf 131955757547606) (lf 101716973740197) (lf 101716973740197)) (node (lf 103367511432038939215151126) (lf 1153029266276384782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3219847) (lf 1071984262045827120) (lf 3219847) (lf 3219847))) (node (node (lf 118209782210711) (lf 8265096193911231774748) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897460) (lf 1007696) (lf 105565532897460) (lf 105565532897460)) (node (lf 14832804045) (lf 7305739397988488773654) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 88253503491431971867082756) (lf 1080959575597105192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744825) (lf 666607517010395144) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 13154222148) (lf 7047274535) (lf 7047274535)) (lf 3244399))) (node (node (node (lf 2751537159) (lf 112155421147203) (lf 2751537159) (lf 2751537159)) (node (lf 61026184060943) (lf 116560312827956) (lf 61026184060943) (lf 61026184060943)) (node (lf 44535523106831) (lf 828739304498331660) (lf 44535523106831) (lf 44535523106831)) (node (lf 7852433461) (lf 7305739406784581795878) (lf 7852433461) (lf 7852433461))) (node (node (lf 79724123619464) (lf 12886081600) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 1107970729612066824) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 108861583835156) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293453) (lf 1107986671322398776) (lf 3293453) (lf 3293453))) (node (node (lf 5973155861) (lf 7527046288075924013086) (lf 5973155861) (lf 5973155861)) (node (lf 1548467) (lf 90170356236324) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 91270471270436) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 88859811120685952419553314) (lf 1080969471201902632) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1613893) (lf 135249057988616) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 16375513168) (lf 15503777959) (lf 15503777959)) (lf 3219847))))) (node (node (node (node (node (lf 90119) (lf 107213927612460) (lf 90119) (lf 90119)) (node (lf 127005875364007) (lf 117653516173352) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940561512599404548) (lf 7305649318299359805448) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175145191) (lf 130856380121176) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 13690830915) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 8265006136212335362102) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465358) (lf 972854491232206860) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16443547829) (lf 1153022670817132582) (lf 16443547829) (lf 16443547829))) (node (node (lf 1204243) (lf 131951059927118) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 738675560435449868) (lf 65424767508519) (lf 65424767508519)) (node (lf 729175) (lf 130851816718356) (lf 729175) (lf 729175)) (node (lf 3424537) (lf 1153049060304551992) (lf 3424537) (lf 3424537))) (node (node (lf 1261056277933637640) (lf 7527055295275178770462) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1564827) (lf 828753601303609382) (lf 1564827) (lf 1564827)) (node (lf 1585320401457315920) (lf 11006509092) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359055))) (node (node (node (lf 1597587) (lf 10469269532) (lf 1597587) (lf 1597587)) (node (lf 57728185999399) (lf 100067101294636) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 828737101985349640) (lf 14430036103) (lf 14430036103)) (node (lf 62129856929839) (lf 17181884534) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95117487743115) (lf 16107724912) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695688745) (lf 1080969471202017344) (lf 62125695688745) (lf 62125695688745)) (node (lf 8929188018558074372242) (lf 101164599672846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986913385) (lf 972878680487821360) (lf 7986913385) (lf 7986913385))) (node (node (lf 5704687637) (lf 918820090991149084) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 891797947900542990) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 1107966880113098772) (lf 1007711) (lf 1007711)) (node (lf 3227941) (lf 9076770970644182138950) (lf 3227941) (lf 3227941))) (node (node (lf 85837127663780156267462668) (lf 7896071241543333707806) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058205) (lf 891820488761327684) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 134151559610406) (lf 1990887) (lf 1990887)) (lf 3539287))) (node (node (node (lf 10000375941) (lf 1597480) (lf 10000375941) (lf 10000375941)) (node (lf 11745468587) (lf 819750794927980590) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874094915720) (lf 9076626821371245559816) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 62129856946225) (lf 1098968476816900132) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7526974222789667537028) (lf 95667175669800) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 1080980466318344270) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406084) (lf 882783596853985294) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140753864720572) (lf 118753162035248) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 2080563207) (lf 7822284264148849655836) (lf 2080563207) (lf 2080563207)) (node (lf 466999) (lf 882790749182656534) (lf 466999) (lf 466999)) (node (lf 1810525) (lf 738672805482364950) (lf 1810525) (lf 1810525)) (node (lf 3326257) (lf 140753998102608) (lf 3326257) (lf 3326257))) (node (node (lf 999903581552459926) (lf 117658348077086) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 1071984265065775208) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 118759604551736) (lf 6778560549) (lf 6778560549)) (lf 3178857))) (node (node (node (lf 9597689991) (lf 12080144436) (lf 9597689991) (lf 9597689991)) (node (lf 95119232770189) (lf 131953073193006) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 9396125708) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990771) (lf 1153055656032239652) (lf 1990771) (lf 1990771))) (node (node (lf 96216999387271) (lf 1080959577745129518) (lf 96216999387271) (lf 96216999387271)) (node (lf 103916265447589) (lf 10402988040) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804250415255) (lf 9076770939857856561166) (lf 135804250415255) (lf 135804250415255)) (node (lf 3449251) (lf 1108016358136594480) (lf 3449251) (lf 3449251))) (node (node (lf 963870385950048390) (lf 123155772080156) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516157) (lf 15973179502) (lf 516157) (lf 516157)) (node (lf 1810589) (lf 882787995705966614) (lf 1810589) (lf 1810589)) (lf 3473729)) (node (node (lf 99517413499013) (lf 954862082686615592) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922748) (lf 90169080578056) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 118760544075846) (lf 7986798631) (lf 7986798631)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 131954482741360) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 1008922871206674472) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15369609413) (lf 9076536749378697986056) (lf 15369609413) (lf 15369609413)) (node (lf 109412288176133265261412394) (lf 15570141288) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 9597722763) (lf 123156241842254) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746023) (lf 8265060179407863906358) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 1071933684510982156) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986896951) (lf 1044926379995037734) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 15033565280) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 882790748511567884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794713) (lf 6789140490831622602772) (lf 794713) (lf 794713)) (node (lf 3391773) (lf 107759387934788) (lf 3391773) (lf 3391773))) (node (node (lf 253979) (lf 8855220868584682405918) (lf 253979) (lf 253979)) (node (lf 855787295240175770) (lf 1098969578946330662) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 123709958095064) (lf 130852890460196) (lf 123709958095064) (lf 123709958095064)) (lf 3211601))) (node (node (node (lf 1409359877) (lf 864777994370547742) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128485) (lf 7896125292435443646508) (lf 57727649128485) (lf 57727649128485)) (node (lf 15637995717) (lf 972852292208689160) (lf 15637995717) (lf 15637995717)) (node (lf 110620845065368920025317422) (lf 7969741127546529169444) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552835723) (lf 864776900026302492) (lf 112711552835723) (lf 112711552835723)) (node (lf 62126769446957) (lf 116561118134336) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972254741) (lf 118756785979406) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986815033) (lf 1107986671322202160) (lf 7986815033) (lf 7986815033))) (node (node (lf 117110136283283) (lf 10469310492) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651925142) (lf 1071941932995690510) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608356753915930) (lf 91269531746326) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211559) (lf 1044953867785797712) (lf 3211559) (lf 3211559))) (node (node (lf 990895282651873428) (lf 918821190637289502) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548445) (lf 1071964473856475204) (lf 1548445) (lf 1548445)) (node (lf 1925315) (lf 13153894448) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 1080971124496269356) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 7822284274044454305838) (lf 15772016811) (lf 15772016811)) (node (lf 5302231115) (lf 1044909887320621064) (lf 5302231115) (lf 5302231115)) (node (lf 62129722695761) (lf 7305739405685070168100) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7527046286980976582788) (lf 1179688) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 64324987412517) (lf 15033172046) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 1071934784022118414) (lf 1761367) (lf 1761367)) (node (lf 17248952513) (lf 134148203872304) (lf 17248952513) (lf 17248952513))) (node (node (lf 47830836371463) (lf 105563585773596) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825639465) (lf 1269808) (lf 3825639465) (lf 3825639465)) (node (lf 6241820749) (lf 747680006884605974) (lf 6241820749) (lf 6241820749)) (node (lf 3506485) (lf 1153056760509939822) (lf 3506485) (lf 3506485))) (node (node (lf 319523) (lf 810742494416699432) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 630578719991365640) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443547845) (lf 134152767569976) (lf 16443547845) (lf 16443547845)) (lf 3359083))) (node (node (node (lf 10134610055) (lf 13087719478) (lf 10134610055) (lf 10134610055)) (node (lf 95119165653132) (lf 8265006135112823734324) (lf 95119165653132) (lf 95119165653132)) (node (lf 990904631520952460) (lf 6789140486433576091660) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443662547) (lf 91264834207782) (lf 16443662547) (lf 16443662547))) (node (node (lf 711647915559436422) (lf 864791193677463606) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025317) (lf 828747552714588168) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571270) (lf 82473304375316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 7969885253729721565240) (lf 3178761) (lf 3178761))) (node (node (lf 3825393685) (lf 864777994169024542) (lf 3825393685) (lf 3825393685)) (node (lf 1007677) (lf 747687708499165220) (lf 1007677) (lf 1007677)) (node (lf 6510338079) (lf 972859988790345750) (lf 6510338079) (lf 6510338079)) (lf 3178821)) (node (node (lf 1026919682631049378) (lf 1008906378532012072) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 107761266884616) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 134153707094086) (lf 15638257863) (lf 15638257863)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 864776894858919964) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 1080981565829988392) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 7305658325498614562824) (lf 117111747289221) (lf 117111747289221)) (node (lf 130857655943338) (lf 17181769832) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 13624500363) (lf 14227767363) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260774) (lf 116560447045686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513271053890756686) (lf 675618012652552206) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 135805995245751) (lf 8560262118987189125158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1220629) (lf 711654508266242076) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 85221547278348) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272277) (lf 1044916484390125588) (lf 15101272277) (lf 15101272277)) (node (lf 3359007) (lf 972885278900027460) (lf 3359007) (lf 3359007))) (node (node (lf 1302683) (lf 98966650126366) (lf 1302683) (lf 1302683)) (node (lf 4094074925) (lf 10402758704) (lf 4094074925) (lf 4094074925)) (node (lf 843877) (lf 11140464678) (lf 843877) (lf 843877)) (lf 3391829))) (node (node (node (lf 4630618117) (lf 1008895937332641822) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061833) (lf 1080958476085739564) (lf 31339370061833) (lf 31339370061833)) (node (lf 15637995657) (lf 1107960283043069960) (lf 15637995657) (lf 15637995657)) (node (lf 1080995317913796782) (lf 1153012775078117412) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 95118293082253) (lf 774706006990356510) (lf 95118293082253) (lf 95118293082253)) (node (lf 11216124835161333678124) (lf 131954281152576) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 102762974708232082422267924) (lf 134149948997646) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852466233) (lf 1107993268392067120) (lf 7852466233) (lf 7852466233))) (node (node (lf 117110136283269) (lf 94568469331996) (lf 117110136283269) (lf 117110136283269)) (node (lf 1515577) (lf 891797948303196180) (lf 1515577) (lf 1515577)) (node (lf 1810587) (lf 108861718052886) (lf 1810587) (lf 1810587)) (node (lf 3391789) (lf 1108004263508508752) (lf 3391789) (lf 3391789))) (node (node (lf 10551816850382935736334) (lf 963857187447881758) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592287) (lf 1071965573368102982) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 15570108464) (lf 1876069) (lf 1876069)) (lf 3473761))) (node (node (node (lf 1543577607) (lf 1008901984982138926) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416811) (lf 112161863598126) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980235) (lf 90169349013516) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488510795824) (lf 8560172045895129923620) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 25840603750407) (lf 864785696119324716) (lf 25840603750407) (lf 25840603750407)) (node (lf 93091568025198314593337380) (lf 123159530176596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 65426781003847) (lf 7969822180245194080270) (lf 65426781003847) (lf 65426781003847)) (node (lf 3162371) (lf 1071975465952673840) (lf 3162371) (lf 3162371))) (node (node (lf 118209782145171) (lf 963856087936253980) (lf 118209782145171) (lf 118209782145171)) (node (lf 532537) (lf 13288562758) (lf 532537) (lf 532537)) (node (lf 15101305037) (lf 1044917583901753366) (lf 15101305037) (lf 15101305037)) (lf 3506487)) (node (node (lf 1466531) (lf 11543085096) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 8559928836122088685576) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7449944167) (lf 13153992772) (lf 7449944167) (lf 7449944167)) (lf 3309933))) (node (node (node (lf 13355901063) (lf 12886237248) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 12080234548) (lf 1433647) (lf 1433647)) (node (lf 120960037978252) (lf 891789696731316236) (lf 120960037978252) (lf 120960037978252)) (node (lf 7852679253) (lf 1071947978161651750) (lf 7852679253) (lf 7852679253))) (node (node (lf 783713206178758790) (lf 105562780581952) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 1044920334828765192) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 9932505108) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326217) (lf 1044936275599687736) (lf 3326217) (lf 3326217))) (node (node (lf 5973155863) (lf 1080950779504033822) (lf 5973155863) (lf 5973155863)) (node (lf 1007679) (lf 891802896575283236) (lf 1007679) (lf 1007679)) (node (lf 15101321431) (lf 1153049058022850582) (lf 15101321431) (lf 15101321431)) (lf 3342661)) (node (node (lf 1368103) (lf 105558351282216) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 127552476479496) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 15570108496) (lf 16040911015) (lf 16040911015)) (lf 3506553)))) (node (node (node (node (lf 1204363) (lf 107212853329948) (lf 1204363) (lf 1204363)) (node (lf 31339370061863) (lf 7084333445201925619756) (lf 31339370061863) (lf 31339370061863)) (node (lf 12027664488512300269574) (lf 747672312182259720) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429734148749317144652) (lf 135255903092846) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 42333143932939) (lf 15033172003) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189365801) (lf 131953610063926) (lf 26941189365801) (lf 26941189365801)) (node (lf 102158438002440724053245970) (lf 9076473702282449567758) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 135805928128694) (lf 1153056755678101542) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 3557007381) (lf 8855148809891132719132) (lf 3557007381) (lf 3557007381)) (node (lf 135802505339063) (lf 738675560569667598) (lf 135802505339063) (lf 135802505339063)) (node (lf 761931) (lf 972858889278717972) (lf 761931) (lf 761931)) (node (lf 3490079) (lf 972886377069412422) (lf 3490079) (lf 3490079))) (node (node (lf 10478020865789331144716) (lf 8855256897381701435422) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 1044936279022436408) (lf 12953559213) (lf 12953559213)) (node (lf 1990885) (lf 118758396592166) (lf 1990885) (lf 1990885)) (lf 3359063))) (node (node (node (lf 9463472261) (lf 94568939094056) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 117659287601196) (lf 1400875) (lf 1400875)) (node (lf 15638143113) (lf 828737103596027912) (lf 15638143113) (lf 15638143113)) (node (lf 131407344877742) (lf 972867685371478052) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112710479093893) (lf 86871082909726) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691405331) (lf 116561923440716) (lf 3691405331) (lf 3691405331)) (node (lf 134704738771141) (lf 747675606690611214) (lf 134704738771141) (lf 134704738771141)) (node (lf 1693417238545760312) (lf 1044943972181000240) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 954862087049461892) (lf 8264952078723155656732) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543159) (lf 1071941933398343700) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 10067214358) (lf 1728715) (lf 1728715)) (node (lf 3522863) (lf 130849266565200) (lf 3522863) (lf 3522863))) (node (node (lf 86441664369572064459407374) (lf 8855392005370522796062) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 10402758736) (lf 12953575607) (lf 12953575607)) (node (lf 7315693637) (lf 2097200) (lf 7315693637) (lf 7315693637)) (lf 3162467))) (node (node (node (lf 4764852231) (lf 13087653934) (lf 4764852231) (lf 4764852231)) (node (lf 59926672416781) (lf 116559910174766) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162629) (lf 107761535320076) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175186152) (lf 891802893421166628) (lf 16175186152) (lf 16175186152))) (node (node (lf 9961593105864873598982) (lf 11543904300) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973740181) (lf 131956428636256) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 7969885230639977381902) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 1108013059601662000) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145159) (lf 8855392004271011168284) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532897460) (lf 14496784472) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810645) (lf 828744800177422358) (lf 1810645) (lf 1810645)) (lf 3350935)) (node (node (lf 88255274414894044227608610) (lf 11677319208) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197728441) (lf 82472499068936) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986864231) (lf 130855037943876) (lf 7986864231) (lf 7986864231)) (lf 3285391))) (node (node (node (lf 1188972292462395396) (lf 112163272900684) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 25841409253391) (lf 117659824472116) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806735) (lf 7969876222341210996748) (lf 61028331806735) (lf 61028331806735)) (node (lf 13724904574675183108148) (lf 7969822193439333613606) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 79724123619464) (lf 112159850348620) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857884217955877012) (lf 698136016963354636) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973401685) (lf 9932767252) (lf 5973401685) (lf 5973401685)) (node (lf 3244303) (lf 140749837041720) (lf 3244303) (lf 3244303))) (node (node (lf 5973155849) (lf 774706002561171486) (lf 5973155849) (lf 5973155849)) (node (lf 1548459) (lf 1071946881670430756) (lf 1548459) (lf 1548459)) (node (lf 12986944728738600517712) (lf 11006246948) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293511)) (node (node (lf 88859811084653856798556166) (lf 12885426216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 17180983304) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266164902) (lf 16509747280) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3416479))))) (node (node (node (node (node (lf 548871) (lf 9664315459) (lf 548871) (lf 548871)) (node (lf 127005338427527) (lf 131948912164904) (lf 127005338427527) (lf 127005338427527)) (node (lf 11953940565910645915652) (lf 7969732104954111623176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 134154915053656) (lf 16175145189) (lf 16175145189))) (node (node (lf 1006739467) (lf 13691805772) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 8855301946572114755638) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 76973062357004) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443416757) (lf 8560172046994641551398) (lf 16443416757) (lf 16443416757))) (node (node (lf 82814444134824463330082835) (lf 1179726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424633159703) (lf 747682759690207244) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288981) (lf 135249863294996) (lf 6510288981) (lf 6510288981)) (node (lf 3490073) (lf 1071957873766793272) (lf 3490073) (lf 3490073))) (node (node (lf 1261056277933621256) (lf 783713201815928862) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1466539) (lf 882796796832153638) (lf 1466539) (lf 1466539)) (node (lf 1585320401323098192) (lf 118758262374436) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3457359))) (node (node (node (lf 7158066364012550996100) (lf 10469531676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 105564659515436) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 882780298319101960) (lf 15503777927) (lf 15503777927)) (node (lf 62129856897103) (lf 747687701318516772) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112709673787531) (lf 85771570970652) (lf 112709673787531) (lf 112709673787531)) (node (lf 62126769446959) (lf 12885540928) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 107761669537806) (lf 1744981) (lf 1744981)) (node (lf 7986913369) (lf 1044936275599491120) (lf 7986913369) (lf 7986913369))) (node (node (lf 46732801187861) (lf 85767141785628) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968320663) (lf 85221681266702) (lf 135801968320663) (lf 135801968320663)) (node (lf 778267) (lf 1153040261795479572) (lf 778267) (lf 778267)) (node (lf 3309861) (lf 9076843028238220197958) (lf 3309861) (lf 3309861))) (node (node (lf 103914386137229) (lf 8265006123018195828766) (lf 103914386137229) (lf 103914386137229)) (node (lf 1548469) (lf 107762542051396) (lf 1548469) (lf 1548469)) (node (lf 1892547) (lf 135251071254566) (lf 1892547) (lf 1892547)) (lf 3359067))) (node (node (node (lf 11074117765) (lf 918828887084204067) (lf 11074117765) (lf 11074117765)) (node (lf 11611234443) (lf 8264961095818015064110) (lf 11611234443) (lf 11611234443)) (node (lf 127557845958792) (lf 1153022668803866632) (lf 127557845958792) (lf 127557845958792)) (node (lf 62129856913489) (lf 1107975676205858852) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046280383705464964) (lf 100065222246440) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 14227767374) (lf 16308953267) (lf 16308953267)) (node (lf 8117540287063797563540) (lf 891790796242944014) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17181671612) (lf 127550328799280) (lf 17181671612) (lf 17181671612))) (node (node (lf 3691241495) (lf 7896071240443822080028) (lf 3691241495) (lf 3691241495)) (node (lf 35737953542185) (lf 85222218366998) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321749) (lf 7231862349700968775702) (lf 6510321749) (lf 6510321749)) (node (lf 3375413) (lf 9076843038133824847960) (lf 3375413) (lf 3375413))) (node (node (lf 999903581552459918) (lf 123155906297886) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 130852286480492) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 127555697705016) (lf 16443580645) (lf 16443580645)) (lf 3211625))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 7084369478396991160372) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 130851279847436) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 828753594659766310) (lf 7986913395) (lf 7986913395))) (node (node (lf 96217938927759) (lf 11678122030) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447573) (lf 738675560167014408) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116164807) (lf 1153049057485979662) (lf 135804116164807) (lf 135804116164807)) (node (lf 3482023) (lf 140753863868464) (lf 3482023) (lf 3482023))) (node (node (lf 963870386419851398) (lf 131951865233436) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 499763) (lf 15972917358) (lf 499763) (lf 499763)) (node (lf 1826911) (lf 891795194960723990) (lf 1826911) (lf 1826911)) (lf 3506497)) (node (node (lf 125906229502117) (lf 12080021544) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441922744) (lf 91268592222216) (lf 140750441922744) (lf 140750441922744)) (node (lf 6912794663) (lf 127556637229126) (lf 6912794663) (lf 6912794663)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 1179715) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1080980466318344232) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758931077) (lf 1153011673687425032) (lf 13758931077) (lf 13758931077)) (node (lf 16040943819) (lf 130857453863016) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 131954482479182) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 112162400469046) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716473473078771788) (lf 140746884481036) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986798647) (lf 91266713518118) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 16107307120) (lf 12013723795) (lf 12013723795)) (node (lf 93696104703966975552176150) (lf 85221547048972) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622509781) (lf 747678907372978196) (lf 123709622509781) (lf 123709622509781)) (node (lf 3440925) (lf 1098986069003206724) (lf 3440925) (lf 3440925))) (node (node (lf 221203) (lf 95668115193886) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 101165472088112) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668572) (lf 134151425392676) (lf 140752589668572) (lf 140752589668572)) (lf 3244369))) (node (node (node (lf 2483101701) (lf 918821190502998046) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 112161729380396) (lf 31338833158153) (lf 31338833158153)) (node (lf 13356277897) (lf 1044909887320358920) (lf 13356277897) (lf 13356277897)) (node (lf 132507192090799) (lf 8560036937906308562980) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321394720901) (lf 918820095554846748) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446953) (lf 8855401031261475225664) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 127552879132686) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986683961) (lf 140749836845104) (lf 7986683961) (lf 7986683961))) (node (node (lf 99516339626117) (lf 7527046286976412385308) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 10403086356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 10066722838) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 118754504278096) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651873420) (lf 8855355976573503766558) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 140750642962500) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 13288128560) (lf 1990851) (lf 1990851)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 11544059948) (lf 13221798021) (lf 13221798021)) (node (lf 8633859947400709554314) (lf 7896071250339426730030) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 1071931485487497224) (lf 7181279307) (lf 7181279307)) (node (lf 62129722695729) (lf 8560118002699601379364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1171471) (lf 783720902826508332) (lf 1171471) (lf 1171471)) (node (lf 31339638464533) (lf 16107044942) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 1107963581577953294) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248821441) (lf 135247849717808) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 8855355975473992138780) (lf 47832447049751) (lf 47832447049751)) (node (lf 466997) (lf 12349038648) (lf 466997) (lf 466997)) (node (lf 6241820701) (lf 891795194289455126) (lf 6241820701) (lf 6241820701)) (lf 3522869)) (node (node (lf 1351843) (lf 864785690750451752) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 6124958618387998687240) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 135252279214136) (lf 16443547813) (lf 16443547813)) (lf 3178861))) (node (node (node (lf 11208351879) (lf 918841539252813888) (lf 11208351879) (lf 11208351879)) (node (lf 103365704237196) (lf 105565196386356) (lf 103365704237196) (lf 103365704237196)) (node (lf 112713499443340) (lf 7305649320498383061004) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662515) (lf 972868784883105830) (lf 16443662515) (lf 16443662515))) (node (node (lf 783705509597364358) (lf 918834389206007862) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 134702591025301) (lf 882790748243132424) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 675621313334919188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211529) (lf 8560181064089500958776) (lf 3211529) (lf 3211529))) (node (node (lf 5972877333) (lf 918821190502776862) (lf 5972877333) (lf 5972877333)) (node (lf 516147) (lf 90170355744804) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 1107967979624726550) (lf 6376054863) (lf 6376054863)) (lf 3195205)) (node (node (lf 1026915284114751620) (lf 1080963973643681832) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 108860778528776) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 135253218738246) (lf 15638257831) (lf 15638257831)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 918820090991370268) (lf 1204359) (lf 1204359)) (node (lf 31338833174565) (lf 14362001448) (lf 31338833174565) (lf 31338833174565)) (node (lf 8412670172895966150788) (lf 747672310303211528) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129722712141) (lf 15972810860) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7453250302387237781643) (lf 14228676692) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 8265105215404137693238) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513271053890756684) (lf 6789077437138304417806) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 135805189939383) (lf 9076770953051996094502) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1946329107) (lf 7822131141761518780444) (lf 1946329107) (lf 1946329107)) (node (lf 135802102669491) (lf 1071941932861472780) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687700) (lf 81371108605972) (lf 123159866687700) (lf 123159866687700)) (node (lf 3408159) (lf 9076770969544670511172) (lf 3408159) (lf 3408159))) (node (node (lf 1269907) (lf 7084369466302363254814) (lf 1269907) (lf 1269907)) (node (lf 4094074909) (lf 17181138992) (lf 4094074909) (lf 4094074909)) (node (lf 106994141370981130044981282) (lf 101166210285606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 57728186064937) (lf 11543363628) (lf 57728186064937) (lf 57728186064937)) (node (lf 15638143173) (lf 140746615554056) (lf 15638143173) (lf 15638143173)) (node (lf 1080995317913796782) (lf 828752495148138532) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112710479126669) (lf 783713206245113886) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161333678120) (lf 13690847308) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 102762974726248130400518164) (lf 135249460641806) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7047159865) (lf 140750642249776) (lf 7047159865) (lf 7047159865))) (node (node (lf 810733704834072708) (lf 7084333436405832597532) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 85222083919892) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827027) (lf 10066984982) (lf 1827027) (lf 1827027)) (node (lf 3457325) (lf 127550597431376) (lf 3457325) (lf 3457325))) (node (node (lf 10551960965571011592206) (lf 1080950779504345118) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228309039) (lf 118753162035227) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 884784) (lf 7315726437) (lf 7315726437)) (lf 3490145))) (node (node (node (lf 2617319431) (lf 11677319203) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 963865983540903982) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053954476615417994) (lf 91268860657676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13577312605488242360368) (lf 9002893903664964468772) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 43432789794823) (lf 918828891647868972) (lf 43432789794823) (lf 43432789794823)) (node (lf 93091568025198314593337364) (lf 131955623329876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426780905495) (lf 8781478919489890746382) (lf 65426780905495) (lf 65426780905495)) (node (lf 3187075) (lf 1108004263508508720) (lf 3187075) (lf 3187075))) (node (node (lf 100615985488007) (lf 1080949679992717340) (lf 100615985488007) (lf 100615985488007)) (node (lf 466985) (lf 655387) (lf 466985) (lf 466985)) (node (lf 1843421) (lf 1107967979624464406) (lf 1843421) (lf 1843421)) (lf 3522871)) (node (node (lf 1351717) (lf 918829986595848232) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 81372987424776) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986815079) (lf 118760409858116) (lf 7986815079) (lf 7986815079)) (lf 3342701))) (node (node (node (lf 13356032135) (lf 12885450816) (lf 13356032135) (lf 13356032135)) (node (lf 26941189316623) (lf 7896161325630509187124) (lf 26941189316623) (lf 26941189316623)) (node (lf 52232238784583) (lf 76971183046668) (lf 52232238784583) (lf 52232238784583)) (node (lf 7852679221) (lf 1107976775717486630) (lf 7852679221) (lf 7852679221))) (node (node (lf 79724190736521) (lf 954868683783176256) (lf 79724190736521) (lf 79724190736521)) (node (lf 9002857885867424759972) (lf 85221278842888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 101165002326036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3522827) (lf 101162318168120) (lf 3522827) (lf 3522827))) (node (node (lf 3825377289) (lf 10603528222) (lf 3825377289) (lf 3825377289)) (node (lf 94905178124558540946620442) (lf 972867689868099620) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101321375) (lf 9076870023447705403414) (lf 15101321375) (lf 15101321375)) (lf 3162439)) (node (node (lf 30239724216359) (lf 963875879145439272) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 9127690248) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 884816) (lf 16577781959) (lf 16577781959)) (lf 3539321)))) (node (node (node (node (lf 1335435) (lf 954870333855924252) (lf 1335435) (lf 1335435)) (node (lf 26940786663433) (lf 8855220876281263800364) (lf 26940786663433) (lf 26940786663433)) (node (lf 12027736546106338197510) (lf 8781397851398063046664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016382146554406048989228) (lf 17181818990) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 42334217805837) (lf 15033172035) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622125) (lf 8265060184905422045248) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 90169483231246) (lf 14430150867) (lf 14430150867)) (node (lf 1112522164304265398) (lf 882806686598234160) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5704491029) (lf 86871887822876) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 747682759824424974) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 1044916484390387732) (lf 1007709) (lf 1007709)) (node (lf 3522847) (lf 108858899562566) (lf 3522847) (lf 3522847))) (node (node (lf 10478164980977407000588) (lf 100066161770526) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 101165472514104) (lf 12953559197) (lf 12953559197)) (node (lf 1876163) (lf 127554489745446) (lf 1876163) (lf 1876163)) (lf 3408215))) (node (node (node (lf 10000343173) (lf 116559171977256) (lf 10000343173) (lf 10000343173)) (node (lf 3154485291) (lf 123156845821996) (lf 3154485291) (lf 3154485291)) (node (lf 127557845958852) (lf 8560117987306438590472) (lf 127557845958852) (lf 127557845958852)) (node (lf 1974385) (lf 1044925280483147812) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 1080950781652107294) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 8560036925811680657422) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007723) (lf 108858899480624) (lf 1007723) (lf 1007723))) (node (node (lf 7822230220957683957892) (lf 98966515908636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543159) (lf 10403102742) (lf 4362543159) (lf 4362543159)) (node (lf 1728667) (lf 130851950936086) (lf 1728667) (lf 1728667)) (node (lf 3178801) (lf 134148204101712) (lf 3178801) (lf 3178801))) (node (node (lf 105014031999119) (lf 116558836432926) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 130852286480464) (lf 12953575599) (lf 12953575599)) (node (lf 7315693605) (lf 107764488110136) (lf 7315693605) (lf 7315693605)) (lf 3195235))) (node (node (node (lf 2617434119) (lf 878307492533633076) (lf 2617434119) (lf 2617434119)) (node (lf 59926403915789) (lf 8855401021365870575662) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 108861046964236) (lf 44535388872717) (lf 44535388872717)) (node (lf 17181843694) (lf 8560262117887677497380) (lf 17181843694) (lf 17181843694))) (node (node (lf 87420906365067) (lf 864786795630952494) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702591025331) (lf 85221278965768) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804653084887) (lf 9076689875064563744782) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293443) (lf 140753058463792) (lf 3293443) (lf 3293443))) (node (node (lf 819742003734659206) (lf 116558702215196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416630964) (lf 14496522328) (lf 12416630964) (lf 12416630964)) (node (lf 14832803997) (lf 7969822184643240591382) (lf 14832803997) (lf 14832803997)) (lf 3375425)) (node (node (lf 88255274378863047984037892) (lf 819754091852234792) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304824) (lf 6124994647185017716744) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 135253084520516) (lf 7449927751) (lf 7449927751)) (lf 3309935))) (node (node (node (lf 9731907719) (lf 954875276826345539) (lf 9731907719) (lf 9731907719)) (node (lf 61026049777679) (lf 123157382692916) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028197523471) (lf 9076680866765797359628) (lf 61028197523471) (lf 61028197523471)) (node (lf 16443662549) (lf 8560118003799113007142) (lf 16443662549) (lf 16443662549))) (node (node (lf 9731948684) (lf 954875280852942924) (lf 9731948684) (lf 9731948684)) (node (lf 9002857885867424645268) (lf 698139315498287116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 118757188632596) (lf 5973401685) (lf 5973401685)) (node (lf 3391763) (lf 8560262128882793775160) (lf 3391763) (lf 3391763))) (node (node (lf 1261038683465875464) (lf 8855211861385427648542) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1548443) (lf 1107975678689460260) (lf 1548443) (lf 1548443)) (node (lf 12986944728738600517712) (lf 101166076067876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342663)) (node (node (lf 88859811120682653817520134) (lf 112155421147176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412128261) (lf 6125057697579801018376) (lf 46734412128261) (lf 46734412128261)) (node (lf 1908841) (lf 2097232) (lf 1908841) (lf 1908841)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p28988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6aa84fc5c7213b17ac304509b8a7a14e42765099870e0a4a84bc6090b66093431782988e7f07f415b873f0e5542561be8292a1270c8c0b2509185ce0d8a847c4e5211b0c8c0b1508b85de1304344508985de0d8a16ec2e705ba0e32843c60b0c3d42162d385a9004d420e18a838ca10309d40775069a0d21df2234c46908ce150a273c4e70a8541fe02c906e8f7f1fec3df8596a0fb0744108507b8642084280ac24d07191dbe80a876e8bcb07342f2830703fd41e63358698a0ef07342f381fea0eb17bc7ee507384ee07f2838c27501e941be1f685e3099e1082836cfab0ef141ae177813ca0d31eb439850678a7211aa832c5f11f1218d62d5863489c316ac31e44dd89c213742a150639ffa1f12830c27903f913d61f585c10956101a279c4f30a6e13d282fc66b0b9a16ca82ec4ad080d0cc63d686f2865f0cbc1c08330a0b700f407b86a085ff073417f46fd8fda1bf282cc00f0016057a82bc00b02c10bfe2ed805f03fd0bee17f837b05f541562a990538aea16327d4c0771f51059e0b38cf702f237120b3c17702fa33fa0b1c167002e058a828d05120a636241178dc6a0a708cc11d8d7ea0a32fd45f5823117c9413e0e7804703d541368268cff1b8a05b469c504da09a33dc0ba8ceca09b05ec0b78d30a097042409b50498aa614542c65047803a02ac7b350458aae1b2c2c747378fce1cda821c5d103e5410604680c2a07f18f432e41c786fe0de42bb81c6863b0c7418b838ca07b0f0c194503b8212058281cc5990b3618d23e5c75d0f95077e0e5803304be077a81bc10902791a8604680c68d3b1a742d286a09eeb06547ba8542a06704ac81942138bf2084a2c9c3f30aa6155420b45918b2614bc2c847538fe61d4a81ac3f30b9a105c2af84c3035940ce2af81aca0630c8c27741af832606ba817c5770b1940b604680c49fbf02340764edd9fbe3b72815c1d3048e009a806c059201940a61df83dea04f00642d950258bce107e1f6841e8fd30fb403184208fbb1f743f45023857e0e32810c04d0271407e0e885f50b65407631d86eca037044426e84a4a03317d4034820ea02f01f4391c723202b1fec37747438fda1d0a809c60303fa404631d87c48f231eb43c8473f8ff21cfa807cffd0f1540361f6841f201701f43bbc7770ff21bb2804c017003a03b2803c24505251e5e3f98796a00b37f43528dfaa00717a43044a8786aa0d14543500187660f427ffc7b10b011fc61c983d28dcb1b943f8440587d6101220dc3ed08353ff63fc87769ff73fec7fe8d9f042a36227fec22d044235ea7fdcd7d1b6a086c6ca4ff98396077a7fbc35511913fd61f585b908093fce6fe8df50d5637ca336c66d0a853fc634386c4819b042409c40c9819200340664fe59fca16027f7c55b081611b27f6c18d0772051c0dc4feb831a0eec06c81ba9fd31a0c33f85b29fcf160c7f2c3d51fc71edc3dc8766838b06540e24fe189b61b6e3d0871882831584363413b8276003c0a043e9839e01042e782ed03e10f9e1f4837907cd1b6600486db0db11c163f987049dbb3b4c75386af1db93f7e7ef8ea50d5a3b5a7efc6b70d563ab27eec1d1063e08427edc5bb03bd3f6626085169faf17bc1084fd58b8e18227e9c5f70cd60c8c34f42c7858e0e327e8c2bf06553f3e00e81609f9b04240b24fcb87e6073c02780269f93127c2a14fc7848a09a23ecc7f90fb12cb659685428ee71eb43b94fc58ff61c8a7e1c66b0d3d1ca6085838c8dc71b8c39440978332025a7dec1d1042217bc2fd84448e2b3ef438a46e78dce1c6a7e0c5f904213efe0e882129eab15647aa4fbd8ffe1eba098c1310256009a7ddc24505313ee62ad84c69f6f17dc214c3f508513ed61fa85fb08513e9e0c98fa69f6707442fd82129f630e7c1f24faf8ee21be63f686f89f4b0e841f247d383263e923c2c7ff0f091d3e3f687d28dd31ba43a74fad8aae0e9c3634fab8ff61dba7d4c5fb0421001e00380010b7a187c20287d30fda1dc23cec7ff0f391e1e38687b08dcf1b9c3c347358ffa1cd23d1c7b90f451e8637287a08eab1e8c3dc87549f33064c7cc4fa78ac63e961cf81ae9f471dcc3d687269f4315842394f9f873a3e027abc5631ead3e763a587f30e1d3e662b28f989f371dbc3fd87c69f330eb40d74f978be218ca7cac24505293e4e2cc869a9f233e4435886b31b893e466e386b51c0138466e68e070d6e38427c7c1d91afd3e362d285ab0c653e2e2cc859b0c653e262f8869a8fcb1b9c3f24f87873a0f7a7c2c0bd035d3e0e0e981d507193e06122826e9eff1aa43538dc49efb11542a14f7b87561b227bcc6010cad3d961d88f649eef1d84386c7fd0e193dd608881c48e931ff43a44f7387ee0fe42a14f7185760b5a7b7c4fd093212ca138c1e504e13db615f8f6b848a0e8c1c646eb8dd61e7426d4f69874609ba7b3c1af03560e9409e4f6585760c323dec7210c771fe439546398c5236e2079c6390b4618ea078c0f1002a03ca3b4c6e90ed11cf6374873c8daf1b5c3de85968e731f9c39c4f638212009a7b0c195038d3d7e3af8f5d8ffe1c5238ec7b90e393d6e1cd83de9eb30e8c1354f57832603047aac3a9035d0f66245856b0b0506b60c981ac87af0f641b283d69ea7062c2a5839303413d460c6856d076a06e22c3c45308d516162c385190b093d3e30a838b0a85) (ReplayFast.packedGroup 6 0x17486a8d910bc6107c3bc8fab1b120bfc3528d871b1e10e46c085b91afa417c2bd8517094e1304203803919e13ebe1818d8508f6106406d806903a235fc7d7843d0bde361c107907d0d6a1abc1e18d8f1b22171c3358327212e43a44454faf9afe362435686b31b2242cc6c74e43a01e107a37ec4c3082d13d6308808f811e093a181c3031b050bfe17f8d888607036c0348fb485ff3f4c35590d51b2106ce10e830281bb0f041f240db993e35ec6c282ff036610f421d8d7d1b02361c02e90dd0efe1ccc2f3827704020c0423d877b0dfa037406d80030ef23eac27a8d2b060e429a0d9c2ff1b0a35f46a382211b1103760d980dc810f16f4043803504ba02847d7840485ff35ec17f84351b05342e7c5900285ff0bfc6c384331b050bfe6c284f91fa63f0c21f806b1ff636242ed86ab0d62342c72182ff210e18ec3e290731b0106ce0d987cd0401429e6c890a71b1d430622e8ff4a03343b42494fd39b121adc6bf4fc3885e360a7b3d025201e124272cc4ad0805395e1be81ae9c8f019c81d4315862a0592722c5f3085138e62a984c69a8f016c7b342ff8bb638e47238e4520e617dc7e187c506020bfa6a2d0870ca64382685c5db00b61aac3588d470b72390c30187c70f8a3eac31d9019210e07fc68590c11a89390e32386531c86391c8818e449a8f351c72c8fd31cad441e2aa846aa20b04b40894f91806a3e42881c66b219944062e08406a0d307fc8348420a1ff052c21050fd84ee07f287dc379066543e629c858ea1ef0e7c0d650f587820702879c2371af943c61e281c0a1d343a46c14a578582044a522ca57029e291283cc5eb20f11fb63f68e4f1c52088471b50ef8a721632876c75b0ee143ae2bb81c2a1d3361c2688d2aa1cf115404b4b7596ea150a872c45f080916562028595083d438e7cd9072a1c3404483950dfa0e616e401c87c71f56101a860c3011f9942c62ec841ea10f016c13b85db03f941ce2dc8602a0bf1764329841f2027403c24a4fdba0d241da7c8c45f1fe90bc617884c48fe71fcc8124f858146009a7b3d0dd0bce09dc3f94f659f1a4332708c6d107cd1ffe1e287fd8aee3d823fdc559074a06ba3fcc55903551fce3bf873303f91fb63f68e3f043a38ba3f6c225046e389a3f3c5f5041d1f3618081628f873dcc86047c183263d9a3dcc5db20251ede2ef90b08f5b3e4470847ab8c8a421a3d4c05720e51e9e1f9905e8607018c181479983963f6a0d0c18b034106d60c681b4837706340dd47938ac63e120eec1cb03b9078e0e581e283b7072c0ed41e1839607820d1c18b034506960c581a4833b062c0ce419f8316067a200c3eb0801100e1f5840288130fac204476b866e3d920dec18d037906e60c681b8836f06340db4201839a0802210c3ed084107f60e681fc83f707340fd441d87da1072045c76b01151d5e3b587568e3f1dac38f47138ed61c4a384c76b0e111e3e3dc87b68ebb1ee43cc47078f721c1a370c75d0dc11d163ae87448deb1d7437a46df8f5a1b7a3bec7ad0ef91bee3d686fa8f071f9c3c1474b8fe61d2a36ec7fd0db90dde3fe8376820f1ff408347818ffa1e02306c7ff0c191bde3ff86f68ea31ffc3a8475b8fda1e3a24ec7fb09391b563fc86d48c1b1f3430645978f86165a37fc7c10b2d14b63d5852c8def1e9c29646dd8f5214b224ec79309390dde3ad8376820f1bfc083408b8dee022a004c6dd00111b5636a80088dbf1b7c00446e18dc2002286ec5e700c611ec20f50a183264282857c05d215d41562ac902e8a1f143c82a507780c641da821c1cf2085077e2df81dea0370fe480d502580c640927f5c5731fd53e1e1df8f869eab064c7aa4113832e044a127c1d3049d083e0e8820e841b0744106445787ee115a0d4c193035106ae0c981aa8363064c0d841f3839e07ca0f8c1cf03e107b60e781ec83df073c0f7420b83a2082a20bc3f3082d0b260ea82c8894b0fe425241eb839e07aa0e1c195038507260ca81c8838306540e0432780e60c9a83ac07320e93ece03b8fb2a1b715847bd50d9870e0e0c195506b81be009a139c10920d509b6136837d04e541760358428a03300e482e50138442404a7b6c3c31ed9084603481d1203217d4143828d042142461ee9090a1af0b2c09e50d580d241ea399c75d0e65434e08480cd004e02dc2b190d188aa11c2108c211219f0c4c1c644e18be213847c450cd8be21a62809c1cd04f2192480950cba022180a864c01d01dd3f06041800d01dd0c9e0e883271f81431e831860286430c841b050478ac6411a83dc1d120f543163d887958ffa1e5282ec3eb0b724172861cf77079d42e61f690b8a18319b42a18111094942fe03b8fb4880f0fac20341ff839a07fa85ec3230d39084e03981d1064e084a7d4c1d11f5142ee27c85ff088d42e62688420a0c307348304fa9863e3ea285bc0910a8542d603884288e5716e42ea86490c050bfe3fc872b05fd41ee2fc907aa16719ac2fc86988de71eb4379807c8f971bd43e5860289d31f2c37a44e789d2139a25cc4b90a8542c623f860b0c8a18b23e8c7fb0fa11f6e3f687daa10f09742de8463210d1cfe0e6873e8eb31ffc3ac8376a0e7073410f9072a15f177c23f841e86070c0c83b50ad83a23ea27ebc1d11fad42ae2e390a98cb6400a853c5eb1f85429620f90a381b61bf43bd50a18abe)) (q (ReplayFast.packedGroup 6 0x2e24424522583de073c2cf8026a43b0ed41e94849832e0664424884b004d2e265c4846108ba2c325c4cb0f08c62e9a5b6c37f071609bc90e819703320fcc7e58027107a2e2421d8ae996da08541158ae896db2db410f8ae697132e24116822116d92e265bc82151711488e1bf838b04de48740cb8199162a2e2c9118027039e2dec12c82151079488e1bf838b04de48745c58b15033206541f983f517562ecc01a85e700c648945bd82590b8a08547fc92230e4148962cf81eea44718ec87e907183fa41c4595521d8a82065c29a819903a2009c1f9859f08e6487458a922303de2dea911c3f317560964425921f88be2ef290ec5350a820fcc239921d0a6a15041f9847304b6212c90f8b0d08ba2c3a90fc3f3243d488602c9162a43b167c1f9921d04ba212c90fc46308c22e9a90ec1ef16091ee603187b8a1bf096c5824b198332065c7e58b0d0082012c5708aff21be12bc58c85cf02ee485c585521b829206da7f8c55d074e3fc290cc5fb00ee454a90bc2ed03d9485604f81a2a427121c2a4809f03461e0c90352118ea61d8a907c54b231948367cc804523cd47de0a98159004d3fa62b0849f0a22102c8fb84c50b0e3fa214dc2f30535482e1258298a4130fcc1fb846aa40f15248e452058d021a142d946758d1a19d435c5203878a15e40ad81c4a40315a455851ff8b4a166434451fd878a055c0e051fb8f0e16028fcc7150b0947de3028423087d47d629e853909e147ce0dd91f18e2a16028f7c56d135547b61d686c4a39f15948e751e78aca479a14dc5cf03e50a5e14d8383052d19661558658a1b3436414a51eb8b9607ca8f4c0b71f31479e1d681aca3cb02dc0d551d78aae475a8f1c5f9041947862518112a3bf19ec39e51dd87421b1a8edc06f0415476630086bca387470c35e473d872a07641a682d885070a0c39e8484a3af1b3c363425384a60b4a38ec71d05051cee1b383088e3b1c7439d51d58a8e141c2be4fa783da173c3644747816e3e9a295c2d70e8e1d343ac875d0a5612ca8e9c5070965474611f82a104c5473e1d686c6a39b0dbc16b51cb822a12c28e4c44d08c9471e24c84fd09b547162ba858ea3871ba43fb503d840640f232cc6010cb146961d591a4a38315542c651bf8162029401351bd857e0be28ddc0b9233146e629c8470a36f1a443b551b58a7a11c28d9c0b9020546c630086baa35f1d4c38c51a58aae46928d6c5f5041946ae2ac81aca3430ea48d051a98942044a3cdc2191ce11c4e389879aa34f1da43fb51a58d961b1a8d1c6cb0b2146862ac9172a33f0e748c2519d816a3e628cdc44d090946668778470a32f01bc0135195817209ba8c9c6e7090946461d09184a2f70f1c8bd518f8a0216128c6c11d0341462e17e9189870e09aa8c3c133035946161df83e4a3070efc14c51818ab243da8bfc14b061945f629b84c4834b049c0d2517b81ce1ff28bcc5ef04191cf639e87888f071e0c3885177869e2a028bac4570a8545ce05a81aea2e31c343814f5b877a0d647ad516f809607aa6a5c1430d160cb25f0c559035d2f7e6a58be100c601845ef4be19a96305402f8be09a97015402b80591a9545b62e29126a2d7172c8b4c04103dd42ce084804521653d8e0368f62a2cf179c0fe5165a01610828b1d017224d45860f980c102753f4e0378fd2a2bf15e40e2515d86760c328adc0470205440625791009f5f01bc7d75159873e0f7a31ac5a50c691bce3798730a26f012c89b50738b8a41ca8abc5791ec145562e59002859319bc16451538ba2013c8845151841e3db483e4fdd80e63f728a7c04b0b9e0bcc0f8514d8b76449a8a5c5d1009e105a8a4c7430565451e2ec802f0b761f2a8a2c24f0719450e2d5859b0d1145062dd85d50c92445c893513f805644f6029807ca27700ac2ea86470f971f2c03e50c78baa191c23c90c6a27317142028ff908b2094435050618bc2418289bc5cb226b0bac0f851338b8a1012872c5c521c944c62298614a25f0afc196501d80fa40740fe512d86360d82895c5fb041d099e1728266a253194c30150c7a18e107a7cdc4051f36180a835c06501ee02348355127806609647fc42cf80720b3c0f0452d8f2e14b2892c5cf03e1448e15f83c3065944862cc81eea23f0e8c7c0511d817211ba88dc04100d2442a88cc5cb03dd445e7e287c70c05417e23d905ea22b14dc2c651118076171488882cf0dc71dd437181e0a2273ea483a843ea22312b4203510d845a4432133c26703d5443e020826ca21b17147fc8fa3080d442e2f785cb221341f410781f11eda07ba874c5d103e1438e1c1826ea1c317440f750dd80ce020a86bc04103d542e67e281e0a167130409e50a7874a158c0d65091807616ec30187c71f563f142028ff908b2094482d50738076101c0f084a721ad35162ed8d4488eb176c11381fc88df11bc29984749cb300e472c506b8bce018c31d908103f93f4e14785f51f7d3f0e084906b20753ebe14787e68977438c7c844b9897612e264fc0612171036e06d8c9e9b1f0ef41f04d8d806a117c24945958b021b743d8449389261e343c58fab1ffa16523dbc2bf05e90c0e2fc820e85ff09342d940db81b601a46c2830308f601747d790d5169636442f1841f0ef61f6c17f843d0bde41d46c3820f1a5609d40b78d9319e242441088d7d1b1a1edc6c542ff88f6) (ReplayFast.packedGroup 6 0x41fc344866b1795001e03e817900b22f042158bb2800b21241bf838b04de150429a8005013a0974003804308e602045c488d6800f2124002837f071609bc04e825d06fe0e2c13785410a6a11c45798461000d027601485410a6a2b840218041007e11cc5868b6d160a02745898b89087a2bfc58685350a7e2c4426384ad1455027611687990e4e1dcc8608b0e800b2c0c002825d00f221241bf838b04de150429a8471056211845c48bbb009e193c11c8d850396453439087250e860acc13a8b0901fa2c9c029809c8563150429a847104ba01e41bf838b04de001a050c0570bb64072003c10311ad00164248029000e16fc11592210052001204ec0290326235c454880308c22e2404e804d0daa045c59b4005845616fc89387250df209748b18005014211845c4842d1761077e20281898ede01f2003c18904ba01e4003837f071609bc0ef8ae91702196c4e986511b09077e12e800710920dfc1c5826f0a82065c29a853f03323f2c02585cb08e6077c158921709960ad410f8b8716662e3423184af14550ad65c489d0856309745c28b99043e48aa0efc25d046a0ac20c4c25d000e21241bf838b04de15040cb85350332062411a81df1f96172c23982b193a242a42318bae83bf17a41078275046a0cd412e837f07122c745c086f121561d0c17b82b1069627320c4c0070bd20974424801100260dfc1c5826f070a3ebc10781df0b9606242d5909683bf3ebc03c837f071609bc2a0853508e203f46c2846111ad06267d78013032e06647e585cb203e02245918b99010f118c0434089871214fc83d82b4800f2124008801306fe0e2c13785410a760e1429a83890a7e3d3c30f8295000e02241158239046a10640c48b7d178a077c5d04419871214fc5828b131616077e2e585ef20f610620c4c5350a82212429d853f1e9e0e2c1c2861f052a001c044822b047208d40c4847300520044009837f04de077c5b08b890a7614fc9128b99174a3ea483d8fb5086213c20efc1df244e2ea20efc5df07da097430585ef03be2dc45cc85cb0b7a1eac23185b30f9e211c33286d683bf17bc1c4853f20ea41ec0ef85cb083316cc15ad2170ce1077e29d84190a7e13dc5b98b4316fe118c26b8a2c8313013c3974089800e0e2c1c2861f052a14ec29f884906fe09bc5b281df15c2097404483fb15ce08b41148af515da41d483d8ae315f610b421b8af109de2bcc26b8479146502260ef8ae104ba2b7c1bf838b04de21241c2861f05322d9432280290a8206240c98535032a11cc57785bd0f56118c3ea87d7125e25ec37d87730e8a10242a780cf04ea028415a8a2901120ed41c9857303761c5c38686dd095206820efc849010206640ca838b070a187c0768298800f0e2c30f827510920dfc137800700521d3c32281df15c2010c0208b0d16da2c142de82b31ff21d067e2874083bf191412e82b30e821f447e287ab03be2b9e57c804f00862b9a57ccaef00822dca3a7c5410a6a2c5c57c825d008648b2003c38b070a187c14a8275109200a40038b6d0e9e16fc7fc87250e860acc3228651177d001e1c583850c3e0a54424837f04de15040cb853503323f2c239800696031df43ef4007809606640cb8fcb04ea00a40038b01160d2c6e18f9058960319140cc81971f9601f437786f11f561d0c5804b07962e2eb412e922a96030acc12e8b0d0b7a2e24202400780aa01640cc81971f960654583800702c2057c580831f166a05dc5cd4b0180aa001c7d48b1b09c605dc0be8b38800f19143058b01000e2d1258dc6450c162c2c5cc800784ba118c0034b0780aa016459e8bb5169205dc7d48ba08e9f2db45828b7d0c8a0acc3a087d10f562dcc397c04d1662065c0ca817702d62dc45a1831f02bd187e397861f0e9e2c1c1bf838b04de2d945b68b1a96eb15b48f94b1d8052150429d85350a7e01f402c817d16ea10c45bb4b1b833206544e5827b01ea2c72583cae715d208e410785ef16f11d3e30f872f0e9e2ba4115822d041e17bc57a474f8e9e1cbc5b28b6d0c8a077c3928743246206640ca80f516351d3e30f872f16ca2db45828ae104560dfc1c5826f033206545ca89ca8c3f21243978b6516da1d3c582861f045a08545898b19160d187e2df80430c8a182c014861f1ff11d3e29a85411092010c239837f071609bc3978b650c8a182c5b69229245e16fc0ef861f8e4a1d3c5c4861ea46309ec159522f808648ac5b95229808648bc9148b72a45f010c1168215145e118c5d48b19170d48b62398bad2457118c4e8513b88c61012397c72f16c92c662f7820e8e5f14d42a08199032e3f2c239884900820dfc1c5826f0c16191489d8ae10e5e2c1c10785d30bde2c4c11c8b188e5f087c397513b84ba44ec914c463145d44ee12e8aef24522e1c10785fb0bde2e945d480590b6e08e489d8ba6a45309e410f89caa44f118c912c5bd21bf1eac3ea8afd8ee61012397c199032a09e42f0805703fa1cbc3ed862d01ea2bf423e8b0e972b09ec07a8afc96db2db486f8b1496db096412e8b7a961306640ca80f490930dfc1c5826f0a8214d45b68b95161248942388b6f04be21242308b90a44b0dfc1c5826f032e06649125223842a36125b6d22306fe0e2c137819703322db412d825d244a2c1280ec199032a03d413a901c96db488c1bf838b04de150429a8b6d08e6))) (q (q (ReplayFast.packedGroup 6 0x3c0b250a9840a0a52852c0690605425e14c82930bea421e034907ca10b0f1c7b5507f817609a283dc147061941ce0a181c4970b157c5c250718016082a7d9d1e31f66082c03984f2a0bb0ec419e83d2a08f09141d386c905da09aa821c6d31b791a8e2f886a285030da414047d98c0236d2315c7d90c55409e0ea8bc4a03f14bc8dc501d84920e325e0c0c117812f3e0cb82c11ed51cde0758bce8e231cdc388501780e6083a805c129025e009a7f0c353067e27b25c6c55b17193f2e7af83d49f6b0ed41aa86f915dd3e96205846e9e9f3d7c0dd4cbfa3ee0712657c14b0301326e1c3837d07160bfa5eac38706fa0bda5e7c0e9004d2a5e0e28f7502c9266e54b814913352f2e16186709793374470a86ad1c492f1e0c087070ecd2f16160802697870e8c7b58f83058616ca38ecfeb07761c7257fc06915fd2f062b181b0977f04a40134bbd852a2ebc14c4bbb88a611541274bb59bea361410d8d9a975b06b45d681ae85ff3e0c17f838c97670ed41d8899a9763011c88c4a478766291a5d7c06f20f92eb602280c6975706bc0d680450d412ea67bb83d6948f0ec45234ba585860e325d0ccaf196e1aac6564b9f8b3a166434f4b8987462e225cec1e704d92e6e37c8fec9733020c2214b95803a05925c9c44920ba10fa5c7c06904152e36205846a971707941364b8984d62e1e16d838c970b04cc0d84b8385d609b2581c55f16052e06124913096ff0ed40dd4b7d875203041374b7b8ed20f525bcc3c507191856124861496ef0d541e94b1f874a2c7a5b9c53d08d52dc61228f5896df0d441eb4b6d874a06b25a4c3a303ce2d1e122826a8c5f18bc31885b2968b01148b04b438732484a59ec54723a52cee2ab91ba967300ec8864b358bb244a2599c00d208d2cc602c841e965b121c9034b2b8ae2486a35fc397231918361169140856308cc15840338066439218ac10f0629127602d90fc83231afc306418f87e21272083c18f020d022e0c8808a96530e645854b27807644ca592c06322cd2c8e01c910096430ea48b94b1f8abe461a58ec5cb03e1099e0238266963708848434b1787821ff2316c47f0c8a177c13d860b0c591e4e0c9879285930b8c16446fd8b9a1bf23b2c3f50ec92c5602790e096270e848eb4b118aca47b2587c04f20852c362a4848d0b052c2e2a89214961315448619214960f15441e98f7724292c162a583970a1a16043c3920e960706b40d7808d02612bfe032829695fb051c7a84afb8ad2152c2c04af98916463a57bc35507ad2bc67f081b895df15c40a481b895d31b347d24ae78aee1b442c74ae3852a0a64046919695c30e8c8c482f695bf133c64d43118ac606ba187c31106de0c3a164c10b059111d602b8474948b3eac7e290728dfb013437e4a33807617142034a2d80ce3f32515ca2b145a08e41138cbc945b332c10f8cbe94572f3c5e8822117a9236e0cb819911b528a67d58ff483fb432c0fe49d380da03d24e8c4cf1409273602484488f9f01943e740078b8a001a168c5c500760b423f9c0630fe5001e01d800685a3440416886e2930f006c813497b80f2040a1e6c47907991fce2f387f2859f171416748ab824a047c45548db839e011c01348a988f64032424c6ef00f9211e09281e088ef11dc11d8239171d11de23b8b9290072ba45c18b6f04322baa3ebc04501f51f3e07b80048f5709fc23f8a45130d19963328b208f532c6c86e479987160dfc0c98199018a0324023826a8ecb065c0cc81d100ee009a3a7c5c50076405c7fc47458a82064c29a81990192030c024846a8e87086403e472f801603d2392d0ed08091bee03780f48df33d7c1e946d58daa11f423d8bb48de301dc89546d78e6e1d9236ac5410a7614d429f8b27165a11e459246659652088458f461f88be00d412c85c5000f001c7fc41cb839616ec88b44f1a2921c9225dc21f0bce4032254c21f00ae1bcc8304477846a2e7220cc5ef0c11104e209841911aa0a8447c4419853e0a9c46d4413919e239415688de879b177c806429b80960a6a15bc059201641fa15ac05922c90ac602c914683b7017485241cb845a4532050c4f9089102760cb8199210902262f68440800b00145a6400795fa1c9a002c84906fe0e2c13785410a6a001458a800708e62eac0448af700822db40408bbd08be235a044c00506fe0e2c1378849000e2eac29a854108e62c540148011002602745bd804b01122f0c11c81cb0142076c5e340a196120a3c0508b8a83b719242ea84bb1779072e002837f071609bc42480071756004c0088029162a14d42a08473013a2dec0258089178608e4595913f0dde3eac7c88bbc81132eac04e8b7b0396172c2a0838b070a087c11a8b8b173e17bc10780890b6618547d7909683972eac04e8b7b0b962cec03c81cb0dde1bb43788fab0c761d0c3ad91011792076c1588bb3056a2e2c2f7820f242e09d45cf84410326065427c86090c7e2ef415b8d8d08be11ec24b8477079a24944b7854b23e50ad60cc81950bce1ea483842b188622cec5d58bc1243e39620edc05900ae01545d98b8b168e17b47ee8177173d072e0bc807d178201642188bb2813b08ac8b687270ee643945de4007962a013c5b6804315ee013c5bd822b009a2cec01484130822001c37786ed1f8a3ff47fc81db229a170c1658bc3179210b421b8bb31782) (ReplayFast.packedGroup 6 0x357c78083071cf91d763ae8766a5af152c2a3892885c30e8c17048818a92151c44052d5874e481436452d387060712616ce3d1cde08646165147a28e4b4c110823718254b4e8a38c1b043a30fa60cc56108d5301e9698c19042a301a969c22b043e38b2968c56308d54b260c985650a8547c693780caa31702cc0135105858244128a4c16302253d3e2b691f1036d39c63868b289c9f0e8c8c549979c0217646f2496b932e0d4c19f896a982315b48f881b897ff0ed47a74b8785ca2e1a112cc11044a393c10d823317fd0896608823b044a2ffa727cc03044e38a2608cc111c9e085c1178bfe9c9f39fc10c8c3e9823393c717822318112f165e28e671ce208ec6084bc5978a30bc1128c24978b089c1118ea691af01b4037914891ab238414f88d6919f233c46a49cf9f062f141c6427b84f609dc6d148d591be235496489ce862302dc18848b7916a0a7c45b52cf8ada0ed438ac5830e2a06ea966c6f90375265e4b68343132d149e3af85250a4e1d62964c29d119147ce2b683b523e5231e1a8833d118d233e96488cf05522312965c50d0d752e5600a8b94a5930a7c15188c291ab0a7446a52c78abe2c82962c017001604fa13ec3bb031a09f20dec571029e06f27bbcb291eee0f52961c5af0b3e1a22960c3b5138d1c4604f861b0e214afe58a904f08dd49e633d9278861314140a4922d15dd09f67ae87510eb206d413e8308a57b413c8b781a898a30e34189829293832cac282814918a1266e4e0899a8ea70ee43a942cf9f460b3a91bc55f035d314e036816094db0d3c1aa8a6c979b2f34642817918a503b6032923701d948ee006923aa577003400580eca57349dc87e52b78082020a53cc11f14f146be1dc91ae834b0e5c2a781a4a56b062c0c6891a997f15e465f4bc187522f02959c21b1899256e08e895aa56302647cc52af83b235f2956cc5b209e35fa955c38f05ad41ee0928f6e8ea71c643a9907aa5530ee454d52a7847e0e541bb507b85760ce483d52a580f2061239ac00d003a04f2166d1e7241a04f206ec3ad01b9098639a8377059a0982908c3ab02810c2e15d83b12502484418552a387560e32950c1f104d949e61cb9279250532be2828caea4f70e5c08e927b0d7d4a7e1d5927521b5499693a86c292932524932811d1a6233dc82c904aa53b0454169529b803a03124adc12512b54a661a4918d0d7d49e60939278a52f04ec08f8cf6a52b00f4062529387824a461ce83e48cf30ec454d4677829206022cbc6770cf2165a947c67b05ad2c2e314848482b70f140ad4711a3a21c44585528d87822ba2915d22b0e1d1d361a583d28e0f1c1c3a6528b84060a4a944c2c507194a1e0238b1ca50b01040f84baf8bde2eba941c3970a9e049c0d0528187620f4a93fc70d034149f602790e8a4f71c3c3a582d2a35f053c2b8830d235e06e293ccf9d05ad49de0078017010549d6137826b24e7011c89252718a7211b2937c047008a0bd2936c3a723720f8a935c4dd1b6549a654d92678d222b62932c9a7028e2a1292cc3bf15d1438692c90e1018d498e0388065088549860058138a4bf0e9c364525d85f2012c17b525b85320a540378fdea4b3005400580c6a4af0e9c343855d0d9111ce239853d0995495691a8083008611ba929d22900820bd2928c5a50c11493e1cd9028a49b108c22342fb8b96171c17d524b962a11ba4e0c14b028e270234fc5ab0b461a7a924c511093e3ee62058fb8a48f074c0e8829498e73aa471b825f18e548a617a922903dd131624f85110ab6102c262415782ae05440135245a482490e0398292a4830a64149923f8bea41f27e4c55b1f9148f65fa8be704362f9291dc00b01dd48e654d8a1903ee298a91bc00d010546e68dc8b10a46b44ac01e8015018545fe348917ea467127c918c511099148be251854287ab0e441ea522d8e3248ae3828180977f2c7c1d281930ac61e4c5998bbf16d9041e15e8106a4530bd42e782f8a44f01d40b24b79857e2de238ec23f0e3948963829221830204548f34af58ae213fc57a521f97760e3290dc5610d91098e3888262a42f019404152158af20722903c54f240d484e22e8b26a40f047c28584b6a3db0f047b0415b8af2056c0e451e3876e2a6a38ec6290e39475e348849909fa053c26d51d3846239c25e8cbd1198608bc65d4bff98262ffc1188c1aa377142c0c351b985de479a8c6cf7707a52bc62b88af0a2e31b4c3634e3fa2e2061a713c54f231930062b291e705de1b223cdcc011c7e1e6c6174c019802089c1198e269fc3181432e49f99fc227e28cbc54f0726463608f81a0a3130194034829285c30e1c170826aa30f0d544fcc35713f12e261d18b8904d614d417686c8a2e730dc73c82191c913006600821b182145b608f8f6ea0ff0e8c0f2907ea2cf169c2d6863293db0d144f651638026009409c516187820f8a8a6c0150415445e2f591170d35451e11a8239043e39fa628d1470e312bd624c8af095db31441168c0e95d73f745d781c088ef11dc57a8aeb046e2bb28a4c2bf0651451e3828184a28307140368f60a27f0e8c09780bb035144ce041912b007e06a213fcd95194609fc6dc512b807a020a894d129045e088c6bd512997ce085c5f251278e263dba88bc59d0c1144363148acca2031d443854fc180ca3f0287ec06702c943963ca8702a1c3)) (q (ReplayFast.packedGroup 6 0x121c4184879a2ce4f9444386cd10f1221e8b39209110e4f9432d88970a920fd41f9843f09f24f8c2c287b10e1a204442282a30552217442992a101324f82950c59f0026447c95053e3a4123b5e9f18886912f15241fa83f707e60fe4422843f088613e403c835107ae1d8c3b387050f1e061c76b85810a22159c44b92c9023e20a29f2d209110e37fc9f1c48711254f8605a92e710514f7e2b588929b1f0e6c6c753dd9c9239841108e34a7234e44907533f8a124cfa003c25b000d4f6e2dc803b045a3e6a9ecc22d1b094e4e0739392a7af117c22e8c6490df20c48f9886ea7ab2d8c9ea8b4c9733169c2cf83f50036004c1f98b98a7ab193c5b052f79baa4bdc6fb489b90da1a4444d4b998c122e62388c3990e21349e08f8d269687186c5a153d39bc637cc2688d36a7a3152c74d53cfa60e3d7c90e480d8292350a404c80d0916202240fc54b0a8e207a71fce27023e38fa9e6c7811659222e0a4888a9fb3479c7ec8e0aa39b0e3c092867b239a0f4a9e5c3b527933f8c1e94e719ce21ec29e3c4870b054f162b5856d10653b9e092934c9d3715fc3c3920e9ccb399477382151d354f0e08e818090e321c443753c18d9a2ba41f383bd23720d7a9dfc54f277b19ec7b746c387561b0a9ddc3ab0d8d48262b09208a5074a0c38984b2a58f009400983a9258d4ee61fb83f30ac602dc23652c7816a4b1c09e81a8a39312248e453b78aba477636691dca76b1b347f853b38ac602dc0d853b1a34e1af26c7c3591b1d4e9e1cd93a6a3cb158c8f253af874e0be28d7c2bb06761a448d753ad87ee0fcc05c8fa0a757064c2b28f72a7533c4c2318c88a74f0afc1ac82f8a74b0afc1ac83bd06514e8e59493918f0e16129a2d391104544a68949344a67f047c99f4871890e21c29c0d1a327014e762ab83f707f24e729d0c57509d94e760ca939ca2af4dd469c4e95845a085474a4d539aa63aea75fc57509dd38ee1e0915698eb3afc71d825f18e94e7e1c18268a00f0efc80353578b7e4d5a9cec5770a854e6e23f888ea7334314258539785e609b29cac609087d4e4e1e38f60a723122c40e538989be4e229c7c4f90b014e365ac93871bfd4e2e3148f79854a3de29c4c5a70b5e1a629c3c58b0b123dca9c2c70f0f2e12c29c1c39b07c93b5e76b8580a7030fcc1fa843f26ff169c2cf8608a6fb11846ed4ed78ad615a444548838a1a1602257c4af10fa123444744af890e122c4414409895e10224e6c03d1399354e76b84d71aa50b3e01c85c504520b3c20450cf8632433a4f2c125023a24a2490c9e5023e248287fd0ff03fd4dee2dd86029f7b3ef41e18b18a6f30e7c8c25377873e2c0a89dc5bd22754dd69ba8d3509a637ba9bac4d1099e35029b9cdf30d5637f29b8c5530b1922361d083de846321546da82311b55215611682291b8d20d6446883501b221529b7c5bb045a2cd29b6c03b080d4cde2ab93368ecb013c3b29218a6d702e407f53698442286a274c2270bb6194c274536788ba2b0a9b2c0f722554d8e02e847b216144ee01a913a8a5b12642968f6ea26b012c89a5349806243023e8c7d10c391dde3bb841c89d3180c2749348a6c31cc41989348a6bf00ac03e4305860a21b29aec5990d314d6e2f8863c8fe709e43f9535988ba16f43928496a66f0e8499b535784b63fe202dc05b044209dc0fe5355873e06a29a9c45d0b7a107c000840483fb176c0fe4d7ba47a08cc1138d7a8faf00fc3eb5351823e48ac713471d81b21c729a7c577078207129a6c1471fda0ce4916527385da49ca3eac0b708dd1dce3b987d4a697085c73c534780564d1a3a1c02f0e854d2602b9347843e01f23f4c5e70fd1437e231803521bd2c068578b010c594d166bf8d9704322faa0f1c03b03c548de1cf9236a68708d41178e408ee71dcc2045261802e49829a0c0b904d94cfe0cf87870afd4cf62868584997f0f0465f533b99e233fc67a8d01045610f45eb5339828e0ee460853378d9e1b1299ac3a10d9e0f92999c7e50f694cc615683d0a65f0f4c7f18584a65b152c459414187421b340a047f58f461fd2995c6830d911d361c7874ca32703648c953298ad214042c05327872e0682992c06f1631475e2b891d6a0bf017482f4d4584423512599c193166506f61dc81bca2c30e7c8b053238b8e1062907c397241d4c861c5837f04dd4c7e0178d84a27300ec89c4ae3a48e2b8a7e1c06d1f852c261cc8b08a623104488280269d1b0e4c9884c2d845a08547464c07980e30b298ecfed13e14c6698c80caa6370ecc1d88a48a633007409c53178732068a98ac56d12ed4c4e00a800b01954c468c681a2a61f30ac10c8e6ca61b15b42b489c4a617173420b53098ada2302983c3b515dd4c16039903a8fe30ed43f85303802a002c0615301864e13b297fc23304323a3297ec39903410bde1c0837905ed4bee2c28fe307ad4be600e800f018d4bde2318c60a5eb043409c52f3842a08ac60b52e5839e4b92978c5650d914bbe8a58442a5db0e1c15f8bbca5d7003c160812d24512e161d28b84a20b128488252e997d236d41138d9496f306545bc4b0787322c1a8a3d00b03592f168a38bc4a5cf0e4c0d152e583a609aa47fc5490a8e23fa971c5ef0cb94b8612d8259190d4b7e2e385cb05ed235646a88f2a5bb015c13c821f0bc21cfa96dc3a718014b667af83d49cfb) (ReplayFast.packedGroup 6 0xfde4f2892087eb0fd4506850314150fd628484ff1425076e00988db0009000e0ed800320190fce007905687c70f8c1f98c8508ba31f21f9c46108c63c2a1f1cf2f1916117c78a4389a5d20e245fa821f1b3d0e2611c822117cd0d1e1a3837d85520f5a182c4d71bc905a61c9905c804b37e43dc8de28027004c40840218722487200dc5792725004e010801300364e0421e83050d961982010c01300364e0421e830507ea00849c693870f9e2d945b086d50c8e223a010c01b2702144c9ce83e2803705a425786d300262284904801b087a212a00dc01b060a0fd41f9850d1c0a375c6f28e0308f2117443e401b860a0fd41f98df91bc637546d88df70b7a437c63080f7160232aa009c02502d20e24450837d0b4e0fd400d801307ee16bc1f983f900421a642cf869b240612ec904844109f2144426f81030202220496480cf01ea032c4378f6d16c62d4422e8b58804b0df41c480250b3e12ec45083f500360fcc010920908824f7c27c810124ae033c28b88812406160407a87af22463d740a181b71075167e0b4830507ea0fcc6df8dc117d637446e5803100b21b4c31f8dc308f2372422e8492897705a41aa834f10bd009601285a7003612ea012c38911420df41fa80250036004c1fb83f90b3e057c0b2857909da14449648139103e482408181010132039c40c882397e220766e1817719f920660b4830507ea21c498d83551d1a37046e584791039167e1c4837d0b3e2fc469b864182e2370a2cfc3f307ea110427c88a102d20fe4080889b019e482428884f7110221c42bc91f310610e261be85a7004a006c00985af27021454289939d02c21a642cf8589270e4eac1c48385027219022cfc5a70b5e4e042898699004a006c9ce81610a2a0df4010859f059a040407a9123113612ee83e830507ea37bc70e8dfd08f212ea2cfc5570b1e14ec2d385af2702144c34c802500364e740b083f507e6110c28a80130272206436292c30b3e226c19782bf22160bd240cc5a70b5e1a641bd83790c830cb444d859f97f6373c0bb8d0686fb05a41fa83f306c60d841be8441095e040c08086cb0036004c0109209074e495c60085170196480c07a824507862e22257cdff0c82224a1f1c025003605846ff8d430c82222c419437d8b4e167c1fa83f30c12110a13dc0cf04f505a61f18811073a05a405a90e3104505a6414837d107612bc40c816911420df49e285830f621c343d78f5d1fda483c4368f5b10cd206640883e302d222842a2854b0a922c849d6881890470f8c40880b522b24b1c5c19354900b135c6d744af902220141f1816911424eb4257437d900a229440885a70b3e18241be884510ba18041528db48d4b0ef4352480986b23f4213fc50d272109ee13d827e900b0c14366865e8fdb1c343d8933c8f570e6471346a586b244ba306c60d1c82394411a8c0a8c1b1834620822b1d5118369a182291861085e3f68217045208b410a8e7e842f225c10b91d289770fd41f98bfb1bde36ec6ef8da7006212ea1f1c3e310a50df61e083050b4e039c14c90f5052e0df43d543e387c60fcc237860d07c60fdc1f9801300424b44061460d813218341f1816911420fd41f98747100a208c447854b0ad64c5c38687b110121a949c784408d4b03dc352480982d22284286857e900b05041f147b988fe32aa352c30510f238da320c30507ea37c423c8e1e8c1b0f8c31f81691142183432093b91011190630683e30c82026431f85a70b3e0fd41f9939509f205a4450863f268a152c1cc81a30e1a1ec49ef85808c1b18fc5cc83e30c821164182859f07ea004c1f98dd51bc637e43068b2700761db43ba8ffd0dea42bc65580f717e236c402c82ab00f919061f9846e87c7167c0098e9d07c618360f78d8487c73a741f18f2b1d3a1834320885304b63b1a320c60d100a3a7418286411d96096c327884c8c8318341fa83f31e56110c4028e9d0c82213412f825b18ee3ae482d939b199118361f98e9d1e1a17147958f37060a3cf41fa8f1f16c6110c21f86a51e7e1b047b9860d1dee1ab49c48e188c1b1b04795859f1d3a3cdc1828f3d07420fcc1fa843f002616bc010908b035a3b24065860d190d1a9635986a51dee386486a8ec90f723a3a7a6c25f04b23b221f1c01307e600848e78f4101964ea41f18c889e574dfc402ce9d02d2228400980212782032c402884b22c6004c01080cb0a1a0c141f98f0b1e5e3b147988ed71909201636693c100263a742cf81ef1b0a004c01080cb19123b4412c88049daf16f486f4e9d82d23b5c450484b860a19723d5cfdd07bd0f8e12f884a82d31b3c2ab858f0aea0f8c44d8025273a006c0b485a70b5e1a648c887aa87c74e0499b83a1077a0f8c1ac8515258538de18283f51bc632a423e8dea90f311ec23c8cb28f57006c2d38fbf004203d418283f51e9a3cac6bc8ceb0f563a7231ecd8525e64c3a2d6c3c503890c1643c88a11c6e15649c091670b5a169c2cf8025003616bc9ce93ab075a1b2c2ba81ad0d8a18f40b086992116130496191230b4e006c83e85a70b5e1a646e88e25060a36a260dc22b042a08b460d5163887a040a71bc87911424e049c68879114238dc9c0851522c6459c43c863f07e63784684803926b2386a71bc87911421b2c8b34e299c5238dc10f8c02912f399c10d8ea6910f039c0ad48319066)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c7d48073041641f46f782750ba617d4001847f1c39457690c8dee8d6f1adc7045147a6c637f289cc1791a0d44c689884371c1144c6683843b02f22fea848c7211b751d0e3598e208e431d0c5fd87211bde42442178ddea12337f48988cb70e862fec3908def042a10d430f8e1318d2176c3299090a2631d0c5fd87211bde37f46a284351c2541ae22e8e188e4f1c9c198913c8e431d0c3908bfa8e8700bc10a87430dde3f149ab8e189a8f13a46fe47219bfa179c10a8d47196e1c8470985bb166a072c3e2906b18d11c8610a8d47196e451c634803d20d603dc390876d227244c28a3c2150c3e44c621d8dde8397194c0e547d18d66373a315c45d0c16191c2ea85b908f218ac9a987d10ef118ae23c860b0c561db235bc6b71b9d077e21b843d1bbe2fec22e85bd006201640ef5125875a4bc2490c1c3038214bc490512385da4492885c00f00160592874c31f0626044a0e5c22d039543860cb88332641437e4f3892d1432285c86ed20f0f0e321a869c3c3048a0a4c10183ab215e20cc0cb9288a15f0eac7c0501387263f927a6c34b20012df67a68b7ca01b122c99e4f4d8a8e152c806892923d2232a63bcf4d18ed40361e5900d20261a1c1fc83630a1a479c2608dc486170e3c18546d5871e1b5234dc54f0d35049e09393bea10b065484244098072102238ec2a10e39422e02b93469f0700fc86e48db9f06236a404c3bd1011416e2b0932a83c717140f1485f8706217a628c5cb250909861ca8260952f450454b433787863142185c3370615415e5ca90e091030e94440502b87024bb2813c34522fd32be1a28caea02740341d6921aa01b152c496500b877a2ba24f7c64913dd2df62a48a0096f7453c1364369848a2df2141c3b30a32147424282830f120da45bd5001a79216025cccb990f5d3f0e1d591949ee70ef47b1c35f07cd213e800884e9d3337e46ee845d1c2d2d7613d8b5c9d1b17144f24e518aa23a32650c1d11ca2328473c821b1dbd328610a822d1d310046805801098ab0eac5a34b5d994232cc13c8ca296730f0c1994b09872615440d0481988f62062581c577038921a6289859090b34dc42a9917c90833dcc6328f631f86315241fc259167120f62b68fec906f141434886b8906b0e4c581482b828e4d42409c29f1611200e2828fe88ccb142c9a845a18a1222821fac5650355007e1e991a70d75004600f8011077e0ef41e080190046213c41b88590b42057c0e883f51085168614e884287eb07dc0a38d48803f007c00841d583a2073c724934b1d5d007e1de88688023074400881d30032075400f83a11f060e34002900d01962c4c0a085a124ae397c40183df01ee0d641498019000a03dc2a0853b0a7e06540e88023183210bc21c815f09de2d7428683f5106a1992401c019000a02640ca81d1039e200c409882b107e210441e856d0a0e153c2c08787262d16867c18011003e00640e981d507420e3400280cb0a6a1b242a085a10b622e343444e6583a2073c7324e5f8b5216843044e2d9c5a088472f4e5183a2073c9ee4c7b9ca23aa412c8c7a9c5338a461282191ccd40360088019003e064c0618004a0170e74972500187564b926cfc555233135ee6bd923d1b3e08646c44fe98ae205245e14fe3872e4a627e1c25b18b13e0e0c983ad1f05321664283d69f0b15b42b98acc97ff2ffc1eb4f739ec6362c12c8db69ec7097c12e8d7c9e7f35fc6cb82151b553cf615d915c9e6f0f0c122819307520e341628f81015202ec0134f2f8912466a795c5ed21693c7e00a9240818b0a649238736802b005400580c49e2b0f0499a46f98df206e2786cdcf1b8a1aac6e34ef78aee226a764c3b3053e3dda75cc3c70ff93a7612691309d1f05242818c109cff0f1c07381c09c6f0f1c6004cbf9ebe3faa64dc29f200131f61cf855917c231f40d64c8b8ad22282643c50315f532167f1858098fb4d3c4f08b1695c73dbc5718aee896743142594c618a160d549a84c018aee1ff400981c497870ed45dfd22d03712e667ae8fea9707464c7f54b6587260d54581d18d1c4d2c062a7812725052bd60a48af495c71e5c38c4a13863e2e3a506c02f22c9282e247900f21612796018805703bd278604680450025273e7b0892186f206ba46dc5570aee0eb40d68be1241a1ff40e2808d002522962e284ad26d922862a38580913715542c748978092105c2e686c88027004c7b1489380264dda447c013197d222e00993109103004c8a3487d80264b5243cc013204d21c600989ce90df004c80541578026055a436c013177d1cde009873690cf004c5e142ff80260bfa42fc013193521760098b0290a7004c571484d8026236a317c0130c5d212e00991f6908b004c7f4483b80264812098c013026120ce00991be9063004c7e148298026434a40fc013205516ce00985b2804f004c01341ff8bb6015c117881f068a07fa40fc5bb045e00bc3968fc5069e078240cd01326c52046025910a8faf0c0c196820a8edf00fc033810902ca143c09e403380661dbc9af474380ae1d0a3e7c56b16091ee65658a610c522b6a36ac349279d1a6e08f819e8cc3004c1e18245057e3db45e78199264249bc01388d7251516be0278b15223e43a22d3c013014e462a2cfc013015e3e1225dcd3117d605ac67b44af80261f5c01380a3026d0fe61a7835513c1) (ReplayFast.packedGroup 6 0x622050ce190142382402d8da7042200cc70980031bbe1cac70e85f5000e2fec01885b90c9e180c2ec8def00ee37f49a487750dea062603e80550852138c6a040a18066000c00380a080b700cc709800717f6000c6ef80310b72351a003ce190066384c0038da70bb636ec10880031bbe16e4327860300b61f1c65b8fab00ca44ec63480f7011a37f48608001210207f2003cdbb042200cc70980031bbe2da403481df0ba617646f784331bfa38240c48e1908ba001c6c891090b9e13a20efcdbb0066384c0ef86531bf9077e0ef82110006377c0198e130b723e6c8358dfc83bf00cc70980031bbe00d401c803b18d2341c6c8914f1c4238640ef87d0842338640198e130006377c6dd8239044208b411b8bfb1b4e36446e781df18d2021c76b862d196d077e1f48e210066384c5b48267042238740ef8def08661c820efcdfd0066384c001862b1bbd06260198e130006377c01e803f008231a46838d91095a20fa042c2c523c100ce0198da70e6202145fd82f103be341c89b818883bf37f40ef85e91c3a02145fd84351bde00cc6d380031bbe11e481287791f5641ac72c41df810a2fec21a8def0066369c0018ddf03be44dc1f48d071c422c8c3b68ffd0a0a1fa20efcdcf010a2fec6fe84351bde172c0198da70c12389432d8e1d1b7611e410e87f28313373c8a786b4810b077c0c48dcf010a364489b913883bf38240198da7086237bc6dd821f1c32077c6fe41898066369c11180570006377c01881890006377c0188dfd064a16f470c43258006377c8358404810b1adc019c08517f600cc683817702d6373c83a8d40810b02146a080331a0e05bc178c43d1c1102165b4911b1b2200cc68390751b9e000c6ef843d1b7638241149110806717bc0e8800316d20214266803317f610f40349087007e10d47048b1907864dd40848f831c8e0c9401388311ec2092c29b852f0a720e3404b81a7095e0bc40664033806635042788d91226e05c46e744f189e237f40198d4100aa000c6ef803100fa1c9c3774033810a13342f78073006610a46f7403396d201cc4088d9120ea373c3a181090006377c6fe803100b200cc634804500fa291437740859bfa000c6ef8085226e364483a8d410baa2fec034803f086a020c6f780610c3e32dc23d841d0ef21c9e7d592131c31187e0018ddf1f5e03dc6dd8e1d18d2192c23c8d8c8bab021489b8d910006377c83a8d4100aa36ec115874f04b638620ffc45d2426190c80c4085810a2fec6e781ff1bde10c42ea41ff810a2fec02c8dcf16d21d0c0ff806f1f5e204470e8d910bbe28320ffcdcf010a2fec3a18cb717f601640018ddf006237f423d877700f902160e88069007e2c6413a861f02123e0c21a802701c237f46f78085196e01740ff461f80d22c6413a85ef210e0f0c5b4911b1b2200fc6e781d10006377c6a0832d058a009c04284351bfa37bc03081ff196e02346dd8c690452187a0ffc47b21461072001c0031c2607fc21d8bfa83970bbc1af40038efa36440ff8bfb1bfa10e470487271bde176400187db0f8a3ff464f93631a8232dc8488da703a227846dd81cb18d11f6e3be8d911bfa1c9c6f7936f1b751df6001877d1c42130c37e829b05e63d5c09d477d83fe2fec21c87208e4f07fc2178bfa8bab05f470441ff800607fc70984371c1217546c891370e4d1d0e11a8dba8d6b1ad4710472782fa373a2eac6b703fe384c21b8e0902fa373c83a81731a8113c61158dba83ff1c9c0ff8da709e217fc03c80031bfa111c2ea84bf22963642393c1ff1b4e000c2068dfd0baa3644393913500e61df46e745d583fe369c2788def1b76194c15841ff8e86102c2ea86ed0c7611d413a81ff00f2000c02690911b220bac5878dbb1eae46cc58d813f258a432465b474380061bf471086b11c1212fc8a587308bab1754398d0911b2117560ff80030ba20bac6dd908b18d217542058b448bab000c37e914b0e6238820ffcdbb000607fc27885d483ff373c6d381ff1b22453c3a145d59b9e175439380730ef917566f78dcf0baa38742ec823b1b2200bc7d78cb7115237f2393c4f103a2000c2e891351b9e1c9c3bec1711a811c9e001804d0212009c3be8e09097e1c9c8a5477d80f242ea2eac23900b237f42ea90c689e310ac70484e91b76000c70c914f0de2364413a802f09e11cc625f87208e4f2ccc06647218d62382235bd0911b4d00de2e89134800736ec00184392262384c0018e09006e364435b83e909d11ade35b8e1289d31ac4710400397f6000c6d391311c26341c0168dfd09d217562db8e18800744c470980030baa3872001c0031f5e32da2eac2391a0e00b401b8d9116d237f41e6915c806f000c65b91311a0e38643908da71c2608b401b864f26ae3f143e3937b0baa18b67d78e1c800744c470980031b2216ec116862d17f610bc6f78dfd26c6418c59a462d9c3244c470980031b2208b468380370e4e4d5a278c22d0c9e4d5c12d84f0800744c47098d07000600040168bfb0e6217440278b6900d21d948848def1c3217d470e847f0c5a1f7c3be90b08007174402791311c262da40018bfb228e01a43b291091bde17d402e8e1d08fe42c43bd87db0c5a38628a3c00317f644c470987319b4e2c6c398877d085e451c6f74003a262384c683823902ee05ac6e78d410006369c9b08b1a8007)) (q (ReplayFast.packedGroup 6 0x4002442c2a707663f9a43fc07302c908461538210867f0cfc800487b876a0a7c96c8fea90ef4af46be48738da24de2432c12b1f712056367926c87d739c4586418d90e606345a28865112a047c40a83ea90cb2d1440a818d168a2c1492b886490e714345a2486b8ce6212a430c6070cc520e61ac924e905b20047b0475d823a0d3c7b8418d8eba063444f4827822a0fd2410c3c10af220b471d480b8af216cc0e447e9871e417205ec0ab017a009a0c6c50d0319130e0249034897f15e424f855f0326070c4e790b70b650fc62bc8801038620844e743ef9002070a1f5c3eb07e2151c9cc88a086d71304261418d8eba227c0c6854906d622121f6d3cb0b090dae4058826831b12fc41383f107de0dac4178839031a15b42ca83eb07da1fa2417c5791c760f047cc91e7105b1cc40e2436b86d621da099c565093e1a1c099923086d70d5440a836a9043028c2d944bf897e226240dc345102f0ec480048158ad62242407c4a302a604a452b480ba3d2203a403c9211003038c06f80268fd32d4c5aa842b16bd1e7e26c83c50abe07047b081510a72167c4198c0e89b3038c8fe44bf897e209a1b5c3f107de16043cf87af06da0dac37b44bf89b2052445188951072052c0a1886b21e20eb48f385db00e212fa3d0c67321b51e7e1f883ef20020dcc1ba8594897f0fac1f68dd3097e3792261c4c31bad1c7e516810089b3228c5a288270e3e1e7c1f683f10ad213643d087b30b0215243f4880110e621fc3a3880a900315a41f683f109b21e843d985810a9216143d2870910ee2c7c8f3811503020cd48b086cd1002122c43d8747100d20061a788608fd320bc416874710011e7e5a2856907da0fc426c87a10f6616042a488270f4a1c241d683550302045444293b3101d1c7e1f683f10ad213643d087b30f4a1c7c0c687e903720dd43cf8549114a205440b81411042403440d48a5914a22143a3880e981f04c4850488b81c6222a37ec3ad0aca225c1fa86fd2249228e4518826980307dc18748a387d60fc42b283ad168a15a42a388a30f2a3ffa5a2c75d113d29160928a44896b1e5425a4b1b8d9e48423cfc3f107da1e7a522c67b0969222e06f813123c9222634390da90b70ea47aa80a9035a02ec39548138766204a428c67322491fa62b8888b0db64c1a3aecbfb1132203c522857720924e4c58d888907d60fc4282885b112a0ecc1aa8b45104e46848f491e710a2221408a87e90a9a1d742584bfb8aae00ca3d1c7a30ecd2e5e19e88349147472c0d64889911220e419288a296d315641d48f550e6206b25a2c3eb07e2153c08f9385232d2c8e1b3902690871a74198479f90861e7c26c4b1b90ee3c54522c889107122a62bb85590b1d22264548889141a21da454c557006622a444c4a0d8d9e16424f0c587039d22a62b893070a0a1c643d0888a914b06e41da8876912715642c6488f8a722e32444c51309f222243ca88990ae2222c3d2871f260e223c1f58877266e19cc25a9207022a4604413488f8a2a2252444c513111e15cc2b88888911f1e7c27c889911170fc41f6814909b112de1cd9022896b12d428d84b691030d540c08d4b0d7121f674a8e2c90eb09945c3486f8bca0722436c6730d79217628692fa909f09141bd82c504d63e04023802690970afc9d748458d7e440479e484387de0fc436e483f875202d47c0483b8aae1b22419c59f1cae025a0fed2e118ed077e0ef81fc9063018c837906d146520a6022929b027120462bb87f382ae07123f4c3912661017e01d805e8fbf02dc2b287d5203e11c429e91f5085613da3edcc37044639e23e8c21f045638ca3e3c4d3099e356a3d3c24b012d1df66f584cf1c091dde07382968eeb356c6b184cf1abd1d0e11681e080230044869473780224382398c01113c11cae0088e368e4f0044600472180223cda37ac01118f9198600886608b3f00442cf45a78022169a009c01100251b8e00888928d6f004444746b58022222a317c011110118b6008887c8c57004443741578022055a30fc01110d9179600887368bb7004442e45d5802218ba2d9c011109516c600888448b53004441d4131802204c2278c01110650c76008883083ff004441441d180221e9a0e7c0110b65009e008802680bf28cc2e286e28047017c2f24019809e448a008c023003200440e78e5f0cb635f418e8db11b6e36e421d84351b5a07fc6d740239086073c0e88ffa8023004401144e99a92086c6aa41ff88f207fa18ec84303a2073c6be8d9504322fa2173c52f038907561158c2283a7087c607401980220064011c843109e0aa443a4019908607440e981cf00320754011836306c20b9c5cb8ca122e60c7416e843d086a0c6c27941d58032210c2d481d10b62073c011836305de32848b98e650d323ba421e86a71db1008e0ea88428033346442181d1039e45cc0ea8ca11cf2392400c8023087610f421a8eb71db23b0c45280630bce1db47fe8c9f084241bc6ac84cd21263ba21e6c02f079912be05b810286631a4400143258aee4112178c50d1fc90a0e1d283108423122c31480d905064b3a0fed3d718b9077e97b93d726f906261e392a2814305d40b88bf280b742b498040338a26414a003c1cf004e092c40f9121041d000e6dd805b1b4e08440038bfb0006377c01880a10f920cc489e8cb700de00cc22184490bf6) (ReplayFast.packedGroup 6 0x241a5aac90911d622cc19d88f08127024c00a839d25220f9c1c18b551cda09ba5aac093002a4a441c1839d24c9261e460890911d63b9c47848e5a3b62392049c0150d9a024a45fc39d057e12dc80e881f02ba261c89747db96aa2302374c6e90711087610e8eaf1d0a087c623421d8fb608d410e463984663922279c043082d024e5cc809300d200f488740939732005407986f1012614447d983bd2406430444690db17020c7c2794093802a2e6446686f10a1a40b4049903521824c9471d4093802a3d5c2b0932d0c72024c71d463981e64c2447385810f5e3d7445f82a50c72241a81ac90125de37d49ec8db0a05b36cc81a8bf30472436c9918e00973323342868b991f82431a5ccc015071240b421b907f120211bc05f80ad1732431a816cdb31b3a087c5f949059bea366c1108db091cb056c8a6902c917f24144728feb117d2d565aa88f0a18f03cc5ae88e6a183239c487890711821b9c4814e61847208ac73050bb848a433a85bc40f088539b636192731eb10f861ce86c304de09b41c1912307c11a5624f855d0a850c5e34a8697062d32f62b5919a985b30b47364cbb9976332c10d8cbc9cdb39b410d8ec6a163080c42781db0719428e7cf8245077e496c05f839d04d63e2c5c481f08e43401c10187209eab08147aa4c55802a38ec719920d048a0e7462a50a1848a065471980bf06be3a565c382688dd34adc7fd4317862e1ba2279c4f30bf2427c74a50938a964cfa833c52f20cd01a60348082a1232d6410a82211b0a37d42e5887503e1422e5e286f1088d420e1c38113103d2dee5bd90daa103111c22085c9200541fe5f88db1043e366a838c3c124060d7c1ef4f938b3a3e4a837c6491bf1418e137865d04924d6a816c15b20e2202a7f2c237047630aa7aac697065d02160aa80849da7152c737c54712bd31567cf8f5504d521f643e8e3d1cde086c7694c239c0236741108db28d6f010c9854093a4760f042bc8195038a1adc04984dc82cf059c5eb8beb02f62fca111cdc317e2088c6cd4b998d6e03c2394c1970e511e6668e8c4b02d635b210ec21d18451ba680e81ce867f1ba43dd4015802a23ea0c7cb9907b105a621f8043088d00568318fe50746063c62a81e51c664c2400a8561208e19842868168802b0e8c7c08c5503ca091400a8799205a3db492083af067d41b692e80cc96e714c45b9506b8546239a0b4d32d02d2160219fc50d067d418e7f29257031e22cc48488e707662d92829c39306aa38fa81ac9011be50cfe99688b3120e23c41c9856b067d05a63dd8769116605a447850258bee17ac22350198762267a806c3b314b13ffe08f8abc9fcf15843164fe59fca23ac3e789069fcb063c4594fb98b4224227cdc70d0f6216827b8c3b11fc525162a585471289062612281889eab011c8164f3d87761c52732c197245d23a64df8f51155922c673280ad004d22ae45588b1023a23a2480cf3d0916121c4804f3d920a123447e4f37888e11042e484169dfb0ed43a647158ada1c5276cd1432249299e30787eb8126115a349c35506e70d141b9466982ba05540134373869e299a1a5c34513d1063e47d8ed91eae240c892850d026623ac1a5838f0a92063c98488c1076a40020c7c13311d619cc24f84a70aca064c26685790a86112c483834b071e15242b593c720021ec43d9836f06e60dd41d887490dca0b5c36e86b90d7a0464334818f0bae1fac3494ed992123d5c481854911f6064c483856b278e1ebc3dd8f5d0ed23b6446083b51fd61d3447388eb1eda2bf44784ed99eae241c2b589030a924f1c3dd87690f621d2447d83551db247344754ed99206241c24388fb10ba0d542bd91251db2031447382a311993b6647d86d3121e3bf415382df210a239a76bc56b120d3b0e15f83329d2b07442224e659cca009a4c3c6970d2a261a72fc0a91cbd21be1e3886e9ce30cf41a48a6a9ccb207c8734e5f817616ca72cc533012d395e00e84a322e936460548d909c5b151c7164e37858a4a8a71ac3490a124002719c579078e3d840e281530bc938b62a48abc9c4b10942204e219206121c4834e1d890e23d20eac1d51c690b2616491249c27175414b4e09802e002c09e4dfd803a042c8a24def8a1a2b626efc50d1be5197e2ea865e9673081459c4ba986aa2ea48cb4dcf881614542204dbb878e236a6d3c50d1131364605d80269b1b186c23248658942219259ec67b024a2cf26afc67b024a4aaa19dc2bb067649e237fc0151fbd1b7e36f86fe869b18041a686bc9aab0d146b14d4b87622a6242dc3b51389165e2ac885a831b06342cb4009831a0022370c18d0dc11bfe0c686fe8f7f06343df46df831a1b7a36cc18d0db135261d488a49a8f0efc1ce824521063e1a6a0c39b2309077e0ef92f6972710fc2fb8b929a330e944524d0781823e9265bc3b314c132861db8f3c818b09141d483c7032a2d245d2907f0baa2f3c0624c9f979e3db40b2481b8ad6143440d4c7d87663f8a63bc69d18d3499c0014c5d8ad62b2a5cdc33d17352d7e28685171b652d56286933896a714345ba4b458a462cf252bd1db041601cc87a49218c021cf41a691c2914b15645f081ad008a228e1e28811011a1ff244fd1b907cd1b9e2b9862901b23fac3738f2e8ea71d4c7f648998a2e382a44ac55515cd21761aa885c90ff043c43f489186aa))) (q (q (ReplayFast.packedGroup 6 0xbc455b8ac301e626b63148df8917b26bc24589ac85e306dc52a82f11dce4a3445e4ee78a8a477245ec1b7156e26c41dd88bc8dfb024c37e4ce38ad61e1c65e4cab8f5e1e146454b5b887a41fa5abd3391285120e241845696a736c46fc82791b35215e5f487bf99ea05ac69741e989e209bc1368249103e07a40e74715923e4e444ca471192862ca451246dd9eb6290a24dc9811652247a0dbc2f1036e126c243854916a61b344dc850d0ada4ce42c08a910f620ef46c7870d1f6229d435f895889371234243928d159d06de17881b709361b7441780f11732338a36ec1b70936024c06486dd18d51bf645988dd0a1a4e8a36ec8b3013e237224dc49b01e22e64655449b85e21b34049882f0dba126c53246dd91662374388890e836f06dc6ff449b94b224ec5a18a208907184c1c643fd823e29720dbc50d036d0ad62b58cbc836f06dc2888df2836f0bc436682b50b0a1ebc3c28f5d0f6203cc2668df91e7a033c7738b5b16ae1c342a48f1f131e15b438a81b714b2215c52e8365028a113431186270906389c36e84211276126c3bc86fd0f7e0ff46ea4f3d8d9a3b9c6f986cd01e637e46d881010c9210f46fa4f1f8c523cf44dc4ee78b0a1ebc7ae8a6513923fac5674ddf94924ce44c745dda6722a4215ac2f10d9a03cc1e085791bf238ec0e2920301be16cc014808117e23b9c6ef84cd09ca138c0018de30bba0ad2773d1db20fd3abe2b69000939f12244e74d5f86aa357a746c2191d1932f62a493c69917121c65e475d872e1d723a1c4fb191516ee2dd8742896f0ef425b4811878a204274ac3b5203139b6049890a97ff01949b244098b8210225b7cf87048a0efc990839d1d291be61da86f8906f0d1441b46618746198200ace2d11220e441c78a2f002a29ca4c2c3b3076a26124c6c3b3076a263a46cc0b1020523562a48b651fc626fc92b89948f970ecc1da898c8aff0ecc47343f187622a72178c2f1156e15fc710856b05e21f2c1f88e6d233a2954517835501b20a7c5ff48bd910229521f8c2f107e226c2178c5490afe121c1f887cb16de024c98488bd11aa23641da839105e12dbe3e5857f090e0fc4806854916de46747574ec98a922242757c9b9146e15b474dc391112131562b68c5496ef15ac44848e3872622421f8c8e316ee2adc1f887cb1cdb39b4742c3b314a939b64a8856b0726152c448c50d112139662a58c55872640025bbc57f1c4215fc3e583f1090e2dbe806854916ed2d4e2468487159d220606c8b528f972a842bf8487154d1b7e1578b6e802b005405a87cb224915fe62a83ad1cb215fc1da86df14aa143447085490b0a4ce41c8838f0f6629245108a430e0a1b944404c558dbe39642bf83b518a915fe36f857f131d220615f8015016a44941fa8673022a0bbc179939f1101396636f8a529c9315ac4dc4e1d87263d4c0b6921c8dbf1b7c1d98e1d0a92152c716895111c204cc1c78a729c3b1b7c2bf8e1d10ba0a8c5044e1d8ad6160c3d787bb1eba1da47f58a458d2a25da36fce1d0a922a821ffc3ff07fa1b7a3e5d39707e9175e1ca834f0cf6049452286b90d7a0b640c3873d00760ff42eb87ca9c3b38742bf91ef0b061ebc7ae8feb154d38762bf89aa904f050c0aa81810b3e209a64dc2470492115a62ac8ff1275311e5948a2696b30e4482e48ff872623862868355265d1a561518b6e8aff15fc34a88ff07e22d644708c47145d2d6634a83f111ce1a541f888ff0afe2d6451b8c47853e21725acc5490ad64f1c3dd876911ba0f561d983d48d2b15fc34a8a5512a20ecc2a58fe316b2152c2b585830f621c347a98b5594e6495c7ff46958afe1a542a48b5514b215ac9e387b10e1a24ec5948a2096ab2d544ac8ec9146d2d561d985490ad64f1c3dd876916aa24d41eac29f07a92d561d98b548d2b15242bf8695201a2dde4ac8b599fc629d45b29257158d1a562a4857f0ad64f1c3d8870d16b224ec1d58579032a4b9c8cb809904de091c12484570d2a29725acc5490ad64f1c3dd876907662d5442e82a312592d561c98b76939f18a432a457f8afe0fc447148ffa33a00522bfcaa1129a480c2868549154e15ac2bf8e9b0f621ecc386870516522a245378a27068a0e9c92b8aad023e1a6c0c3809900f209bc4fe836107062394111480f81e615ec3698e1f154e18a455a46558c361952403c5b30389157e1c88c9a897f157c2bc84bf015e273a3edc579101e1f6c05780a31002070e2d981c28fb715e440788ff100e16cc40087da930f13c413748ff874a04bc0d44655854219521f8c579032615941d691e7241a0fc409490331db2395a471c0931c42238a46ac8d511fd238e47d88cf10b9235646a848711c60a7c46c48ff9c3a23ca3edcf61070639644e747218c560fd219bc6870995024e00a8093066e467a37fc24521610cde00a86cd002a024c1df839d0e420cdc9278359163e311c851824512022d645c382690dfe3c7a19bc01501260efc122839d0fb6480c7c3929f120236c45ac8337219e4aec6cd8f9f212223323edc01501260d7c7c34721802a024c390924f06b2261c85188ff0fb5261e00a80930e42493c1ac8c468e43024c122929f12021c84455813b19f91c8600a809316aa261c39090090599261e984850d130d2d5600a882f24062d52623c01501260efc1ce90a118a92e6647388c101b2) (ReplayFast.packedGroup 6 0x26c42b68a710a1a16143d78f5d1fda2a3a538c39f1eb62b0c53988bd945e280443bc1d9055621da13fc27f205a143400388bd05e24ce4545902d000e22f42b681b714e22c062458ab694e3253c582883914e109fe00389b1000e06dc2b682f10b061ebc7ae8fed151e20e44a8827f14e52a2e54e848b1515264615592ae92fb045434393a692d7006c4814683800e240a318c25b05a5098e30d82ad04c50dc615683f0800f001c3188e20800f001c31880930d062374478839106e123461c8838f11a11bf625b82852749001e3188e210dfa18c4003882f11f525a61a283950576049494746fd8c621bf2413c56b154d1a0e90180068c63001c2bc9393036d14ae27890ae86e30ec4470426387223ddc1b8826285ab1a0c892423d8b3e1c82010c23d0a55001e0108007206a25a2003c007004224043da87e50126243c46e861b0cb22332010c0071182001c81680930a9200820ddc3c3204500862b688fb11ba0ed474d4007800e0b540dd8021036e20fc7248e950a923a6c4c042d585aa06ec580933c85ab001c16a848d037600848ce896b13010b5600387bb0ed21ecc38287b10f021d240dd8021036e209c4e483910c620d541eb83d306de0b544ca89b9165a026412c929d07e90b561c8835507a60dbc1eb91250ce6265412d82d48c6314343184827a33a2602003c007037626aa318c3ad0aca0f0c0c982bf1326405431682bf078618c434b82971d860cac0728335104d220e07080e5004d21b64369124837700840dd80070af61b4c8e741bb804206dc4be883f0ada15240dd8883076a15b42a487af1eba3fb474d8a24837715b42a48883078620fc1d68565076a15b40c987af0f763d743b481bb019e26444f1c2bf202a264c14b86310c59264e0c983ad07860afc80a8565040a18b24c8c3b50e9a15b474d8a2292fb0084003856d0a9246748068a270f621e0455391e71f321134243809908ca449414d8db104b63612341c1310d0619fc07282031c2525ae156885c92d32724246933c8f2f0d844b540218042001c46a896900421e5a4b4c021000e25a446ac99f123e26ac1d888d492d725ac6e849698ada00840038549036e42bc04c900d0f5e1ec47ae870d1fda250c9738a888f2f15b40f4900c804306dc010879690573db40a24797867e26e4671849a804306dc003833f0ada152444187af0f621eec7ae870d0ed2175c7a88e1d126a0d5401045d7988e25321fccb29144e465c51c4021965200844a6433f878609141d590af002202c405280e5004e1ca404242d986c637440a2c35707f1001e0db83bf000e456496d8145036e001c816919d05b204cc2868f990132479c90683bf073e064c09e810b202a15940c985491cae159c3cb848d0afa1ec43c089b9165a186c4c04133877e4564099835e85b306dc8ce83bf22b20cd47ad91e71f32045404c85d70a1a3cf4166824d0aca064c2a48e570ace0b64246857d0f621ecc3a487810dca0cfc596861b224a25a435cc67323b10cfe4c889b312e2477c4be42d9932626dc4bf8975137a0e5424381d923aa19ec19f82d88baf322c0db4145836e001c1df9159028a4b6c1df835f22b1061e3f28658828b40b40db83bf000e456419a8f5b1056322c79e850d1f32026490691e7206e15b42a481b70b021ec43da87810fca05145118a81091a186c596865913c505168f381150a9215b42c087b30e0a06040a286e50f621e543c087491f3202640c386b9167a175c294848d1b191ae62a4856d0b021ed43f287b10f022b5c246861b165a19645014187a3ce04542a4856d0b021ecc382818700f21b941c38a390cf61ae43458333050a0402655c61b0cb1322e1df87ed040605740728293052e0e1c12683330d2e18ca415c2451e3d1fb61cf92372066167a388c399105507a63d787b11eba1c347f68710800f06dc816800703d20efc122850d13921234848871483d3272424d848d0fd9001e816800703d215b449a89670c36123458687b50fca0b1e32c892c83d315b42a481b703d214345ab41e9848a0e741df801112ce033c0728b0d12b21cdc3d792a3058e1e141628c8b03d2188485440078ada40b40db85491956001c28693390b021ec43868710800f15b42a483a10a1a16043d887b30e1a1b945948fff14820afc1ac8007096e06648f8800502ba40f2003c3a106b20afc28683bf13aa0d5c30092cb0d7a1a2c3398fd10d4a2f5492e820302aa001a655c56d036e0efc2a48245195614342c08fb321232e249274cab848a0e741df85491072004406780e50e6e4a8c16382c503d2081414a8621212229d45408cab07b142462b68b04a06b15b4806502da4b206da80ccfff0d9a363a806c54911053ffe35f8b2914453ece3d787b11eba1c347f68a6b8d7e29aa5b7c09916dd3ec6999857c9f3f4ccc7bc4f879cca009a79ed1e7073e064c1de84b70e520b3271fc6cd07421b0c137927304d5345e1cf8d1687bb0f741c64d178fb641c2580c48713711e5e41789c887c34a349e093b70d86247c4df86730f2e26e42b58487212602641f04797923e26fc08f899502761afc1cb834f16021c3c71f85230e961e5c9e882d9240e25dc115845d1a2d098e594809f04c53c7e1cf80b504dd3b9e7b98fb0935f0e0c57443e184da07941f042f18a9625420dbc1b714aa06dc1788ab7135e122c56149af836e)) (q (ReplayFast.packedGroup 6 0x4b2c35e868b0ce6495c352906d1095084e4598c870f621e5436693b70d862424339916c83d31b347ec8b10830f001c19881e9030e48045588ab50a062a9c2a4848d0afa1ec43c0919d144e186c9588b2c830f001c0c383eb08b6084c2b485030a921114246857d0f661b943d887810f5e1e747cc80990986186c5968465152214a426ac14b0d22136a261c8371449111628185690a922a7456784870afa1ecc37288368427116c1e0839f0426039c9c98e7f205214bc87b87d31f9a28b403980750eee0a4c30886330bd21112109cadb147a186c5658a610426273c91b87e101324f321f5d19d09b209ec3f683ea8427152456d8acb0f7228f45308ad3091a15ac32a85091f61061e003930d073e15248ce8213091a061c281857d0f6a1ecc3f28705098640a419a91e7022a13542cac5030ced130e986848d0a92061c281857d0f661c143da87e523ce045426184d5930232ac4bb44c38a06052419f818106ae27720c3c48d261a28f450b861b161a061c3da4213a61a0e7c56d89c90a06084c0a490290b020cd491287b2888b449496d84c32166111222dc3c1016a2c849aa852f22823f340e243eb9f32479c79e80a3049e18ac76c427b81ce116a109c9c9067e29920f4c331000e07a40ca87150ad2140c109894d156a0fac2468a2727a229bc13d83c701ce39fc1229243193d09ee4078a528427001c13d82130903210c4a1421384f615242b485030b021ecc38287b10e1a001c10980e71cfe175c0a1910b172a3ffc065924f01f20b1e19a92a4842715242b485030b021ebc3a887b10e1a0b1c0c580f309aa084c24044d590862922109c44d091a15242b485810f5e1e14109448190862a42163c3c1153a259c0a586bf16522a04520839b0bae0f7c50d8a65066a1f0213dc5490ad2140c2c087b50fca1ec438687af0f0a0654479848d04f6120473f8d47126a186c163448192b20f0449d80f3139e18a449a8f2f073a033c1ef8b5d063e43d213dc5490ad2140c2c087b10e1a062c35f827b04ea039c47e427b891a15242b485810f5e1e1436e80f311de1134109c62916ce3cbc2408595019e135487a8003042609ea477cf5b14e91c560f483310a92001c56d8ab112c612341e08acb0ad632f45a187b10f6a28f438687e5073a1afc1ef8a7d06b2175c50b8a610f723de22ebc3c107c3091447441e986621524003930d11de140c2c081e90f5e1ec44d583e11eba1c3459593390bae033c0088a8883d34c3438a81e91086267a0f4c5490a0616043d8870d1d1e0cfc5ab81e91f660d946ef8b6f03451c569868503125e27242468f5b0e2924be2a485030b021ed43f287b10e1a1ebc7ae857b067e2cac06788f3091a23f449d80111eb624d465590de91fb15241f586bf0dba00447ad8a2291e7259c35f8f5b150123be986854915b62ac44b189c5161a1ebc3d88f5d0e1a3fb435f8a991eb629f241bd1250ce620da46acf99241a235405181571cfd116e1e28f61038214bc22d471f8e3e43da474c0e7248a39fa3e0c6911801116e26c879f02a2167c3e080f9007e06aa1b6c07f01f90cc61b68549000e116c92c92010a1a16043d787b10f661e743ca870511de39fc0a18ab111d21a741988a8891df1524003836d08b64964900850d0b021ebc7ae8193156226ac747933916560ebc54480cf0aca0eb44f185490b0205243d9870514de0d3c91048e985aa479c5568115238e3dbc35481809177019c080445b86da1524003845b240214342c087b30e0a22ec558919d23ce235408a8caf151123567cc80a323ce0eb42b28193078a13642cf81310c5e3b646fe48bb8a92001c1f0845b800e4a3422d48af807e040a22dc54908b6140c805869d1176377a341cd390937052c0a4899e88b74c3480687af1eba27147f6900b15310db61b6845b24b2253222dc36d0a92001c22d8195078e039c24d92010a1a16043d8870d0d7e175c53782451f762d241d18ba50ba9126e946845b86da1524003930d24b214342c087af0f623d7438686bf13562ac45378e8f0292495c1b28e2711d10f864d58a53067e2ac21b6c549000e0db4341928d12990db62a4800703160f8494692010a1a16043d8870d0f2a1afc5378ab124ae2ab424c811f1c4e1a6c258836d08b616521f0c549261a23bc28685810f621c346ef88af067e235424d86cd07c123be98685490af6143458285810f621c3447788f314a60cfc4d548f38a1a152436690191b1e0f8419f8a4291df2ac436693b71b1e145c53b813b1a4d22ee19f8331133d22be54c93391389206e2b48c5c8d07258c49d891f067f0eec74741b787622a3a00ac3b51361001e34181b70036001c40d8015115e0cfc0db883f145e26c41c8856d17362a3a457c3b1076a266200ac81b067e001c8ce8015145e0e444d88ac3156e0ed45384015836e0cfc40d827f000e26c42b683b5002a0b568f38f9901460b5240dc27f000e2a8219fc33f000e22bc003833f012623cc497896b1176480c2a588ef103623f2479c27f067e001c47941378e5204da497c391072624ba1b8c3d306e20f5a538c48b11c125ae28683b506aa152c62a433f836e006c003833f12a226c42868a8f0a964ce219fc1b7000e09fc19f8aa112a226c42868a2f076a0e441aa854b1d5d09fe0db800712d6001c481902d000e09fc5808ac284ff09fc816919d000e) (q (ReplayFast.packedGroup 6 0xdf6994833f0f662954382902921ee0cd430842f18a96321c74787b106ca1c3471386bf03422af44be8a7283d3058c82640dd818a0bc42be8007157e140c28d851903d203745508695151e052c34884db0f4a1da43ab837c8d2b0314178857d1c5a07a406e8aa1000e2afc58f83af14e61a543b3878f1c42463a0f4c0c505e215f47168007157e140c2bd81e913611bde1dc869115e107a655f925714e61b540f48aa08afb001c0628abf05e24ca43d787bb1eba1d443b4857d15424c1c4d8837d151e195448146958e9a3a140db827b120515f600380c5157e140c2bd86cd0afa0bc433bc6cd1dcd19568ce88d481bb1b3406e42f1818a0bc40628951000e031432a8abf26521ec43868f530d7e2d5232ac0c505e2031432a86771542001c2bd85030d291b7612580268d4b04741a7922a8d2b1b342be4677a6521ec438689510d7e29ca32ac007018a2afa317c3c51539176e02293188a533d7c2af452786924f0a1fcc11d24550f86349835d1a610ebe26c879f01be176c607813106f602bc2cf815723510df61d88b2320b90d9e1d9874c85ab052c3488ca0856b052c0a488b8847f15ec6d34187931a1d32062c2b5030e152400380c505aa08fc1b385690a0616043d787b30f763d743828769260e0df41d783e111ba2d6447843e1878e140c07381c11ec2050c2978b6d022a0d540c043af93022d644cf437d8ad2140c2c087bb0ed24c6c1d7833d06f90ebe51283d514910df62b485030b021ecc3829001072228940a5922086cf242c54c8a3d067a0e441b38c5d07f108fe2a48e71068e08fc48588f10ad2140c40b423f847e0d1c738854906ce15a428190010b023a543d987051cfe050c91043679a962a641e9875f0ece3d743c78afd138a4e4c5658567197908fe1a38e710a924c6c11f85690a0640021a3c391071e288a11fd31b153228f453e8a6105760e441fc87e9047e149a16ac54905aa467448588f10ad2140c19e858120021ebc1b38751204d0b561d783b126363a541f088f0818b0ad40c38549000e031416a83470a5215a428185810f5e1eec7ae8769260e18bc46e88cd06a20df2317c62f13020d541eb8631855225da294c90b147a3174294862f81ce4e4c26c8e7f0a5e14e40a888330c5d14a61c8854910b622421a3c0c50a920d1c2b485030b021ebc3dd8f5d0ed24c1c32a852911ba0f54473452989b2121e2b284659f32028c31743478a9228f465b8c5d1d350b560038187056a03142a485290ad2140c2c087af0f621eec7ae87490f021da498382d511d623741a388cc85ab119413d8465130226541a4874d07ae0dbc15689c91abe0b544df44658cee15245108a4314b20e441a4874d1f32479c226848707ae0dbc04c81150c62119233bc3b307aa1d34511465593020f544c74529818a242c51e8c5d07f214a442d82cd81ce39fc3cf8151059914a662e83911d910fe61c88549196e2242062c54907f215a428185810f5e1eec7ae8769260e14a432a88c1119a1a5436f88e7018a243a32ac677107e195233bc0b5075244fc0d484d90252207c5bc4655948a263a294c3f90a9215a428185810f5e3d749838655107e14a4460465587f215242b485030b021eec3b4919d11d615fc3a643f9921602d462e865507f229f45c28ad30b421eec3b48a170d2a20fc5304655907e32da1fcc74d0ece1e3c65e8aca856b001c0c382b50a9219542b485030b021eec3b483f9126a2bdc154892c87f3061c00382b50caa15242b485030b021ec438683cb1ffe495c1fc465592c628f462e8b290e1a1ec480642b58a920ad432a86770ad2140c2c087af0f763d743a88769260e1a9436e88b3123e24ec4a18245078e039c19e83b102960a4c94081f50e751b762c087b10e1a0e4c71388e30762495c54a46a58ad2140c2c087af0ea20ecc35283670726409c4a146a58766224233bc5490caa258c6a58a99067a20d492b8ad28cab39c432a85690a0616043d8870d0cee0ec453589428cef16043dd87690e9a40041c9893e8cab352c32a42b58a920ad415f86770ad2140c2c087af0f623d7438693070d4a1b7448f908512751b7615f83930346389c04c86dd210a495c52e46dd931e4c847b646a58b021eec3b483b30d2a238c4964677857e258c4b589c50cee421453046778cee121c5654677876623fa15ac5490cee0ad42b485030b021ebc3d88f5d0e1a4c1c35286dd0dee039c00846f7923e1afc4ca46dd91d6483c45946a59486483c49d42b58a9229f44b186bf0e1a1ec415a8aca8cef15241d986550ad2140c2c087bb0ed21d34471893e8cab29f47f1896284273db43308535208d061e0c3821311f5184608a85948afb3fc444c4529848a0f141d481931f0209ac05486ff071a0a4c075884e898707141e288ec8427061c109422782920612109c0070426242c28185690a9215ec26189010afa1ebc11388eb163e242428b8499120e11345dc8bb70ded089e48585690a061524480857d121e0d3c11388cc89874f04109448d8d2227c2222d33913e10cc6485884311e1089e3d986e50a06180443642138a92001c459890b190e1ec43868b2911ba22cc003890b190e1ecc37287050f5e1d44281821311e2052c3488345061e061496582271199084e003890b1166321c3d8870d0d7e23ac109890f073a1ecc372850306b20afc46683570c02) (ReplayFast.packedGroup 6 0xecc083852912c90f8641a8aba86ef04ec2628cf714f224f21b8c9411ca22a321a9c01101ca14ac39b851886770bb444642618aba1a9211ec6cd07ce26bc71f41b98dbe0d4c26d41819fd60a9c7e54107a33a008651f80210302041c92b814115aa2acc1aa81b90cf220d48f489648373041c0c083a724ae2b5490d8673037247a4901896515b21eac08f854f224d06e6010810702820604559839106aa495c56a92c1106a259419d81b882bb0e9c90d86810d0a17547aa8e9d1fcd041e51f818102ba0084366889f1b1e4a349da89c715aa2a6c083896482bb2acc0ae826106aa08f2130c1810caa1f6c130423d8a461c343b083d7055228620aec371156505560ae815504790dc61b883910c490dc61bb92c106aa0dc21bbc33b072206e62b2819303024b0415f83a7138e298c1aa8fb50786264c80a83d315b21d7c7ae8f850372050c19986970c590cee13a8391138e0d54292425781c2482a0ceca9b06762b520c0ca3f04ae00840ce814107421b341fc867703021574362867314fe25942918f9d0eb906069468180820f0e64083418194fe0ce40c0425787f22a6a0cec19d147d09560a58256833b067453f425387622e5a0cecab304aa12c41fc835d06922a6c1bb80e712ca067408e818b078e0ec41ca8253242a050c29383d284a70aec34e926715b22e8c65782530e050dde1a4896507fe0672129c3950e92094c1bb425589620fe44fc835d12920fe425883e113f20d745a780211b56131412a85b117664ad41ca84df05761d64385852392ca2ca4560425584aa372226fc941160e2a32262c13b12b633da258c4b1147d070e2bc81c289630fe430b89f906ba12c21f0c99b07c1060656a89c715360494285814712d21c1c0c044b19afe36ac12d8dc887f3008480583f887ff0aa414f89d887f30fe41b19187147e286453f871312c90fe630b8363230e286451f8f8f14fd0dc64b28a3f160e2b02164c3c509b20b240e0402180422b721a2c4df1cc90c3e82790d701f107e668590750eed06d61ac82bf25be182420c85eb1011064619c81f8804328fc0c88021078206d4130801b11ca03cc18692391b450c368868a62859305442d380fe857b18a41508db884af04742828caf0d2215bc1fc83710e01008651f8021138d07b615587d88043064412b8021036a2a6c0a3834503da1d1c4b283990cca2b5434384c518ed07b656081ed02670efc96d9158804306d40c88257153629fc010874712ca04747c28fed0ea64d3438b86a70ea90086560861b16c62b0453f83951536051c95491af15b200844b28b290aa20af2010cac114fe2a6c15d8339077e0e848f3920d02660454164903715aa0e345a0850b0a9a19ec01042bd8e1e21141fc874b0d4e1d720fcc34f14d106d60c881b503f2495c56a41f983f22b042b083bd06b245644b287ab0a161c3c3728a1924be0d5c35c41f9877a0d648ac81ed83f225920dac191036a259453f81f915820e8415e8ad520b628640f68990857b04743d5867b0e1e1d2c39e8a1883f31bac56641b583220e8453f8877143106463138ab2820f051c1a2866481ab14146f740d18a1615340a383b9177e06040fc85230e021c0c346868f1eba06443ca81b50962034406a810707fd07e6285854d028e0ee45df81810a461c0438187091eba1d440c887950fee06d4186830f096219d406880d5057a07e41ff47558e921d72293c75f0ec21d8c3a887490e0a149a0cec3b107220f3c0ce87608c4f189c56e45278eba1dac35385268c4f189c51f419d8316067239dc687098909361268f96833b047415d819c8e2704740ec871319ed189e15683cb20850b4e1d3917084c31a746348a9a84af189c531419d8e921c340d0819d05a60b5c28f825f04ae0982389d16f1afd1b6e1aa88028c4f1c7456646258cf2271c54d8f851735157e1c8855e8c4742641994617875a4af2294c5511fc514962928acc837b475c36d81bc8a4b32fc39d444f841e0cca0d2c5291fd5053e3488343029e475c3aa8c00824f06943898126831b189c311818c848714940dc4191889e189430b824303211cee90e83d30766262a38ac5570d9e163a36bc577209105663fe81c721d60e0c0ac8153130d157e8e886d70abd1bfe2bc88068def154c26446eb8aa2186c04f8b290f06472217ec2bf05f91a961d586c924ae49d234ac64b1c1d184617092748afb0eac2e386c883770d8c0dd83608a3309141e18e3689b718049d84089811211221f0c16307c10fe619c83eb87f21afa1bec6a50d7d0dc628d86ea85e31bdc28d9338859b0e447da41b78a1a0d546424015818a001c06e8abf0ad2140c1788aa1002a2a3c0db814b067a240c72c8951075a15948ce8a2f035a0e441b88115178d005606280dd000e2afc1788ac31542005492b8e2d06fa4ca200ac0c507d625440038abf05e22a8400a85030ad229cc1c7834912060ebc1668e2d1d0a40021f5c0c501ba001c55f82f115862a841be8c86802b26c400a86d51d1e29cc92b8e2c86fb1eec3b486df14010bc600380c505e22a3c4218abe85e3001c06280dd05e226c41be895107d6240a1bec0c5000e037455f8503158615ec2a58c870f621c3435f8a7306b2495c41c851714aa280415283571d490bc61d08abf05e225442b284db24ae38b41be44db957e0bc44a88ac3120629cc1d0919d1179)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1eac51390db0ce644741fd920683ef00541e081f721b60cec9a041f787824a3400a85610ad6152c0fb848b143629042868357073216041f787b115ae1c34343840b262e068404c811508e507de946856b0a96160c3d887b50e1a1f9426f83990f56068408a81f715ae4e2c50841f7a51a03cc34393a714ae37e43148a1b153a0a740fb8d9489bf29049c589d482a715e471d81c52282037c0a984c58b4e008408143fd86ee03745538015251a0f042868acf14120d5c1529257158e047c1f78a3701722dec67a43ef87321eac9a8870d02861ec40e285670b410dde06e8907002a152c47d8141121e18a424583d90f6a1f940a0890f1ef2233206ec37701ba290a1bbc0dd06ee0fbc00a91e9127d0fbe1c9854b07662ddc06e8a74865315ac1c9854b07dd03761bb80dd065200521fcc69d000629243488a6086530a0c49d83fd074e298419483f8897f0ab41f043fda4ae480c98d84be81bb03741bb424992ba122c4a941e596ca28c20c8c0b30205037600a83fd01ba13140ce9257233a0e9c1d9857b0172158486d9341232a407c2388b9d0d02064417082ed0706092429e81cf03ca181428b90631dba0a8c4969257097d131606e91e924ae13141ff83b3126a257c1c884db8a8e2242262d257076612fe1c9854b16ca22442b58ac687ff15ac4ac43fd87960b4e2bd82d286ef0ddc47343f98a022bec3d8870d07fa3d4a1bbc37711d50fbe245888486ef0ddc1d983ef1eae00521f7c093121615a499688e311650f86245885c86f7151c4844377874e0c5c2a389090d0e486c00a43178796233c18b42d38ac20b4a1b8c39112690d4e1d383298d0e486a18bc9070ad606da186c11517810c0e2a59012857702dc07f427d911612fa137c3c50fe509561bd90fa848f2d8457282331695090e7018bf702f2340a11ec06d1f9e274a0ebccff19da05cc5eb41c980ea058209bc00d0e5d0086040807f004d00460108011026e3f0c1c183ab01724d0486d83df07d2040a09bc0110ac2008486d80b9026e3f0c13683870706091c11e9257033a0bb41799187203e11c429e81c903ca055c0eb423d80420044106c0b904da49f488e41898212408209bc0210022041e1d580b91f02465412380d1820603fc03f80f4802300841d5813700220654068824501ce0f1c0c48f8105262f3c05884f100e621bc308852f24bd034600880d1251a0fe2068c0210022467409b83ab230e03447f886c327760b84298852f033a041c1b0819103ae07941c1826f014a16cc08983ee83cb065495181c9048e16ca0ebc243153507260898801039106468a780cd25a609aa083c19d16f2091c0838190833b02c45c54191848e0f14297853102ae420c07181c8820f0f148a7826d0162055c0c840d1a30e00848ce81370da6495c083836101a2067436082e1047a07948a781d7235a4b8c10641d78022090c2bc813700420b841d581d7070609bc05285b323c20fba0ebc2430022065401092a3048e16cc0eb42438d3a499c28b80d51e01075e37f81d6847b0084008919d032a04dc1d5826b04da0bd464d80b102724bd406680170a86082c2bc81d78d3a145c06a8e7c833b00840089187026e1b4c531810706c20eac7bd8ae10a5e07940ce82f907020e1c160826f100202940e4880b247221fc5598e67054628620cec13700421b4c8ce9257020e0d8457081e50272005c1059239230e365a083c011032a04dc01083ab057e0f145bc901d048e041c2d4819d03ca448c0ab912f0bf20ca20cec13700220f14010819507560afc80e81070b521a143408b79048e495c8ce826d0162055c0c8819d0f6e3b0c18b90cd20f219720cec5ef04a9064615f82ef027244bc0ce8328820f0eac5bc8247078a0afc92b919d1ef614c4297810703ca055c0e480e321060bac3eb8328820f09b472780b1019a0712068ca85148e09f2008c1370042041c0088245249e0efc5c440118022075c09b8011020e06440108ff1233a08f406841918322041a0ebc35713d90646366837681a32a6c4e3896515ba298c44e8ac115aa047c0684107802227e409b80110322041c01090af24ae02640eb82431f0a3fb438b8f5d0e1a1d7c4b2869b0fe22aa213ec941106a2a4a12ac5f50cb9090e5428bb306e1004609b802100223d6c0c8419d802e0c0a008c0111eda039439b4191804204dc8ce9257230e25940c88243013206745594243826e008492b826d2296077a0ebc9a7123626ec9608834833b4b047284191953e26141f0413794fe075c010919d12ca06441a9819d077e0084122919d15822a6c56682550aa20aec09b8ad883af29fc0108353233a06741df82450022039439b92a305720eac28c84f104d2075c4b28ac1069e154493d419d86a60ffc1218a7f00424edc8ce819d12c9090e53f83ff03220c340108353233a0eac531896515822a6c8f1855120e20aec4b28397138e1afc0a3870b1eba090c13e430d87fe00848ce80f30d3a2b744b28a9b15b20c3408e9267029634a46bb910b20950ffe0108353077a0fe4366929087f303cc56e8a6315822864566830d054a1224765437787fe271a09bc6bf0e1e1d2c08e839700420eac93d927905ae075c56a867304d21574058813724650d4e01083f9048a20fc1a98a6d06ba09841bb44b182ae07221ffca6315ba2b343738ac087f32acc5608a6314fe) (ReplayFast.packedGroup 6 0x6741cd827f0596055471d84f90e76082407484590b66138c2728029081e000c25a843d1cda16146ea8bf11bc61ec402c85e30e1a108415087791f56101459385b50b82361420c8dfb05da088a25ac443246a11ba150d2d7054224b2209c90f05562372150c2a1023e2842150c92d03420e644ea419d802a0b2c0aa82a1033a039c1eac3a724361a1434085d51d3a0a5c32e85ef0b510dee07383c7217e1ddc1498f8d1f1617cc42f42e1874602e47c04271848a0e8c138419d85420b2c0aa801b03390a8648582e105410cfe2de860b0ee61872170c007074e486c165815505a71a1434085d51d3a3f842d442a18af60a6e3698dff0413243c2458906837b18ac0d4418f81b206f20aac155041204ac06e850307360a8419f829b077a0d640c791bd0d0e151c2a5854521ee257a14dc2a105a62c7c19f854b0536250a169c33f0a8e0a6c54a42a1802a05047ad89c905a613340b180151112267c4c082a1029634ba169c01505a60c0c994891f0f621c343ca89bf0f5645b43d0898085a700543a388c08413055409580dd002a0e9c90d868704120b847ab82d3067e25ac73742d384120ecc16942e1802a0e9c90d868704120ecc170833f15de151c7ae875f07aa28e2170c015074e486c343820907660b4c00a83a724361a1c10484cd0af6145c28192db06aa3712104c9ab067e07962a38aac833b15ec369819c831f04541dd8569099a0cfc0a4851b177e2bc419a868b225e4c147e8415582aa0bc409580dd031e271456d850d06522b2a062c459018906767f8823e831f05540c781e502561434003874706f6082406c800701724c843a383bb21b622247e18b7b0d0a0b847699341033a0e0c60882ed0286478445f85dc86f714341bd80d924ae15b4769858107c31ec43868ac712b21eac51b437b800e1434104c3bb16ea1cec76941e582aa04ac06e81e5000e1cec2b682090a3a151c56b8ac70c52122c5c142098a1a0eec1044317a672234a108c9b90c5227220c7c155025603740c781e58282001a0c7c8c11392001c72487470a1a247c2a5858113721ed4314848b0fca3de44bb4155802a0554108818f025603741f0857b12160d4c0f283a70ac24ecc05b8517025211c422a845300421c847f384270c0a111a0aac3e1042204ac06e8353062e05540f2c1071da614341dd856d23e6160406c87bb0ed20f540f28930862f024c1bd831687c3084409583bb06a60ebe55685470a0e2dd406c8aa6842304ac06e89c513560ecc92b821105a50c0e2a58547122d0b4e48f8b65137d084692b89ab074e486c33981550422151c4df415583260e9c90d8561020e02dc9d9901f08e20b8c29e845508a6487c3908fe70792109434b815509ed08462868093116e2bdc8f387610ece04543ca878f0b022d144df418f87c22b6c09583af09be0b4c1f0850d031e0a9c10883bb0ada0c0c4aa418f955e251c2a5818f15450f86169812b075e137c1f08413096a001c283873b15ad12d62918957096a03644a7854923e5148e2a591f301b22b3a25ac9571fd603647ae91f30ebe151c1ea895d111224ca209c12b0a1a0a9c10883bb0ada0c0c4ac43e185a604ac1d784df07c2252c286854b07762dd406c8aa487c304ac169850d154e0ca67f5848b23f10b4e06e812b075e137c16989191386269419489b485a7037409583af09be001c16988890a1a104c1d983e1137a2d9448e43e1854e0f842924413935225148f789a1082625b42c086291f3d0b4e00384b50a462bdc3b3878f0e7614342c2852705a626f2293c48b0a4b24545d489b28a4725e448983990a46389c92b89a28a471c343d884132679137e1418014896b12d4153829f12fd12d64d482a112f1104e4d4848b13410ebe4858093082615ec82142d397522472095ca4302560b4c178c14100290b4e06e812b11ce263c00a874707360bc444480b921b64d045bd82ed05a606d449d8a6514ba277408f83570c02346a178c56d0a1a1d1c178868705a64e9c08a893b0a9616043d8870d25fa2882169c50d1276152c16942f18ada143449d854b0b021ec43868a210f562972169d33914910a6e0a4850d05e108265cc8b7482570374473801505a604ac083898d24ae082414d896b12750a6e4c48b65122108261d3898d243615840c980b7276611c409482e305de0a6c22a8453243e1c840108fe7079218141048225262a272c5be8e9a825714344c1856d02560e9c083921b24ae19cc52683af11424ecc3ea87b1022a0fec25a42d385a600521d7c983149a0ebc2b68f9a875f287452687ab126d07de0788b991945054e132846e8257031452540dd825607dc06e8a43002a3d6c1fc83c102a507de09588e681bb04ac06e8a52825704ac07981f714ea2a0424589ac82574a3426f40fb875e222c09581c121fa03ea26fc1f701ba29ba1fec21721ae2f121a1c34323610dde34888f083ef03740fb837709be0ff400a8959125a14341ab814112ce18a424586011ef21f8c37285610d7a19cc92f44df87fa11ce3a3801487fb0054141894c86ef07dc06e88fb116600540a0857b163e20bc28685170c3e242c07983770d3a241c478890f0c521a447a443ef8c522a9a19dcb1f047d09fe19d827e86ef0f041ac88d723f90cee2b190f7104206ba0fbc37701ba0ff400a856b0a9607dc1a9850d0b021ec43868795155a)) (q (ReplayFast.packedGroup 6 0xab415588c880bf005402f83a30596055412280870af6465404982451eb20e8c90d888904260bb4179851703d1017e00a850d025a15b402f82cb02aa02741aa8133074a2c7c85381151fd22f0c0a18147033e151c90d8a9515a60bbc0ae419fa3e6033c1ea4133813a0d5409683b512d615b41b8900106a639ba04ec12d013a0b2c0aa8133163e429c0f2856d267216043d88795022a0e940c9921b05422a2455686730d020b8c17783c313263dbc17f832b0d2e2ac2099c09d0266152c4a64133825a15b42c087b10e1a0d4c04e8a27129a1eac556412d825a021c853805f05960554460809707aa0394315412d86a6027404389ab123e26044df8631175102760a0805f802a14341658155013a35046de81331bfe1164705805f087a10cc21c8e151be2378432985d927b6364c92580f7197211ec5038aa5055228d202fc2cb02aa04cc08080cf020602745fe8e0b012e095c6a08dbd1bfe2dac14180870af6081c0cf8517094e156c20584a1025a378468484cb00be05dc6e8419f8132382c0428115033e38545d884311a16364c6f88e1f04560f320cfc2390ca64c540cf892a840f0d843cb8dd1046a09248f9820716e9067e2a591fb033d081e1dc89e8813b15ec103809c8493152c5be8922813b027416581550266025c043824902c6441412b40978496038422a80a7012d095e0108101020603942d342498e760276286857b013a081e7ad86d2813b027404381630af6145c3418b5f142e28f41558ada813b15ec36982a10ac204cc16581551eb60a0c043809d1a16427420c8609052e108c0678207049210f421d80f7213611b2124c10301322ec412b854b0a8e24a4124863c84af15b42c08b750f620d941dc870d0346250a103ce49060616044e483e1091637cc5ad8976813b04cc1658155249e0cd41508f5b077e0e6c04382d104ae02741c382c12056460c010842301ca42dc43c409d85960554043813305420b442b0828305a602745de8207050a0b3c4f889d514221c4449642078202421c14b409d85a20b4c2b68423040e020403f809d071a0b7c14280ff01320ba42a58547049200944a942e98b021ec41f0870d004a122c520931712cd0b7e1678a110a8e1112103c4230202040c2238443040e03942d38467068a17f2169ce49137e22841f08977059e42b44e493d509160e341428024840f081c08090b7050a02741c642d185a20b3c98a8a1111421ebc7ae931d12ed0b461478287212e0402167cffb22d20e22150c5990b363f9a14dc5870c65091e8048c52847f058c4064133a4ae04ca0b6cea1185208ec75e41338af60a6c7ad81331216021c0b1850d0af6145c15a8d38826705b4165813302a905b60b680871eb608fc037850d04124aec8048585242e04e40af87b10e1a0c1c150423f810e05b42868209257608fc90b907e82db0e6c0b6921a847f16143c3823e82db3d6c3408685059605541df839b010e0b4496d82ef05be0bb428682d323c20ba40b682cf200608242c287b10e1a08fc7fd8287040e421c123838c85d31434005924110be4954984932d0b021ec4386823f05d20a5c20c85fb216d0c1e209885685d3400c14386e885a74164922824b01862104996831711690b461658155077e2232167d183052e081c42f4289a4fe1ec213fc531236908fe46188cb0f56229a0fdc2350472371a0fccf4b1e52135c6ba41ed83da398457641ed9dbe18e461b41c1852e0a4c2f4885e833b218432f4087810e00520b6c6dd248104d66b684d71e3903a66d8822d1be9021e1658155010e0e9c169921a810f021c0f6819d099a0cea043c1f903da067426682cb02aa0f1c0ca808701d203ac6de823f094e07040e28d430d6a441429b852f1bc2179409a8d090996017c0b68dd080bf0b2c17481bb05da0a146c98da9042a017a0e0c1ed033a13340fc82cb02aa021c073823f094e36f4074801508b2102c6f081c103f6055c09a8d0904fe374417482e5063e388c6c98da9042a0b4213fc2cf1b26010413f41fb86c24ae48858dd117fa004c0bb8d088383065407583c7193e129c07480e704ea07041808b7902ae0a2414280291c3e36a420185e10eda18ec10081fb00c61ba47958df083830d849758164810f021c0f6819d099a0b2c0aa823f002a223c9c9408783f207b40ce84cd059605541e38195197236f411f81c1060e3db41bd824b02ae10446f083371c3603240438c6a86f70a4c14c8327063e342c5e4433788160f1c8338f60860f0d8495c8dd104ff2ff411a8ff683f307b416584b502a907b600a857b0da60b2c0aa819503da07e437e83c704fe156c88285e5026a10540e28537066d09fe0ce84cd0a1a15ec28b82cb02aa07e407581ed0d3a34e45af800309ae379485f8e451e56308c6ce8e051c020c1c4f741f9a1ea07b6165815503f2039c0f641f9859605540f682e124ae0b2c0aa83c7033a13347ad910b11d2493c0fc837b0af6145c2868b5f1bca265c7008cad00ba09fc57582870b3238140f7847f0c92361c1168a0684ff38041e582751b3a308c39f864f1c0507b692b819d099a15ec28b850d041237ca0cec2cb02aa06741cd9185033a1b340ce82cb02aa09fc927801b1cfe3d6c0fc85d715b628f40f68a1684ff09fc003890a84ff09fc48544b587360f1c1f2427f8a1a08246f982cb02aa15e41e381c51cda) (ReplayFast.packedGroup 6 0x19cc06e8155071e0d242b187b10f761d243b483d3017a0dbc0ad92ab01d604540424187869226fc04e8125077104ce1d680150262486c339805f01ba0da430b863f000e03140e885030266416c33f85d5030d074648582bb138902f682e88f0800f02f400a83470262055436a890b000e02f600a80bd0ada05541a4838f243a1d9c3c785a10daa017c0838ad2817b05542b68349071e48743b3878f1f71021604280bc8363416c33f85d50a1a061e8f384c1094e0dac6c38e03067e3812099c01f026624220aac05f002a04c40aa8473003e041c558415585e223ea098c13106e20822098c371121e143499e87b30dca2334428834c820f0d1c0e840dd82aa04c408380dd12761f3c52c4155802a04c48f488e6829b049408e895e8267049415c4131820e04c41e081330a96041c06e834f0a1a2c141f5856720e504ce0c38131020e04cc0aa8015032a0ffc4ac82f1029a259c4b1848b0af238ec99e8fc9019e1ebc22587851615061e0988107251a04c4083813302aa0374165813b030e04740d88ed301e634143dc839b0a1a050c1be41878266041c06e82cb027604c44af895905e204944b380f3030d06c608380dd059604ec86e801f0616257c4ac80f3024a061e3148d0482ab041c06e88b3265a0bc4907890f0e1a1ec41ec8906826704c400a87471eae237448382f1121e03cc15e4131802a041c06e81310266061c0aa81b1071e0d9c3b0870d241e258c4ac81ff04af16c44b341ff876629c20d8c10701ba25344138b0482ab037486e8154830f4cb40c3413382620054083813301f709f407d41338262005408380dd11f60ecc1c78133121623842d882088267041c06e83670ece1e3c3af87510ec20ecc1d680152652147c2908d07171a0b5446e88f1254e0f140994131820e037409881b1241e1c343b087b106ce2ab441385a083633b4c08380dd12be25341d983ff03fd061e4598c7d11f504c600a91e9020e037476b813082ab06c44a6413191f624241d984028257286c3148a08820f041c04e8155132a04ac582891e8257041c04e812b137e0b4412b412b820e095c0aa89950a8e16843d887bb0e1a1da435f8187123e11cc4d54107820e04ac52c81311276152c4b5920f14a61c3417887b107b22992098c10704ae04ac2b6801508e6294c36a818714c21d9c3c785a102622972168c3470029041e083854b077615b40aa8881160a29d2083c2d104ae055400a893f065205044a68107069224d40d289588653259c286832912b107fe1c78e3483a302dc3ea83ad07ea486c704804d23fe450c0ff81d10fbd0b4612b801505a20d1e05b8fa485a3095c23983bb02aa0d1c1688a7b0a8e14245ba80d914e90d1e1dd83ae826302dc09842d1877615b41c7818706921d9c966878f01b2168456342579182239c12b83cd05a2242c003c5b1000d0b461e6834700be00540a083bb116623ec16888ea868f0d1c473433f80760cfa1a3c3bb079a15b40aa801511d605041a78f5711f60d1c5cc92cc84af0f3400a814104ae22cc4b588fa84af00541e6814100be449433983d504ae15b41f04403871e136a1f0c90911f6151c468889087ab39b45e08115057224221e6c8c111ce243c1e68e6d11ba1c7448343cd8a060ca448342b98a8e1d0c24c84fb096504f6086813c82670ae409943b98a8e0e3c2d090010f620dbc3a492aa82633fbc22a92490a22102c43280211c4a04c21dbc50d06ae1964300861925961af4333867c831b0aac1a68601031a195a113c503044d0ec603381608357413c8b781aa87370f048af43878d222a221bdc21f1c550d4e2cc90b4829b06c400a855b0616122c06e90dd02aa25341d0840b223a3e9c6c2814d126906c606e830b21ba06c43a683458ece1e3c57c89588617007c06e90dd12cd067e0798f42803f007c02f801506161d1c5378015003e067c02f89951f6a041c1a3430b85e2007c02f8a6f003e067c02f893f036f25ac4ca419f85e2067c00f805f14dd067e00a801f01ba083402f80e7057615a4266819f190e152c1c987b1036e288c38681a30132096407e846f161e036a07dc31106f2479405b80fa803f0dc4178835321ba007c4a686d5123d007e00a809721ba0b2c28184cd078e039c1068935072a25341a4837b12be0d14205869d06ba250c348830b0762007c7758ead19b2351477d437b8ad216842a3867b218a41ea1a9c2f106a60dc68f4801486a7437400a8353020e24d41ca894d1f6a247a1a9c0150ad225341c781b10e9a22443af851b0a8e1e744af830712860f147d2840b014e02cc83387f2868b3e9420580b320ce12c215dc0e705750cee07188bb21e90cde52983b715110b461cb854b05a10cae1f48da4862f194c70a420da6820b8410643078a0a1352181c3c321b106d61cd81b4841b083495f4257876a095a138c0b104e10ba60cb851882ab0b2c0aa42e3832e395a16fc93b0c5225620fec1fd1b0907660ec82ab1c790226044860908910846108898e85a704043988102851315b4144858085a315a42808f4c859f0aa44ed42578776294a0a6c93f03b224b206bc0d7029a3d3a124c5850427122c4ac42078bee42d20f4cd6f1e6a134479041e5803629f20d8c3b31275067e02f893e82bb025c12b41338a82487a05ec0bd036104b63568dc2813b15b472440939fca3b1c11a8c4c810f))) (q (q (ReplayFast.packedGroup 6 0x19143218ece872b16749ae424d8526093414b4393800e0e3e1df9334862f37fc18b8dbc83d714542c841d58aae001a0e9c1d522e608540e9404183d6413c020810281bb0374639438b8462036a1bfc2311b1243cc6bf437d8786188a1bac45f1f220dc6876818684e32a0408e827086d7190c6dc43698ab22da45d6436782f637020eac1d51cf10d3e1a18956869b183c238434b924e27d44b88a0302aa28121a3c47b1c8607921a2cd8525fe4acc60b43438f960e4c1e7875f0ec23d743869197137a296c7f58ac4810b2b0c49289ff13e6275c042896e857b0af456142b985722ad21a0ce0517f205cc69f433f8a624452187c363061d0ce61ab835513f90ca61aa834a861f051425d42fd87460bf2185c7c71de10c1e26784d11ae50bd669e82f517ed0c1625e930a85eb05ac68142f18d3a000c173c48d142d0b561b082f485a305f469c41d783ae0b440b581791a710b465f9816f17b90b1e0cd8ad0857b29543148ab68577066c56d42b987de294a14fc80121d50a2629990f884fb14cc877427b8aaa49c48e041ff929609ec4b0419b8336259c56b805f02ab047c36d405f82aa272456b805f03fe050c0a5862f1605066e0cd827b80be259c8f381150db62722138ca81024a257202fc90f000e09c4487805f153a259c0a5833d0a0a2b5c34883ad121e4834266869d07962c7c8198a8106ba20048db8d6319b21d4491387ef1df63bc40e886ba80bf055402f8271878a236c4b3405fa2f6126454e83f112ce29948d08a4107220a7c19e8acf0ade017c18342578c522a42127c3871561092677286511e85089e9c18f6284270124081420987264d420ffc39318c106be0a4814b133906ae5978ae502d62cfa0d4c5410a6a11aa0d1c00503b6055e1c5837f04d61d1200dc6f50012345c00d40e785d606aa00dc6f50036002206acdc917ee05dc681401b82ae035400d90f481ab006c8f6852f0e3d006e22d80e701c61b8c37a851701aa006a0abc3c1073e055c0d481af0a5e47b40e288af0639055e26c827b078202bc2cf80b50146055c0ff82c5049e16ac2d18699089d006e3f683c10e8e1bd41cf801b0d3a3cd410480af0b3e028c0ff824f09ea38642cd85a31e92105c7df84291e2e3a5c792845d08f2068a104c1a9035e3f3417341ff87820e7c0c981ff038a043c1c641ff87820e7c297872921ed079623d818c831f38bc10f8c0883170e9c5bc83c50aee06542ab85ab0b46184c34c925f24ae150c3e184a51d86005c1074121874e1b143398513156a2b5c5678f15031e062c2a7811f139215cc5618adb089a04841ba852c831f3c544e4896715b620541df83bd14ca063c54e401183364a5a003c007002107660038a0a83a3001c40c41b7800e4d620d8c00720bd068e0038f66831b001c2484187800e125a0c0c0070929056e003848e82ab001c56e414d80ea019c2214141888e110c28a914a8267023407b9294801b0034005827101e904c62898575238104862b8814909fe2bd457186a9177d046e34884fd238e1fd41a14119918e0d0447641178726430c8cb4107854a0a8c47c40f98b961822075c37921c5037663d825b04ba31b206bcdc517d605cc69840d38ab22db2062c2af1b5502f62aa902e813b01c4722409ba6ea0c140014085876a0e4c0c0405f8f460f4200fd0eb038a0de45d5401b800e49a200ac6cb239d0026486800780be00540038141010a001c06e809d003e006c0f24007810a037400480e7078e001c2a5801500362a041068a2314ea0e641ec87b10f661c3438281a30132143404d8a6f1cfe223407c8143058d026e00d8a81097e29d2004c01b132a14340048007003603740428015041a288c1cc854b0512045408f924914f50026003801b01ba021400a820d14460e6454088630a9629f42818c8705121ec43da87b30236045c08f870d0fca1b940d1809b14ea122c06b80090fba0edc4f3409d8036001c0db8a6e800f001c00d893e810b006c47540539c8a10fa00dc50d017a014c04280dd0036152c907870d0f6216042b393930139006e00380dd123e006c2408962817b014c04280bd0a960e5c08e8288817b037400a820d0ada001c4a18935067220f40a383951eba1be43d7894d0b0a0504109896680a7014c1cb854b010a0374907811d0e1a0a243d885810ad6206c44389b880a70214003801501ba08342b080bd018a25341d0814112ce014c4b18935125a3e9c28881d880a7021400380bd018a253400a814112ce03741068935099a034c48f80530491034e06e80070af6039c187899121bd014e3d986e50e0a1ed43f287af1eba001c062894d069e00540a0896701ba083449a8825165616541138053024204644ac848b01a61b8436c818d1091031600380dd002a083449a8395069203144b18959110e247c1f6848b04ad0316003834901ba00541068935003e259c156834507ad02f600380dd010a0054106893512be053405e894d0282259c33d8921125902f60038349029a257c33d83ff0771021604280c5010a02f447d854b1ee223c205ec085017a03169c882f1041102f647d90dd1216480c4b588c0810b22cc003c371000e017c475400780be037400a813106d2185c1d6921b0c7e03140d880150266017c08383ad243619cc00381550a1a061c04289091dae1682042c01500be04cc08383ad2436) (ReplayFast.packedGroup 6 0xc1c6b884d71e8d026e04d91568423353c6a984d31d8107ae6b48f2309a63c9a070c0e1121d07562418542839708cc69d41858cba05fe090890e82b3164c019413f8bf601dc2ba8428825b1cc40b3411d9b0a30f41158ea281c3241c31488e6818b0a8c1578a5a814b019c87e87ff02c1014e036881e801b014c006824504c1003600380530a2a001c8d280f3014a014c287811d001a0754817833f024210ec2be8609083217ac26388591c8e42248a78687065e051479f82f0814b001c02986cf03d5014e00681d5000e0eac0298f150d9e4cdc38a83e7266a47141f4853707020e0c1de826902c601fc27881cb0225014e00381d5075604b42c6853b0aea014c05282450376047400391a503aa04842be8609083217ac181800306520bc4062824e814b014c003812d03aa16342ba902f023a003403c91a5024215f421a86090bd6000c0528db90efa285c15282af149d029605280e080a7001c8d2800d02fe3e2c279812d03aa16342ba91a11a1604fc9308052827f001c0ea858d0aea04fa096c11d000e00348d283ab0a2601fc21e8737025904ce7818ef50c963a9a096c1211eca03cc0018245037604cc0968dc710560ca2096c653025904ce6da86ad1b5504861f78365077104760bf8007001a46848d28ac3023a123435b8211024206141c680f303be3a6409982b9033605643dc4185800e4694006817f023a084409091a100f20612090c1d5000e0f2c36783e7266a048410ec3bd06bd0846006811d000e01e48d091a503aa40bc2c685910aea1b3c10891a115ae0d2c2858cfe8423391c0ff8ad70a1634e4829844e823b04740bfc00d000e2cec21c911c823b07541d58007234a46840068ac304221b3c36480070a1e07fc2a8807903aa19cc3438a81023a45dc1cb8515205e4c9c38787050e9605fc16b844f06de14a2108c1eb000d0616289844b15ae0d2c184870f0e0a46ea09fc007234246940ea8591067e1b3c263813f0422142c67f834b023e0614496421195ae28440c2c601055e36d209fcaad0a1633fc08f894c81c30ae43dc8211260e1c64382850506aa0612058c6510c963c1a042c79908da05bc0bc8be2801b00340ea848b089215f400391a5010a17b4304408589161104006c10111b2003404280e501c2001c1c7838d004e0ba4058835d0736125a058c08501ca038401382e9001a04fc39b800707560e3c122838d091644740ea887110f20a4405882e302c60d8416a82ed05f102c604282e901620384122838d0916447400391a50756166c2d1883b04d6185424a81630c120fb2006c13f01620214072873701c209141c6848b223a001c8d081d5075604ec0068879004e004c97a854310761254135413f800e0eac0ea85890d8d02c628a8006810b001c28a8084814b08440a487b8810b07541d586c903aa122c0588085014a03d403884430afa1bec4e98007234a043409b91a1266a087409f86890cd619bc19984a0843b110c8d08513027241e40018ec30576093c1fc82a710ad021604280a5814a040a042c0b1021a04dc00389d301ea1bec028807116260f24246848b088612443408007234a07542be8385091644741288609213e144c2d1832f094a115c89185430b120874042848e86972b5c08f81fe810b001c8d091a5069602142448a1a8923001c0ea848b088615f48d291ff0c11123e6ea8bf10e9e3612086c01d002e03d2058c48b223a001c0ea83ab032a3c542bb80df01c6040c27880b11022123c2488381037e043436444a186ba125e34984ba821b07541d5826b0b9e12542a1866d021a1a24176c2ed065212ea24ac53d08ae044c17991428923065400392a3021e2c0a247c38319363dd2245c48b091a12f4248448b89160f9c247810087cf001c36783e6891f123c248c10303aa0eac05c8896891f495c003848b03aa40bc1d5927d091e143c0b38145063a035a247c0b11f8e04da245c48b091b07547bd448b83aa0eac24584bd2366225c081448b83aa0eac08180b9112e1206343836308e72834003446d9a3a33bc0b98bda87d711b41f58ea288db194c3248ef888d718041ab8f04843b08740e9445b9866086473a421da2460872227c9a902922aba15dc2bb049d112e1ab844a858f0b1c555444d942a066c4fd43658ca641ba184cac303fe154458481a113522abc1b2830888970d544fd43ff83be2b0c1ff84459b6e37dc20ac6531c190ffe20183fe882336dc6dc86431b6104765408271023a143c0ff44038c9a193c6d843ff9bb236d46fa83f58ca24d9a1f8cdc1194a370c0d88daa87df36d434a8df487db138c22143eb8c8e3aaa1f0c64b0ca63c0a1ecc1d50aae00221ebc15b03b21e340008a2887ab10ec257841687a7196c722844687a30ddc48543cf9c8a3f8421443cd98ea0f34637825b19050f3612c825d1cb90ca61ab8328877336c43238db8876f11ec6f5436999460da469743b3914a0d6c5f54119823223221d7c149028e27aa0afcc971ab635840d88d5c80b70c7c039907d00b60ebc83a924c80b70ebc18f815f00b615d42bc80070f51057e18f80730222057c1d7849f1fba16645098fa920ea05a488985b300d2025c20b41bd803a0e9430f92f903790ebe85f9075088e0c7c87e8a1302c649dc1c6d17b000d025604a838c8743001c004439b8a26058a0d7c1af15b50e6670c82498492)) (q (ReplayFast.packedGroup 6 0x367c1d044df91b60e8226dcef70741136644d83a089ab3ae41d044cba6e20e82263d181074113169a783a0897f4cd41d044bd962e0e8225dcb13074112e68d283a0896b2f841d044b3a1d60e82258ce11074112be82a83a08943143c1d044978b260e820e3c1c70741125681783a0892341141d0448fa0920e82246c575074111962c483a087ff14541d043e58aa60e821eac6cb07410ece2bb83a0875b1b441d043ab8d9e0e821cfc59107410e6e2c783a0871f16341d043798b160e821bbc55907410dce2aa83a086db10cc04e8100869b0e842fa8555069a073a05dc3a10cd202ea1b4cdb7080636d21adc29701723eec1b683c320f90cf66be8dad17d23a346ca40c788f2177c0634337874215542f485870c6d0cce1d085550bd20a6a188c3a1020610f421d827a85f34e841d040b59ad635bc6ab81b11939027e48188dd016a0aa404f88ac85a30e8402287310212029428780330ab20332164c46f07fd04f62a184b902790a968d583a0852323ac36a88fa84ef371469884d11b8109a60358e44826b04d4329890e84c3144c1d0421182c61a7410842139216058c34e830a84230ddc15a8d62828305041d041fb9b9e0e820f4c38f0741075608180b91761074e605821f1c6106f62248b150f3506b623c847b1d563ebc661418d852203fa0becc0d042a3082097c45d08c231fa094ce690432309a08cc043042503ee282890a81df01e406b817105a1031e0c6841e8177128c75f408791ba021c48740b59186027c45340af80c60cca055c6cb05d24114331843720cd02561e284d905922c0c06f81510989006e04a81d480132e641d540078036001c004401f84c20842004c0090037007c0578f570aee158c22c801b03260e6c1d6879317c222940d680ab0e4e1cac05d861f163e06f48178361016a11a42338b150a26129433682f6816b233c19e80c721d601c42219119065235f475485bf0169031e2d9832905f102ee00f8563205e0eb405781ad0f262f84055872b017643ac0f480ee8177145481b40b59cce38a474f89e5184902be05b831101f647940818379166600fc393401f874202bc0698129025e007c3ed8801053e0294080401f815e034c0948d19074a2f8400d839b016a007c2cb8d91015202ec87580cf23b6031c6d58be902e20da2063c0c717d6365c10f88cc8177165c1cd801b0e6201cc05d80c7194a365c13b88c5043e2faa063c8c7023102ee00d83291b55007e05a839b015e034c0978d19074a2f842ac801b032602ec00f80c720ae36ac5f4809102fa49aa05ac0af1a32074a057c0af00360d8c1cf8daa815f3e6400d82a5015e002405a88c9241a02ec2cb88c5054e469448740bb919e1a8475c40b58132006c1158235016a02ec24640b5846a08ac451835b03f62c746bf40af854a01e47cc801b016a0e34057904f000e228c1ad833713fa0e347cc80b504d20a9403c80af000e228c827801b06b60cdc16b8a1a854b3e641d98007016a413c057838d0036156445183e506b62fac19b82a506e50ece00d800907360f541d48d490766231c1b943d58012006c1ea43e597fe071c875876f03590f566dd88ce873f006c0a2401f8ab215dc00f439b8736019c7c1912b0ff10e6e2bb90eb038a01941bc913285f31a7414ec3d11d59087683588fa820f041c157890e83a7006c1b04147805e08ac03e40e59bf2191420840a396262ac48f48abf014615645908a3d15960ab42448db08147039456d85591642028c0a3869d15621b441c98ae702c635646bc8a3d14c20a741734147843a03940e940a38ab208745b687fb014604a4232812f01ca2b6c0a1829f028e074e7ad8ab0828f051c70886d105d60084080806f03a60e6a0a3c9a5028e2a0a10ec0e515b62ac470886d1073e08741f240e581ca2b6a16cc5c907a9039607282d713890396072810105b229f403f846485b30f2c16586cb05b103960728a7d1dfa033c3af8f5d16fe159c17c40e58ab22c8451e846501ca298443d8aca891b0d8c956434f88fa11e465441a5834a0d3c55241a5868624d448e81a51271122e78d84611e2511962ac846486cf33ec1b38de4812b02542a144839b0a4c7c01d8c48831306240b34397872e2b6a236cb952216032a096c0f70259112e2978531206213b2086c10d103d034622a80d087df08f408043ed86f242521f5c47908f6335a1dcc651036d0d7e2ef84790c960d7a0f4c5151c1104d60f4813509a6133c6b343ab87560ee426984d719b90ee656f8c988757337c67284d119390e6e1d7897284973dfc6e686af1c0d030e125824501850e5e3488a9c870b017423d818d08390e0e0468fdf1c6603ba1afc41f06be1dea1b2c47907ad0636807818c86bf1d6c0c0435d8a0a36ca185c77506163bb426b8f0086171344185434b9776023c2384349962a441a19ec6f122f22e3c2214337a25245e482843339fb6107a075c0eb1f75097e770825f18f10c9644187a6820f232408388de86133af474482151cb508ce7438eb3042a39520f5c23303d504ce1f58132837b005c0de418b83160e820dbc031036d03e62f780f8860f4c6c19b42f9a08a001a176c3d90c590ba68d1800685c73c5400342d7864a001a16ac3d924bd0a961a4833d13bd04de09b810d027109ae7518ea90c9a3a9a134c2af055a0a9c4e542619aa613442678d568467) (ReplayFast.packedGroup 6 0x64c553827707aa136c4dc801512b20cbc563815504c22b2a13bc90707aa09dc27b8377233a144c55389b9146e0b34051427792b22a9c1aa8ab7097228dc4098b0714b209dc1c68906865f0f541cf4277876a26e2125c5d90442180c3e2863b164a41dc13a830109c1035e125832f093e035c8268383099a09da1c1c33f1b86242c1ee848d006613bc31f8377085e10d441484b080cb01941c1424b865e127c06b807f067e092c246803309de144421a8535084610bc8268dab1b8636fc6e3813b0ca612c407b85db194a45446a28d9684971414197839f209a035c1f280031b8636ac28583e11e1a092c56890ab01610f961cf832f01ae34c4269827707c9134e6e18dab086a3704030835f1b96196c7b243e59b8636ac6e3865305d2142c568432f81ae14e403f839f094241346988dab1b860cbc1f08fb71b8201841af8dcb0cb6440c3d643e18c7e000c786824b0876453c6df8dc90a9235fa197c0d707ca14e42508dc31b5634c403f849509a613c46e0843504d242fc1f0832f035d13c6030835f1b963e2c8018f0c89a7370c7db8dc100c20d7c7b28dca84ef34c413b84d3086a10bc2784539894203ea278cb930005127e2728539171a13941d981311a62127c27f84f0893f142c56943ef90b620d21d0c35705cd0c1621e84e485fb39ec750821f1875072625d8fd505aa0d8a0aecfd505a9050624f82f881a7196c685404984c2057402481410b9a103406987310201034e0b180d305fa032c9898fce82bb01240ca83b30202023403687311002121c088846901960c14727414187e60ffc20b83a108ca0fbc0ae8197022211a203ac10307e601d429e814080eb0fcc03a81c9090e007429e854d801a032a29ec0b903dd149e1d6866289e305244df44d988f211fc66944b198b6371c6e183751b7d126613090be85bb0b7409d426d84da447c58e42df85be000a244c10100e20f3a1fbc39700050f7648189070912243a1cdd01100450d4e24c811f0d36153c9c242df900a34ba097c12f1c310ac61d985ac8147028c4854151878a05440e242718782058a0f1c2df12cd069e5938fa303c5037606e88dc83070ecc1cd413d81e63d941be41278f7a16ea092c9f7029225b2072c46f0a4d004629e802f087a004425d8363028a09ac32786511de90046017843d0a8e0ffc27c8261005e01e425d8010813b0e4c1de837308de447460c858720ce169c26c834b0a820b141ee401186c605141638011013a15342a78ac323d207fa008c2c7000e00440ff409d95020b1c092809d155e113c0c190e527790276540812500823fa4051801112c1017e11581468083017c4e1402f87fe040c09e81a702060264258853d04c20ffc0178a8123ce09c407280411a2606dc04e404184e208d411584bb001a0d8c0208d0c81cb24ac507812714290276688842b086e49f46d78d15056235f2017c53d005e15441b181450ca236aa017c1a702060404046853d05c600bc32887bf0726274a017c1a7020212c429e826101ca02747d78d0b088649f46fa8d850c7a193c01741a7896214f41ff81a709e21554263810102060d4c61580e517b6154c7d783f7250e18f21a9c6510822342c1a9455586c605145f88651184913c68f3827117ad069e08183ff027b04ec0d380b7027a13c22a9c64f0ca231321a9cbd9185630bc326827083e70404081813b233a02dc8f581f306a60502017c5bf005e04041308411013a36bc02c807d0dde3eac7e28ff90c3610141b484371b5912c625884370a8f0f543314147805e4d5c39181468963151c31f853d0aa606dc2aa84b1028a36fa2aac4bb06c5154e25d855186c605146e145478976151a2a5c21917ca152622e852a8a8f0d8c0a28bea81ab10c406a454587260fba29ec4bb06c605146e4446d80b20d7a06acde908da075406a45379762492a06ac0d508b21bbc7d58537086e376c5938d8a81ab0164016811501a911b66f48059005a045423680d580fa36dc17a80d5043e41d46d0446d8a6e098402c81150dda18ec08181011b6e0bd406a8df720ea0d7c6d08e17043e2c94533907704ea0c0411e83b3037e2a5c1bb837908da14ee94983608a6f045412143cd84da0f3446e424d8786093224fc49f25e9130692b8362859f29441678a1e83270ffc1cf413d8982450c09d873507b2473c0c98465241a115c09e44dd8a8613740888533814a20041d8403f9c8e28b401f8151878a054441645318f361f4460d8c0c89db12341c7833f087e125c7c984ec84332fb46cc82191b0114be19e8dad08ba36da296ce73043230c2295c1870a5343b459341d383a608ac10a8c1c8a4f09b40ef8841145d14962e481588a470dcc0cc8f7c837b233c0de4521801a0e9c91443a19f5a0e82051c0a30741025604a83a0815702ac1d0434986920e8228fcebf0741147671c83a08a372c6c1d045199a920e8209fc13f074104c609883a0814b02941d045178dee0e8228acf150741144e8e283a08a23224c1d0429f853e0e8213dc27b074105660ac83a08a1f21a41d0428985120e8219fc33f074109f613e83a08a1b1b5c1d040d381a60e8205ec0bd0741005600a83a08a131c541d045078b2e0e82281cdbb0741140644a83a089fb228c1d044fb90e60e8227bc8a9074113d65fd83a089e720441d044f190760e82272d1c1074100ce01983a089c7)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4487806b016601a402180d1016e08f42828c23214a026a05bc043026201a403580b3087e102c48780d1018a11cc05f84ff016e284c1ab8cd51dfe3bb40e88ef281a3297c1518473155d031603f843f081a05a406290a5041607ac116823701b60c2c58a9135062602e4458827f0225031605b843e817f031455540b78a0a21f49b58b1480d301a4053c0b30242010c079406980d2243a041cccd198a33241b28cc680d304c421c80b3008601ac04190a5219a01a45ff80b9024202dc48280a71b6902de8528ffb16ba4afc8b482cf1eb62e7a05acdb501d2029e65181d11b5d020e09884390166010c035806917fe020c079801102423d6c1cb81af02c602d2041c043087201a405380b900fe001404080b300d60dcc008858706960bb415083a701e645a443885fd07920c641bf406981a23e82033c6050c0e0832021c0bf008602cc20685d50cb9010e0338097071a07a405f804300d602cc21c840b081a00840348131027e04840418335016e03fc0a68ffb00b6026c051815e816f019c05f8439027e0cd4098808300d602cc034812108160e340f48bff016e0a5c02d809b02bf2b4c55783ef12c104fe09880bf087209f403380b3027d05361c18135051617f209fc37308e22ffc05c8b150715020e03380bf0166020c09ecffb0177003458a408380d202fc20685f91d3a073a034c06700fe001404b8021017e103421c804300d602cc1b980bb00d204f41e182c5026a020c2f881cf05fe114c2388bff07da036c19390d5045a08a406b8efe810702fc033809700420f0c09a806b008610e4206807f000a02ec20580b31ff63ebc1a680db016e020c18f8854827b02fc0338097004201fc91f80b31ff62c5409a80b9031902ee25180bb1f120be2034c067012e008405f838d016601a40b183c3026a35f409e831f046104f605f8067012e00841c6806902c60f0c09f8135a4fa2f3c58a4069817e10e40348bff09c501a603380bf087201ac034801f014602cc22c813d051a04d493e82e1162904f605f843900d6007c033807f000a025c010840b016611640418293048a2c5409acd7d176a32ec1c28309043639aa041d23f050e0b14196833f05ba43a2034c0bf081a019c03f8005012e008405983730be21a8c0e783c3058a114c238901517fe02e41f68b1521aa08c46be4067817e010c03580b300d2020c90b8439081a0a5c03385d50262242c09a813d003d04d614b890b026a04f612686a2826b04d40f540bf817e039e5ff846e817f053409e80bf01ce104c1df8245073a46248958f80827b0eb40ce40e7829a01ac059843f04c202fc93b84bd07620efc1b9846f121600f4895806915fe462480383ed018613ec26383df027a039c24d84e901b5053605f806b016610fc130845908de00f45ff912b09aa01a414b814d02be43341be415f86c20ca40a98ea71d3e3a846618ea304d611ec1eb415392160ad40af40bf872601ac059843f04c202fc0a9869d0347093c0014153817e01ac059843f06520d84130838d02c6054c6d58d31055e06ba0a9c3d5033902fe03580b3087e02fc88e8011054245a205fc0b3017e3fea09fc0b31ff502fe055846f17fe08141b9829b078601ac059843f0532217c1508010816710ec8338304815b1754199409d921e0f441cc406b80d60274216846e813b01ac04e840d016617ec05640b386e6073c2298470815b027421781531af50276237806b82a6116405680bf0c7e01ac217843317fe139409880db027e30b42958233043608b4734406b81660274056806b02a6068c13090bf0f36237415488fa834702cc05f809d015a01ac224840d0cba175437881bc816702fc0568373014e02cc0d1844908ce06ec24441a3817e02b4130836d0cb902fe056815303ce02fc13081a2817f054c05681e706e611244e68467017e029c0dd81a3a17e0e2205fc0ad02a6079c05f81a283cf10cc272813f1ff5027604e842f0866079a04ec0ad0a4e054c133842b04c242fc112818f0346040403882070a6202741cb4267815a054c272813f1af508361b989e0817f04fc27240ad886210b40f3406b815a01ac21881e680d702e405f806b2255079e83384e4817f02b40a9844904c2079a056c42f02a610b41b980bf015a119c0dd81e7a17e35ea0ddc48d084a3e1a0a9c15304f610bc3b2838882a709ec10681530b32108c213913508de30645b98047109a11540f881ef004e0b6c43a811302ff0c6c138836082a709ec106837308de419c60c82670a820e3c2198261085242d40bf90bf03ce054c80381ba83cf11bc13381e682ff0dcc13d820d0782073c2379067071e098485a84290866099c0bf81e7a57e0bac08082a5260505fe23783c10172079c1b185270c6e05fa1e0c3730b0d09ee1b985ed085a172c4f0420d87820f841a480b9041a422c217827a869309f41a4420d841a0f861f0806b256d0f861e084490eca2f121e0c43304c242fc5e24383839e2e040f74345973228aa0d1c90f031f0d143cd8c1b0ca6063a002c197000a169c0d1437784c2111a05ac0b51ae509de69781731b65095e4c888ea8327167492841558f721a441cb82571491021e7b68086829f0f540aa8193158e09dc53a8d8f15220b3456593831a820f0452c8a09029e26e2166c261065d09de165815507aa3dcc25f815483270ffc197415587aa) (ReplayFast.packedGroup 6 0x2400b800500d6111c220840f0b92010420c804300160d8415f8283066a18248129081017a07ec8d98b151afa301c22d809d016a2ce404b8669012902760048005008201ac84084470882172420c91b3162a35f422d863d0c8614b204ac50502bd021e020890f002e23ec157800900d607ec4848907000a42042858ebb1daa11e4762404386c62c748944041800a0cba00bc00507560e7a002c00900d6010c22180090086005c00283ab03d9005e002851b1629001602180090712005c005836306c20984020890b00d60c7c190800505be021c0834005800a080c0838b4c802f010c00480951af6010c32e809500821034130804307fe17541a687e7002e1294331815708ca11a204ac09500821034130804307fe002458a809d014617541a687e70182005c03992610cc6129423281ab08d1028e021865c813b010c32e8043001217540788344812b0ecc004804300d642dc1ff809500160d841e284f3038a406c2914095881a0024021806b216e010c00483730cba175404a8bc506c213f486884f2812b3ebc2fa9017096501060558009008601ac85b809500160d84020806787660542020c09500160d8c141833504c20fec02183ff09f2002404e81030202026405c8b1500ce0b1c0ff844f06a601041da8a3b0552045a04ec09500160d8c0218009013a46cc58a409d820601245ee81cb1a5502561308043001246cc0808b1520a200441ac869d07ee019e0c78faf0241010e033804280d3301410a8c148087010c0058363086e0a8420c80688087098405181b50d3a342c04e8261014606d434e8437012a002422c8101175e029c0218396814f029c3e8817c814f35f473b8c351d1a3ad2021c0090c7a010c028852d1c81028e00880a3012a243c12b88dc81470ffc04a85ff09f23d5c09d88ab2675025604a85cb00ce10dc30480f92006028c23782610bd64a1c5d88249017201a40da83d080cf10dc03340a3886e11bc5d880b9121d02562e58b6304c210dc033846f01f242749438bb11c32099405c83d1096e01a2021c06b0012110c03386430ca2002468580428107342c6dc406980d6002422181a901060254083911d0a6e01a431e409586e6161c237806b0012110c0d48083066e002c1b182cb06c20cd40fd8459012a35f409481a704a20d2c96d83a7082236e415c8b790349025693990db1761020e0058361001201ac1b1845908de0f0c15f8f6b08862ec431e833d00d308640e980510772152a028c65103a5010e22d8d7c8017020c021800900d61164005806900a2081410180050126106407c840d0c1a029c6be822f00f60252034c00900d6116403485f50406001404980691f5e420407c84370c1a028c053c22b046a36141dc8e4a814735f45e8822f1d463a8474f852903c9024e221915320a101461e18bc522520c0c14a85cb0bd6217a005c009001603cc041806b08b201441ab82fd00b20252028c23505fa029c051400b81e6010c004806b03f6116404984191632005c0058051015a051404a85c9020e004422040959d42025475140ad857e0bec96f83a50271024e0798083001201ac22c844320a20294081810702da016448781330476024c0638eda814b2c5405c818481070d5c004806b03f6116461e8c3b0106310c2ef8479184a192c0ad8aa50f163ff40cd841a810730ec61e9081184a01a47d78bd308f601740d88c3f086e03e46208c391806194401d849280d32f148aa912880870ca4004806b03f601a405280831d56309475080431d45020e0418c3b05fa08e41158eef01f23932052c00900d607ec84080a5200610dc00887d50b8e172c81c82f705f62f548949261051e4902052c00900d6110c8288bc5081a2c5405c834c8107020c05180a7014a0ddc0998ac903362a92053c22306be01ec0318c12814b03e47eb811d00a20d7a051cc43047208ac10f8f031ca603e474040838106310c77c8239043e0fac7818baf1d01020e23c84d9187a088c11c8baf1de901a6194800900d2020c48782af11da028c47a800900d607ec47b890f21020984485856f0296046a051c1330162088c07c811c810700240358459184a3a847518059010602560638eaa81073a8c0358ea10012309422c908104c2020c21b80ad1d3e16d42e58b9f006210148948ead0eda06b42f18ffd1661020e61280591d462f1475381ad04d60762034c329001201ac0838c251d423a8c0218eab207246b48018bc48087016422c80c680130dcc004806924ee010c7e08033014a12ca034c0090766010c1b9849504c2020421e843900d200741378b8f010602541b080e7097902561b9849504c20204034810f076600fc21c843d08de2ffc05c81c724a60ff2041c4c509660d845ff800d2496085a034c533053d007e2808373092a025421e8439171e0d8488e8217078245a42cc903e8013007c05580430262007c0348fc1121649dc1d8806b010610e400490cd0cb9020e00f8043026201a47e08527121649dc1d8863f00d611645cc821d198e325426b8ccb199e433404140698876019a00fc0a7026201ac05980690086243c05b801f047a028a05ac1e305720d441a140a381fe02e41a480b501b5007e0358043026201a4059843f0816243c05b813d03ea429400f80a312c22b4456489c314be153c08f8feb0776036438b871b0e1a1ce414081a0816f)) (q (ReplayFast.packedGroup 6 0x1ac10a85c5007642e2029c0290102014c6c285cb001a07ba029c08b0052013c01180530646445a029c04f0052022c0118505087602046f180531d623b3c41884ad0956129c68982731d99014e6f1808b00c6179c210877f0e66013c00d821500a64184180833f1a160be41738f428047378c03185e70a0a10843bf87330876023c28588311d62359410a8022811f14146f1850b00c6179c21087791f5610ec0478a331e21023e03185e708421de47d5843b213a16d488b830100a608549b68eb0811702146cd4089867e0be2042c04f0bde0722029c5e720d1013e00c8bf1005f0f54028401b80322fc400d802f009e014c130869d05ce3bec6b78361075e131424d897280a700bc029804f84c21a741d08002805f0144232843d0102006c1308151009e00bc69b8db11bea08dc1aa8124809f09841ff801b00a202042328151005e013c029cdc3087a03a46fa89051b0a43541f49004809f00341ea844d007f275469b8db1055a0492017cf5b0021006e00d8dc3003600bc040826100a214cc0878465007e0f9c2908144805f0b4c411401b84c200640158de3003610f483a817f005e013c31e402f84c205fc21e802b005e013e0818049814a4a1a017c26102fe10f483a8c1700c610dc6248c2b1b0a120c08181010e622f6c016872d20ee41841808c4f01a6025a016c5c51f563f1442384068037378c00d8d8504c200a4028808108721194016816306020c7c5da850906c636c46ea8d9b1bea0b2c01d812720ed00b603382e306c100a600c8bf08037098400c802b02fe00a4081805100fe020421c853308ca0de418a846f02220044172801a805309840bf8028805706640cb802115e500a60089273008e21d45c381ef0b36023c1c6908f200a37d200ccde300f2024c01480190202040c015802d088601d40ca81bf005e012443a8b14805b01e4080806d0206098483a802d008e446494381db10ea0f6c896402d80f2040c0808d9b0bce07340368099019e016498f863d00fa022437786ed060218ec7fe8165164a108420f81050ade1b64228824101161e24242862116a500ae0428d368033021469b809300b601e422384410052378c00c802b0c7a4c7c2e48361075a420484e811902b20b9c6fc8ecf09523a42015c5c9009e125c24a803302c5006602d807906020c6c1918019012a4c7c015802d226e2f3459b80a524f90066191831b00b6172431e927d009e44dc00c8b15013a14fc08880a5170e014c07e409d8a2e2f2c0028416805300a41cf409581123a2c15b8e908053024c0428de3012a027403c8103020234dc0df8d9b012e0c040338029008e18f40444097844e0d8204ac095086e024c0428de312f6027405183610602029c6b28d4d012e00c404440a786c20c041b1843700f20c6c74980a7011218f410f8b910149022602c8088814f4c7c0188ba7014b21d45d840a384c201e42a28d36813b0214049809520ea350a04bcd51043e353204ac261012602146f1805900f2110c04a8d431da23cec0b1807504720c0418f8c891d2600ac0444095876613dc26d81010206046406f81510a76032a03ac02f04c201242e880748127021469b80790202040c398881c810b19040428db081131bcc83b408580f202241158d8522b602141ff8261011208ac6c2807902d6024a042c089045636140a18079010902260a18079011200a498f802d012a021622391370109025603c826107fe024e67e82eb03e502260b980891be502467fe863b0bce43fa044c16b1bc633f402c807d0dde3f1400882cb05de0bac6c285bb03c217142e18f39086e3c3a01ec3ff020200f400e80ff01220664028846506f2150c25285a50b560bb4008403d81fe040401e854c810f16fc12d82b30e82077203dc3b516c901ce275908c80d71cb43bc820108423a2c2678e9080a301441cf4069829e01cc56440519bfe01ec21c843d00d603dc70a80511d6e06c466d405180f610f4043806b01ee0b4470a85d9011201a46688c930ca600e40284089887a01ec03580f71c2a117465c81b11dc501ae21c843d00d5021e21c843d010e03dc6ff806b85123e8433183171586022422f806b1e310226640845d191d021e6a1807b087210f40438dff012602246738cd1198233ac66d85d90ca608842dc839b0c05024e030808919ce33446608cdb0ca60d7c2dc824b19d1022670a81b11b79021e21e826100f6350c2598433011243540434089997237fc23d814f0112052418b8ac88113053c4b8846b136d021e6a1808703f2135c7a28ee9036233aa043c087062e2b6a043c63f1bfe38540e88cb880f710cc6f84073940a0abc551406b88de2b0c245837508c63d02034c05d068d01461b88ff48087139c7db404188060da43288df4802f0a3c37d4009800a064c2d2859d0016002400b8765081e2c5493e80410c6a083c052806f01fa0612020c44704c2001416183a30b5616942ce804108ee024c330886700e601bc194869d051a0d6c0a9829c80830d848918321217614fc3384017888612640444009800a064c828836300120012005c00503262f141b180098b5616941764005810e0014004806b088e0754043800b0012001403584470882172402084190c12174c84084590c7a301c02180510a0a061c3c58ffd0842005c03d8063183d010e034822b06f5005e23c841a8017) (ReplayFast.packedGroup 6 0x2400e842b00ea3f4c5f78bdd17be2f9c1c48b3501221f1201bc0330b6e00040188011087210cc01b8dd30a920dd422e8d8318be061c07b878d1f561014200812319f60bcc1758ded0d660fc201bc01100a210cc21c8033000200c4130803701ee0f5416440378bb206c42db8ca70a92117406d81870f1a1e447d587c9080a10043018123046e324417583f080670004018802d1bee2fdc70684390866376c6f483750362319407b8cb080630104222402d800201e4017842b003200b4020841506d100b603c801d000201e40808103011a0034004801707120984178401d80020404081808d001a002400b838900220ffc1308547005900260818001001a00bc03a842b02320404046801107fe0984090865d00621bec037828b050a220c243801d1eb6113409a80091eb2032a00ec261003900c600c800d07122f7c01681af1a6a34bc1af8d3e805f0404000801107fe0984221926306da0f3c85f8fb702420e240018397005b3d6c2264001887a10c421b8019005a0004018802f1b6e385c2368de8806300646e98dad08da3772017c3b906d606da000c01917ee2fbc5f68be900522fe4321835f0b7a11e40ad80010e4900b621e8101020602342188019086e003400b802d005e2fdc5f78bed17ce2fa42de8651030e14ac3c6878b17ca3eac31d84050802048c5eb8731226e2f740d98bea805f10f40808103011a003400b802d0862006421b8261005e00c46e98dad1b320164328821f030e1e2c31d809120ee1f3469940318202040c046800d002e0ee40db852f0c7e4552017c43d0206040421b8431005d00b62188019087a040c080843700220984014802d005f376c6db8da11bd20354018821f00c6340c03e87310dda024469e402d803211746e98dad1b32016410f81471b02011c0168dbf02e205dc699831d19f100b65a89137014a33e40bf816b1a6500a65fb845d17d9008e1c083c32291008632586511c2d007e5fe8dbd1bc20ee470d400d801a00840338131071a143434e801f07960b5c07983f900060aec0aa82a71b71007e00681310042019c34e84db071a007c07983ad0345007e00684db0756008c00681310042019c34e838d0572093c31f801f0202038c105832906c23ab462292dd1d05007e1c6801f13f9008e00681310042019c34e82e3049e0ca41b08f08804302040c8401d872e1a74001400d87b20032007c101025a040a006c49500220034007801d000e00842a68102804300340078067003a12540198007086610f421c80190042115c307869f007a197409080f7072e04bc5614021800e00840078067058214341d98195098a0d842a192f50a41008624a800f0766065426e400d83060f54019802300521254003838d0a1a003401e80df10021fac01085a30316040c85a910b060e02642ed801905ea215c3288ac3156a07fc5438e50805300cc28683b3032a0b542a186810949008e2628f5b0676059200dc0f31f1a0f0c0e0400b8202002c00d844103f6111c20782d90311002e0168023047a0e4c00d814f00b6002c504401b820200a4220801b02ce110422385c9004600b41f9849700da0584088802900363cdc24084c8805b0224014c447088217240a7909c8047110428680bd02323cda00dc04d063a12342888140803300fc00d8de3067e00a40a1851f003210fc035817509a2035c0b78cfd006e36140748a048033006c6f98de3005201840a1803f003600640ba84d101ae05bc5f88cfd083a00bc21d91370ef237546c28fab0046171401d84071b3612ac9918dfa805300a469b803f003600646f1805b00a6312c7628e8b010200bc2f3808501163cd40168f2d044202bc3488a04805b014c00d80191896020401780850a66042468e803f1bc6016c74580630bce107c3bf87330ef23eac762802b087605fc7858039009203dc0348d85042a00b2034cf0b07d23ccc1f1840880933b1407f8ce10092488c24e40538036016c1cf803f003200ac6f18bf11b62366c040802f010a022c00184cf00a603fc0348a0507b6241410a80491b09014e6f18053003600645f88081005e022c00184cf010a016c08a833f007e03dc502890508760c4428e8dd5095a077c55c408ba17a021619f803305f2112c88b84ec80a70064029810102061cc45ed4053803609f4040805302120b44010853301fe0c9406f848d0942144409b4053805e006c02d8d131a1e014c10a82211b0a347c2e583e9213a348c3538d2480a700fc6f1801b00b6343c03185e7083e1dfc3998d13005e0cfc0578b2520c20c0413a8d2120ca0be44e88d24805300a469b403f810a34dc00d803f00a6370a042c03f0053006c014808b010a370a045c0810116143425780cc8117020403f903b091a14448259257019902166f9817b19f9014e0ba8df2809f45ac58a8440807f006c0298ff30036014c2238169087e013c6f1806b010a0d84191806721aa003458a8bb509ea00fc69b84d11429021600d8053088e43540b4843f009e0cfc0428f93072a0c8c28f4085810a056434e8f5b072607c45da8df902562772042cf8b02b23d92035c01b1be5014e027801b1bc600a4029808500d617ac0e440858876342c798847f19c203dc18881e907c60af2035c0290876006c0298f0b1d8a378c04580630bce0214027836306c20b2c1808d0b001a3cc48b582791b0a))) (q (q (ReplayFast.packedGroup 6 0x1600083b31181000e003800100061234485836300120b54340800d000a00c450d400d80020f742828df2801317b40ae40038002003c22384410b92001c20c83b3091a242c0048163048e0c8c006801b000603843be40098002001c004400f800e0ecc246800f00020026246890b01364f4c7b28001091a242c1d985051bca34e400481491371004696d8362801b006c14b4007800e49640068546801f000493b83b0801b00440038017078e196c0068015215a3e541948361001e3cac21a8431026238cc0b3804b0031005e000800d001e01c42168607000e4aec7ef826d03de039200ac00d001e480c7954011801a003c2878f2a801f00040068435085a10c400a8007073e09f432d8c19052e240c03b8fbd03be3eec064400d829e003c21e8437001a007432d801f1bfd00360008017001e10f400a8261001a10dc1ff8607000e4aec804824702720c3c0d58f6d03de4104072400f8002005400b8607029e001c1cf865b001e007407692bb201211040ac80c310a60f0c008401d804a0d3c1db8cb2801f000400a8017073e196c0a7800709c60074012834f001e03ac04f8c66803b00041cf865b029e001c07692bb088209b42d7800111ba0f340fe8479003a0084646825b18e1008612e82591cc5007612f8d7c8033000400a80c901b9005e1d9849080230004008400d80020034485401186c20ca41094007802214540008011000e0ce400c83ff04c2005c48581430296007400083b30985006600088fb0002004400388b300220ecc26580010afe0ce400c401d800215fc4598019906a242200bc00107fe13e40088007119a0d5c00b800111f5005e00088b30027000410489088023000400882cd15d20ef41984011800207dc000821d1199003e6d88ca308fa36e2006c00106c20ca4108400b84c236ca004c4791a7e1344702400180020024080810300162fcc006805500ae34e46ce873100b6059a006c00b00020044009800917e6380c1dc8dd70232040c080808d001a017c6c385d102b2003c03689d302c605841e18134801f002400081d700160004008801300122fcc70183b91bae174489a80ee8017002400880010016075c007817301de34f400b84471a6a44dc02c805f1a55005e0058009001e05cc00880131a7a0ee469986510002075c0818101011a0034038842d01ea34ec13a85b70472005c85f90b51a5a174c8658474802f0114246813109421444065813b22962dc2007c0090206000400581d7008a004c080808d002200345fb8bdd0ca202845f5800f00e203d4013810b002e123409884a10a22032c09d82eb16e1005e038800d079e42d47db8b39035d003e004800100162f740508beb0022004c5fb86510206075c080808d067e0e7c006844717de147c89b806109a22f941af825b0682196c7b2801701e606bc51d8255168d002e004801302060404000839f0e62003c0368243003205e40108119003a002c2238bef08f214945fc83d31a1500860048001001e040c0808731048600640bc801304fa0cfc0148c1917da14742568abc803b0024000800f020604043988243003205e40068073000610b43558bf4803300240808103011a00344e9800100b601b4398801300220cfc5eb8cf30772087c02b8cf9028e046467880270ba205640118134802700240818101000237cc5f8817302f234dc3988cfc8013000413e807900fe002400c802b086a37d49b983d9008500260178001002610d40188009140e13d485f8021184500260088009002610bc000827d1832007421a8031158611f474c84f504d1007665883f5194d004e008802d005e00cc00e847d08f637ac6f486511bd200240088001001a342c079843f1bce0e4c00980bb01b500760178acf003a0042019c02f005a002407f80810022000419f84cd0a3e0214168836708f6017420e877b0eb6060400ec01d006100b6004801100020e7c658865107aa32b465480ff01020cfc1cf802d0a3e02141688ca502f63242016ccad004211e46598f6500062e8435390ab196900862828ac8802708b4503897500260364043401392ea27ec36a8a14801303dc0678079002200340098031001200840ef842f003200bc0168a1b046e00cc2ec803508f206043c58ffd083627044db40359c2e118463340339bd2118462f402d803200447d79369005900be000832e805b315c2308da0804303dc0098009006200042718011158619747d78a0118463fec11082370d620cac6cb4009806200042718c631bea0024706401d9a160082009c435087603dc040807f000200340728c51009e447c0868f68802300046d88db7002236d4009843b086a36b422e85bd003a328c07b8c59006a10143b8875b030e18fc3218082803b36bc6d98db10a0a0e12009c0011b6604040818be904ee05e43988cf4802300046d985ff002204040818be9011a273413b8179002633d2008cdb70b6e36c432680011b6600446d7842f1b5a11740c3878d1f56142c20040119b6e36c4326800103a2328c07b84e318b2002623082e915850006000802d006200740048be91b6a10e42198dad1b5e0dd40e88c5901ee328a004c02d003a00040188011006600245fa84391bb2152422e85bd1b12061c3c68fab080a10040918d0105e60b5200ec01908662fc2004c0330b6e0004018802d001a00dc0808103005e) (ReplayFast.packedGroup 3 0x427c800d1165001600088c100020044130890b000a23741ff8009061a1b6a002c00107220012008c001097623ea007c003091d00361aa80128013000446088b300f62422002cfb51181000e0008003000e243a001c0031b7a0004001848d121611941ae400380060eac0008003000a0ef4004929111b9002600082ab1199001600083b31182123411f890a8007001c0008005091a242c0a48003076600240b1869d001a0d54698400d95120e1c6aa40098012000424680fa801300040028003091a242c47d890f119a1b6c0dc8291022a21aa001c001000613e400884c1066a123448588fb000a000445981490025)) (q (ReplayFast.packedGroup 2 0x146400683d10d3a0004003800307ba03840cf400d800e00041d484b501520a94022850704c2397c0e180e101e601941a040098012001c00080031206243c30d83551f32140c04c855f11cd00260038001121e000c4818263116500167b688ea8007000c272826100020ffc002801106620f1415884df0286) (q (ReplayFast.packedGroup 1 0xabc36f875f00023d74983800b1215000e0008003001223740ca8355001a22cc5b2836f0afe49e4002400d800222cc12988f08007000400488dd0a0e) (ReplayFast.packedGroup 0 0x25d800111f6000400789090002000c4608001119a001c000850b121e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28988 : (runProg 6 (evenMask 217) (s28988,get4 s28988 0) p28988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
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
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h60 h63 h64 h76 h80 h84 h88 h100 h103 h104 h118 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s28988 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3983 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z962,(R (R (R Z5389 u63 63) u84 84) u127 127),Z962,Z962⟩,⟨(R Z1733 u36 36),(R Z6794 u88 88),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u60 Z2646 60),(R (R Z7468 u16 16) u80 80),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u100 Z180 100),Z4596,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1169,(R (R Z5649 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1998,(R Z7000 u64 64),Z1998,Z1998⟩,⟨(R u126 Z2979 126),Z7584,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4872 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1360,Z6038,Z1360,Z1360⟩,⟨(R u60 Z2248 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3432,Z7716,Z3432,Z3432⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5221 u63 63) u127 127),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z6398 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7401 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4175,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z996,(R (R Z5430 u63 63) u127 127),Z996,Z996⟩,⟨(R Z1789 u36 36),Z6816,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2787,(R (R Z7486 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4708 u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1205,(R (R Z5724 u63 63) u127 127),Z1205,Z1205⟩,⟨(R u109 Z2116 109),(R (R Z7069 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7634 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z473 12),(R Z5075 u84 84),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1395,(R Z6122 u88 88),Z1395,Z1395⟩,⟨(R u45 Z2301 45),(R Z7268 u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3488,(R Z7774 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R Z694 u16 16),(R Z5260 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6518,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2510 113),(R (R (R Z7418 u16 16) u80 80) u118 118),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4294 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1056 29),(R (R Z5505 u63 63) u127 127),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6834 u118 118),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2841,(R (R Z7507 u88 88) u118 118),Z2841,Z2841⟩⟩,⟨⟨Z293,(R (R (R Z4783 u8 8) u63 63) u127 127),Z293,Z293⟩,⟨(R u93 Z1286 93),(R (R Z5810 u63 63) u127 127),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R Z7106 u64 64),Z2178,Z2178⟩,⟨(R u126 Z3196 126),(R Z7658 u88 88),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R Z511 u76 76),Z5133,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1421 12),(R (R Z6235 u16 16) u80 80),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2326 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3546,(R (R (R Z7811 u64 64) u104 104) u118 118),Z3546,Z3546⟩⟩,⟨⟨(R Z771 u80 80),Z5298,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),(R Z6634 u118 118),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2530 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4455,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1117,(R (R Z5576 u63 63) u127 127),Z1117,Z1117⟩,⟨Z1940,(R (R (R Z6938 u16 16) u80 80) u104 104),Z1940,Z1940⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7556 u64 64),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z329,(R Z4817 u8 8),Z329,Z329⟩,⟨Z1342,Z5954,Z1342,Z1342⟩,⟨Z2222,(R Z7145 u104 104),Z2222,Z2222⟩,⟨Z3327,(R (R Z7678 u88 88) u118 118),Z3327,Z3327⟩⟩,⟨⟨(R Z560 u76 76),Z5179,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z6326 u16 16) u80 80),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7347,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3615⟩,⟨⟨Z907,(R Z5341 u84 84),Z907,Z907⟩,⟨(R Z1654 u88 88),Z6770,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2588 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4020 u8 8) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z982,(R (R (R (R Z5396 u63 63) u84 84) u103 103) u127 127),Z982,Z982⟩,⟨Z1737,Z6800,Z1737,Z1737⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7472 u16 16) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4627 u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1190,(R (R Z5662 u63 63) u127 127),Z1190,Z1190⟩,⟨Z2033,(R (R Z7015 u64 64) u104 104),Z2033,Z2033⟩,⟨(R Z2996 u124 124),Z7599,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z6054 u88 88),Z1381,Z1381⟩,⟨(R u12 Z2255 12),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3439,Z7728,Z3439,Z3439⟩⟩,⟨⟨Z618,Z5228,Z618,Z618⟩,⟨(R u93 Z1494 93),Z6426,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2467,(R (R Z7405 u16 16) u80 80),Z2467,Z2467⟩,Z3688⟩⟩,⟨⟨⟨Z35,(R (R Z4188 u63 63) u127 127),Z35,Z35⟩,⟨Z1000,(R Z5473 u103 103),Z1000,Z1000⟩,⟨(R Z1817 u103 103),(R Z6820 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2797,Z7490,Z2797,Z2797⟩⟩,⟨⟨Z281,(R Z4753 u8 8),Z281,Z281⟩,⟨Z1212,Z5733,Z1212,Z1212⟩,⟨Z2145,(R (R Z7073 u16 16) u80 80),Z2145,Z2145⟩,⟨(R u60 Z3056 60),(R (R Z7638 u88 88) u118 118),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z491,(R Z5081 u84 84),Z491,Z491⟩,⟨Z1407,Z6146,Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z7288,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3496,(R Z7786 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z718 u80 80),Z5264,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),Z6546,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2514 113),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4334,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1077 93),(R (R Z5531 u63 63) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z6840 u104 104),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2847,(R (R Z7511 u64 64) u88 88),Z2847,Z2847⟩⟩,⟨⟨Z297,(R (R Z4788 u8 8) u84 84),Z297,Z297⟩,⟨Z1304,(R Z5824 u103 103),Z1304,Z1304⟩,⟨Z2185,(R (R Z7110 u88 88) u104 104),Z2185,Z2185⟩,⟨(R u126 (R (R Z3209 u118 118) u125 125) 126),(R (R (R Z7662 u88 88) u104 104) u118 118),(R u126 (R (R Z3209 u118 118) u125 125) 126),(R u126 (R (R Z3209 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u12 Z519 12),Z5143,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),Z6278,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2331 45),(R Z7320 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3564,Z7828,Z3564,Z3564⟩⟩,⟨⟨Z776,(R (R Z5309 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1604 u127 127),(R Z6678 u118 118),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2551 113),(R (R (R Z7439 u16 16) u80 80) u118 118),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4510 u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1142 u88 88),Z5593,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,(R (R Z6944 u16 16) u80 80),Z1968,Z1968⟩,⟨(R u49 Z2907 49),(R Z7568 u88 88),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z340,(R Z4831 u8 8),Z340,Z340⟩,⟨Z1346,Z5978,Z1346,Z1346⟩,⟨Z2232,(R Z7169 u64 64),Z2232,Z2232⟩,⟨Z3339,(R (R Z7687 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z564,(R Z5193 u84 84),Z564,Z564⟩,⟨(R u29 Z1470 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2383 45),Z7364,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3619⟩,⟨⟨Z928,(R Z5352 u84 84),Z928,Z928⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),(R (R (R Z7456 u16 16) u80 80) u118 118),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4048 u8 8) u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5402 u63 63) u84 84) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u100 Z1753 100),(R Z6806 u88 88),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2720 113),(R (R Z7476 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4647 u63 63) u103 103) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1194,(R (R (R Z5686 u63 63) u103 103) u127 127),Z1194,Z1194⟩,⟨(R (R Z2052 u8 8) u36 36),(R (R Z7038 u16 16) u80 80),(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u60 Z3009 60),(R Z7610 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z447 65),Z5059,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1385,Z6074,Z1385,Z1385⟩,⟨(R u100 Z2270 100),(R Z7228 u88 88),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3455,(R Z7746 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5239 u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z6462 u88 88) u104 104),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7409 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3694⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1004,(R Z5481 u103 103),Z1004,Z1004⟩,⟨(R u100 Z1852 100),(R (R Z6824 u88 88) u118 118),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2820,(R Z7496 u118 118),Z2820,Z2820⟩⟩,⟨⟨Z285,(R Z4761 u8 8),Z285,Z285⟩,⟨(R Z1222 u8 8),(R (R Z5742 u63 63) u127 127),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2158,(R (R (R Z7077 u16 16) u80 80) u118 118),Z2158,Z2158⟩,⟨(R u60 Z3066 60),(R (R Z7644 u88 88) u104 104),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z503,(R Z5094 u103 103),Z503,Z503⟩,⟨Z1411,Z6178,Z1411,Z1411⟩,⟨(R u109 Z2314 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3505,(R Z7799 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z722,(R (R Z5284 u63 63) u127 127),Z722,Z722⟩,⟨(R u29 Z1554 29),(R Z6570 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2519 113),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩⟩,⟨⟨⟨Z88,(R (R Z4367 u63 63) u127 127),Z88,Z88⟩,⟨Z1095,Z5538,Z1095,Z1095⟩,⟨(R u45 Z1886 45),(R Z6873 u64 64),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2856,(R Z7517 u118 118),Z2856,Z2856⟩⟩,⟨⟨Z314,(R Z4800 u8 8),Z314,Z314⟩,⟨Z1327,Z5839,Z1327,Z1327⟩,⟨Z2198,(R (R Z7117 u64 64) u88 88),Z2198,Z2198⟩,⟨Z3310,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3310,Z3310⟩⟩,⟨⟨Z550,(R (R Z5164 u63 63) u127 127),Z550,Z550⟩,⟨(R u12 Z1430 12),(R (R Z6310 u16 16) u80 80),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2338 45),(R (R Z7335 u88 88) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5318 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1628 u64 64),(R Z6736 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2558 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4524 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1146 u118 118),Z5621,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6955,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2942 u125 125),(R Z7572 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4848 u8 8) u63 63) u127 127),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1352,Z5994,Z1352,Z1352⟩,⟨Z2238,(R (R Z7188 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3353,Z7703,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5200 u84 84) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1474 29),Z6358,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),Z7377,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3635⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5362 u63 63) u84 84) u127 127),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z992,(R (R (R Z5411 u63 63) u84 84) u127 127),Z992,Z992⟩,⟨Z1765,Z6811,Z1765,Z1765⟩,⟨Z2747,(R (R (R Z7481 u16 16) u80 80) u118 118),Z2747,Z2747⟩⟩,⟨⟨Z247,(R (R Z4691 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1198 u88 88),(R (R Z5697 u63 63) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2084 45),Z7059,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7622 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z462 12),Z5067,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1391,Z6090,Z1391,Z1391⟩,⟨(R u45 Z2297 45),(R (R Z7237 u64 64) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3463,(R Z7758 u64 64),Z3463,Z3463⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5249,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1508 29),Z6494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2506 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4251 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1008,(R (R Z5493 u63 63) u127 127),Z1008,Z1008⟩,⟨(R u100 Z1859 100),Z6829,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7502 u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z289,(R Z4772 u8 8),Z289,Z289⟩,⟨Z1254,Z5796,Z1254,Z1254⟩,⟨Z2166,(R (R (R Z7081 u16 16) u64 64) u80 80),Z2166,Z2166⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7652 u88 88) u104 104),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z507 u76 76),Z5111,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1416 12),Z6206,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2319 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3540,(R Z7805 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5291 u63 63) u103 103) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1565 29),(R Z6603 u104 104),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2525 49),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4418 u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1107,(R (R (R Z5565 u63 63) u103 103) u127 127),Z1107,Z1107⟩,⟨Z1924,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1924,Z1924⟩,⟨(R Z2866 u64 64),Z7529,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z320,(R (R Z4805 u8 8) u103 103),Z320,Z320⟩,⟨Z1333,(R (R Z5856 u63 63) u127 127),Z1333,Z1333⟩,⟨Z2211,Z7126,Z2211,Z2211⟩,⟨Z3319,(R (R Z7672 u64 64) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z556,(R (R (R Z5171 u63 63) u103 103) u127 127),Z556,Z556⟩,⟨Z1440,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1440,Z1440⟩,⟨(R u109 Z2359 109),(R (R Z7342 u64 64) u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3589⟩,⟨⟨Z894,(R Z5335 u84 84),Z894,Z894⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6752 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3818⟩⟩,⟨⟨⟨Z141,(R (R Z4552 u63 63) u127 127),Z141,Z141⟩,⟨Z1155,Z5633,Z1155,Z1155⟩,⟨Z1983,(R Z6978 u88 88),Z1983,Z1983⟩,⟨(R u60 Z2961 60),(R (R Z7577 u64 64) u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4855 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,Z6014,Z1356,Z1356⟩,⟨Z2242,(R (R Z7192 u16 16) u80 80),Z2242,Z2242⟩,⟨Z3375,(R Z7708 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z580 12),Z5211,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1484 93),Z6378,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),(R Z7397 u64 64),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3644⟩,⟨⟨Z954,(R Z5368 u84 84),Z954,Z954⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6789 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3991 u8 8),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z979,(R (R Z5390 u84 84) u103 103),Z979,Z979⟩,⟨(R Z1734 u36 36),Z6795,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2651 u36 36),(R (R (R Z7469 u16 16) u80 80) u118 118),(R Z2651 u36 36),(R Z2651 u36 36)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4608,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1172,Z5657,Z1172,Z1172⟩,⟨Z1999,(R Z7004 u118 118),Z1999,Z1999⟩,⟨(R u126 Z2989 126),Z7586,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z4875 u8 8) u63 63) u127 127),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1368,(R (R Z6042 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u12 Z2249 12),(R (R (R Z7197 u16 16) u80 80) u118 118),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3433,Z7719,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z589 12),Z5224,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u93 Z1490 93),(R Z6402 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7402 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4176,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z997,(R (R Z5442 u63 63) u127 127),Z997,Z997⟩,⟨(R u100 Z1799 100),(R Z6817 u64 64),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2790,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2790,Z2790⟩⟩,⟨⟨Z275,(R (R Z4719 u63 63) u127 127),Z275,Z275⟩,⟨Z1206,(R Z5726 u103 103),Z1206,Z1206⟩,⟨(R u109 Z2122 109),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3051 u127 127),(R (R Z7635 u88 88) u104 104),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u12 Z474 12),(R Z5077 u84 84),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1396,Z6126,Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z7269 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3489,Z7776,Z3489,Z3489⟩⟩,⟨⟨(R Z695 u16 16),Z5261,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),Z6527,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4310 u63 63) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1057 29),(R (R Z5520 u63 63) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6835,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2843,(R Z7508 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z294,(R (R Z4784 u8 8) u84 84),Z294,Z294⟩,⟨(R u93 Z1287 93),(R (R Z5813 u63 63) u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R Z7107 u88 88),Z2182,Z2182⟩,⟨(R u126 (R (R Z3206 u118 118) u125 125) 126),(R (R Z7659 u64 64) u88 88),(R u126 (R (R Z3206 u118 118) u125 125) 126),(R u126 (R (R Z3206 u118 118) u125 125) 126)⟩⟩,⟨⟨Z512,(R (R Z5137 u63 63) u127 127),Z512,Z512⟩,⟨(R u60 Z1422 60),Z6238,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3547,(R Z7813 u104 104),Z3547,Z3547⟩⟩,⟨⟨(R Z772 u80 80),Z5299,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),(R Z6654 u118 118),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4465 u63 63) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1119,(R (R Z5580 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1943,(R (R Z6940 u16 16) u80 80),Z1943,Z1943⟩,⟨(R (R (R Z2892 u88 88) u104 104) u118 118),(R Z7557 u118 118),(R (R (R Z2892 u88 88) u104 104) u118 118),(R (R (R Z2892 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z331,(R (R Z4818 u8 8) u103 103),Z331,Z331⟩,⟨Z1343,Z5966,Z1343,Z1343⟩,⟨Z2224,(R (R Z7151 u64 64) u104 104),Z2224,Z2224⟩,⟨Z3328,(R (R (R Z7681 u64 64) u88 88) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5182 u63 63) u127 127),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z6330 u16 16) u80 80) u118 118),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2364 109),Z7351,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3616⟩,⟨⟨Z908,(R (R Z5344 u84 84) u103 103),Z908,Z908⟩,⟨(R Z1655 u80 80),(R Z6771 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4023 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u84 84),(R Z5397 u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1749 100),(R Z6801 u118 118),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2682 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z218,(R Z4628 u103 103),Z218,Z218⟩,⟨Z1191,(R Z5672 u103 103),Z1191,Z1191⟩,⟨Z2038,(R Z7017 u118 118),Z2038,Z2038⟩,⟨Z2999,(R Z7605 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z6058,Z1382,Z1382⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7203 u88 88),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3451,(R Z7741 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5230,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1496 93),(R Z6430 u118 118),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2473,(R (R (R Z7406 u16 16) u80 80) u118 118),Z2473,Z2473⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4190 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1001,Z5474,Z1001,Z1001⟩,⟨(R u100 Z1846 100),(R (R Z6821 u88 88) u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2808 u63 63),Z7492,(R Z2808 u63 63),(R Z2808 u63 63)⟩⟩,⟨⟨Z282,(R Z4755 u8 8),Z282,Z282⟩,⟨Z1214,Z5734,Z1214,Z1214⟩,⟨Z2150,(R (R (R Z7074 u16 16) u80 80) u104 104),Z2150,Z2150⟩,⟨(R u60 Z3060 60),(R Z7639 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z492,(R Z5084 u84 84),Z492,Z492⟩,⟨Z1408,(R Z6150 u118 118),Z1408,Z1408⟩,⟨(R u45 Z2308 45),(R (R Z7293 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3498,(R Z7796 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z5267 u63 63) u127 127),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6550 u118 118),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u113 Z2515 113),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4336,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1082 93),Z5533,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z6856 u104 104),Z1871,Z1871⟩,⟨Z2850,Z7512,Z2850,Z2850⟩⟩,⟨⟨Z298,(R (R Z4792 u8 8) u84 84),Z298,Z298⟩,⟨Z1307,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1307,Z1307⟩,⟨Z2187,(R Z7112 u88 88),Z2187,Z2187⟩,⟨(R u126 Z3304 126),(R (R Z7663 u88 88) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u12 Z522 12),Z5144,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u60 Z1426 60),(R (R Z6294 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),Z7323,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3566,(R Z7842 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5313 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,(R Z6682 u118 118),Z1606,Z1606⟩,⟨(R u113 Z2552 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4511 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z5597 u63 63) u127 127),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2921 113),(R Z7569 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z343,(R (R (R Z4837 u8 8) u63 63) u127 127),Z343,Z343⟩,⟨Z1347,(R Z5982 u88 88),Z1347,Z1347⟩,⟨Z2235,(R Z7172 u64 64),Z2235,Z2235⟩,⟨Z3341,Z7695,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z567 12),(R Z5196 u84 84),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1471 29),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2384 45),Z7368,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3620⟩,⟨⟨(R Z930 u84 84),(R Z5357 u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6782 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4126 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R Z5403 u84 84),Z988,Z988⟩,⟨(R u100 Z1754 100),Z6807,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2726 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4648 u63 63) u103 103) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1195 u88 88),Z5688,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2053 u8 8) u36 36),(R Z7052 u64 64),(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R Z3025 u63 63),(R (R Z7611 u64 64) u104 104),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z455,Z5062,Z455,Z455⟩,⟨Z1388,Z6078,Z1388,Z1388⟩,⟨(R u100 Z2273 100),(R (R Z7230 u88 88) u104 104),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3458,(R (R Z7747 u64 64) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5243,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R Z6470 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4224 u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,(R Z5482 u103 103),Z1005,Z1005⟩,⟨(R u100 Z1853 100),(R Z6825 u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7499,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z286,(R (R (R Z4767 u8 8) u63 63) u127 127),Z286,Z286⟩,⟨(R Z1224 u8 8),(R (R Z5746 u63 63) u127 127),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2159,(R (R Z7078 u16 16) u80 80),Z2159,Z2159⟩,⟨(R u60 Z3067 60),(R Z7646 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z504,Z5098,Z504,Z504⟩,⟨Z1412,Z6182,Z1412,Z1412⟩,⟨(R u109 Z2315 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3506,(R Z7800 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z724,(R Z5285 u103 103),Z724,Z724⟩,⟨(R u29 Z1555 29),(R Z6582 u118 118),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2521 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4368 u63 63) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1096,(R (R Z5541 u63 63) u127 127),Z1096,Z1096⟩,⟨(R u109 Z1905 109),(R Z6909 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2859,Z7518,Z2859,Z2859⟩⟩,⟨⟨Z315,(R Z4801 u8 8),Z315,Z315⟩,⟨Z1328,(R (R Z5842 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2199,(R Z7120 u104 104),Z2199,Z2199⟩,⟨(R (R Z3315 u124 124) u127 127),(R Z7667 u88 88),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R Z5165 u103 103),Z551,Z551⟩,⟨(R u60 Z1431 60),(R (R Z6311 u16 16) u80 80),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2356 109),(R Z7336 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5323 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6737,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2575,(R (R Z7444 u16 16) u80 80),Z2575,Z2575⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4527,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z5624 u63 63) u127 127),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨(R Z1975 u118 118),(R Z6971 u88 88),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2946,(R (R Z7573 u88 88) u118 118),Z2946,Z2946⟩⟩,⟨⟨(R Z351 u103 103),(R Z4850 u8 8),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1353,(R Z5998 u104 104),Z1353,Z1353⟩,⟨Z2239,(R (R Z7189 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3357,(R Z7705 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z574 12),(R Z5202 u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1475 29),Z6362,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2397 45),Z7386,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3639⟩,⟨⟨Z934,(R Z5364 u84 84),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6786 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4159 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z993,(R (R (R Z5414 u63 63) u84 84) u127 127),Z993,Z993⟩,⟨(R Z1786 u36 36),Z6812,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2750,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u118 118),Z2750,Z2750⟩⟩,⟨⟨Z255,(R (R Z4692 u63 63) u127 127),Z255,Z255⟩,⟨(R Z1199 u88 88),(R (R Z5701 u63 63) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2089 45),Z7061,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7631 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z470 12),Z5068,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1392,(R (R Z6110 u16 16) u80 80),Z1392,Z1392⟩,⟨(R u45 Z2298 45),Z7242,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3464,(R (R Z7762 u64 64) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z671,Z5253,Z671,Z671⟩,⟨(R u93 Z1527 93),Z6498,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7415 u16 16) u80 80) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4252 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,Z5495,Z1009,Z1009⟩,⟨(R u100 Z1860 100),Z6830,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z7503 u88 88),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z290,(R Z4775 u8 8),Z290,Z290⟩,⟨(R u29 Z1255 29),Z5797,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,(R Z7083 u88 88),Z2175,Z2175⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7653 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5114 u63 63) u127 127),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u60 Z1417 60),(R Z6214 u118 118),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2321 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3542,(R (R Z7807 u64 64) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R Z748 u16 16),Z5293,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1567 29),(R Z6606 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4419 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1108,Z5568,Z1108,Z1108⟩,⟨Z1931,(R (R Z6935 u16 16) u80 80),Z1931,Z1931⟩,⟨Z2871,Z7533,Z2871,Z2871⟩⟩,⟨⟨(R Z323 u8 8),(R Z4809 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1335,(R (R Z5859 u63 63) u127 127),Z1335,Z1335⟩,⟨Z2212,(R Z7136 u64 64),Z2212,Z2212⟩,⟨Z3320,(R Z7674 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z557,Z5173,Z557,Z557⟩,⟨(R (R Z1460 u76 76) u84 84),(R (R (R Z6319 u16 16) u80 80) u104 104),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2360 109),Z7344,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3591⟩,⟨⟨Z904,(R Z5336 u84 84),Z904,Z904⟩,⟨Z1639,(R Z6756 u104 104),Z1639,Z1639⟩,⟨(R u49 Z2579 49),(R (R (R Z7448 u16 16) u80 80) u118 118),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3821⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4591 u103 103),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1158,(R (R Z5637 u63 63) u127 127),Z1158,Z1158⟩,⟨Z1984,(R Z6987 u118 118),Z1984,Z1984⟩,⟨(R u60 Z2962 60),Z7579,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R (R Z4858 u8 8) u63 63) u127 127),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1357,Z6022,Z1357,Z1357⟩,⟨Z2243,(R (R Z7193 u16 16) u80 80),Z2243,Z2243⟩,⟨Z3378,(R Z7710 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z581 12),Z5213,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1485 93),(R Z6382 u118 118),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,(R (R Z7398 u16 16) u80 80),Z2435,Z2435⟩,Z3645⟩,⟨⟨Z958,(R Z5369 u84 84),Z958,Z958⟩,⟨Z1712,(R (R Z6791 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2617 113),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3992 u8 8),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z980,(R (R Z5391 u84 84) u103 103),Z980,Z980⟩,⟨(R Z1735 u36 36),Z6797,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u100 Z2660 100),(R (R Z7470 u16 16) u80 80),(R u100 Z2660 100),(R u100 Z2660 100)⟩⟩,⟨⟨Z194,(R (R Z4619 u63 63) u127 127),Z194,Z194⟩,⟨Z1186,Z5658,Z1186,Z1186⟩,⟨Z2001,(R Z7009 u104 104),Z2001,Z2001⟩,⟨(R u126 Z2990 126),(R Z7587 u64 64),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z406,(R (R Z4879 u8 8) u103 103),Z406,Z406⟩,⟨Z1369,Z6046,Z1369,Z1369⟩,⟨(R u60 (R u12 Z2252 12) 60),(R (R Z7198 u16 16) u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3434,(R Z7722 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z5226,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1491 93),Z6406,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4185 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z998,(R (R Z5453 u63 63) u127 127),Z998,Z998⟩,⟨(R u100 Z1800 100),(R Z6818 u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2791,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2791,Z2791⟩⟩,⟨⟨Z276,(R (R Z4720 u63 63) u127 127),Z276,Z276⟩,⟨Z1208,(R Z5728 u103 103),Z1208,Z1208⟩,⟨Z2133,(R (R Z7071 u16 16) u80 80),Z2133,Z2133⟩,⟨(R u60 Z3054 60),(R Z7636 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z475 12),(R Z5079 u84 84),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1400,Z6134,Z1400,Z1400⟩,⟨(R u45 Z2304 45),(R Z7270 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3491,Z7780,Z3491,Z3491⟩⟩,⟨⟨Z696,Z5262,Z696,Z696⟩,⟨(R u93 Z1532 93),Z6534,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),(R (R Z7420 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4312 u63 63) u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1070 93),(R Z5524 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1868 100),Z6837,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2844,(R Z7509 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z295,(R (R Z4785 u8 8) u84 84),Z295,Z295⟩,⟨(R u93 Z1292 93),(R Z5819 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2183,(R Z7108 u88 88),Z2183,Z2183⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7660 u88 88) u104 104),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R u12 Z517 12),Z5141,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),Z6254,(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨Z2329,(R Z7308 u88 88),Z2329,Z2329⟩,⟨Z3551,(R (R Z7817 u64 64) u104 104),Z3551,Z3551⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5302 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),Z6658,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R (R Z7437 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4467 u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1127,(R (R Z5583 u63 63) u127 127),Z1127,Z1127⟩,⟨Z1948,(R (R (R Z6941 u16 16) u80 80) u118 118),Z1948,Z1948⟩,⟨Z2893,(R Z7565 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z332,(R Z4822 u8 8),Z332,Z332⟩,⟨Z1344,(R (R Z5970 u16 16) u80 80),Z1344,Z1344⟩,⟨Z2225,Z7156,Z2225,Z2225⟩,⟨Z3333,(R Z7683 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5186 u63 63) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z7354 u104 104),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3617⟩,⟨⟨Z926,(R Z5345 u84 84),Z926,Z926⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6779 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4036 u8 8),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z984 u84 84),(R Z5398 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1750 100),Z6804,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2705,(R (R (R Z7474 u16 16) u80 80) u118 118),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z221 65),(R Z4630 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1192,Z5675,Z1192,Z1192⟩,⟨Z2044,(R Z7027 u118 118),Z2044,Z2044⟩,⟨(R u60 Z3003 60),(R Z7606 u104 104),(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4897 u8 8) u63 63) u127 127),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1383,Z6062,Z1383,Z1383⟩,⟨(R u60 (R u12 Z2261 12) 60),Z7204,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨Z3452,(R (R Z7743 u104 104) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5231,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6438,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7407 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4211,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1002,Z5475,Z1002,Z1002⟩,⟨(R u100 Z1847 100),(R Z6822 u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2810,Z7494,Z2810,Z2810⟩⟩,⟨⟨Z283,(R Z4757 u8 8),Z283,Z283⟩,⟨Z1216,(R (R Z5737 u63 63) u127 127),Z1216,Z1216⟩,⟨Z2151,(R (R Z7075 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u60 Z3061 60),(R Z7641 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z495,(R (R (R Z5087 u63 63) u84 84) u127 127),Z495,Z495⟩,⟨Z1409,Z6154,Z1409,Z1409⟩,⟨(R u45 Z2312 45),(R (R Z7294 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3500,(R Z7797 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z720 u80 80),(R Z5277 u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6554,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u113 Z2516 113),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4356,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1083 93),Z5535,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1873 45),(R Z6857 u104 104),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2852,Z7513,Z2852,Z2852⟩⟩,⟨⟨Z299,(R (R (R (R Z4798 u8 8) u63 63) u84 84) u127 127),Z299,Z299⟩,⟨Z1316,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1316,Z1316⟩,⟨Z2189,(R Z7114 u88 88),Z2189,Z2189⟩,⟨(R u126 Z3305 126),(R (R Z7664 u88 88) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z530,(R (R Z5147 u63 63) u127 127),Z530,Z530⟩,⟨(R u60 Z1428 60),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2334 45),(R Z7324 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3569,(R Z7851 u64 64),Z3569,Z3569⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5314 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1611,(R Z6723 u104 104),Z1611,Z1611⟩,⟨(R u113 Z2556 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4512 u63 63) u127 127),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1144 u88 88) u118 118),Z5603,(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨(R Z1972 u104 104),Z6948,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2927 113),(R (R Z7570 u88 88) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z348 u103 103),(R Z4838 u8 8),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1348,Z5986,Z1348,Z1348⟩,⟨Z2236,(R (R Z7173 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3351,Z7698,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z568 12),(R Z5197 u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1472 29),Z6350,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2386 45),(R Z7370 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3632⟩,⟨⟨(R Z931 u84 84),(R Z5358 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6783 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4147,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z990,(R Z5404 u84 84),Z990,Z990⟩,⟨Z1756,Z6809,Z1756,Z1756⟩,⟨(R (R Z2731 u118 118) u125 125),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4671 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1196 u88 88),(R (R Z5692 u63 63) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z7056 u88 88),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨Z3041,Z7612,Z3041,Z3041⟩⟩,⟨⟨Z459,(R Z5065 u103 103),Z459,Z459⟩,⟨Z1389,(R Z6082 u118 118),Z1389,Z1389⟩,⟨(R u100 Z2279 100),(R Z7232 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3460,(R Z7749 u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5246 u63 63) u127 127),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z6474 u88 88) u118 118),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4234,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1006,(R Z5484 u103 103),Z1006,Z1006⟩,⟨(R u100 Z1854 100),(R Z6827 u88 88),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2835 u127 127),(R Z7500 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z287,(R Z4769 u8 8),Z287,Z287⟩,⟨(R Z1225 u8 8),(R (R Z5749 u63 63) u127 127),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2160,(R (R Z7079 u16 16) u80 80),Z2160,Z2160⟩,⟨(R u60 Z3068 60),(R Z7650 u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z505,(R (R Z5101 u63 63) u127 127),Z505,Z505⟩,⟨Z1413,Z6198,Z1413,Z1413⟩,⟨(R u109 Z2317 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3528,(R Z7801 u104 104),Z3528,Z3528⟩⟩,⟨⟨(R Z745 u16 16),(R Z5286 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1556 29),Z6586,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2522,(R (R (R Z7428 u16 16) u80 80) u88 88),Z2522,Z2522⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4402,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1099,(R (R Z5558 u63 63) u127 127),Z1099,Z1099⟩,⟨(R u109 Z1906 109),(R (R Z6932 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2864 u64 64),Z7525,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z317,(R Z4802 u8 8),Z317,Z317⟩,⟨Z1329,(R (R Z5846 u63 63) u127 127),Z1329,Z1329⟩,⟨Z2203,Z7121,Z2203,Z2203⟩,⟨Z3317,(R Z7669 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z554,(R Z5166 u103 103),Z554,Z554⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z6315 u16 16) u80 80),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2357 109),(R Z7337 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3578⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5326 u63 63) u84 84) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6742,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R (R (R Z7445 u16 16) u80 80) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4550 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R (R (R Z5631 u63 63) u103 103) u127 127),Z1148,Z1148⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6973 u88 88),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u60 Z2949 60),(R Z7574 u88 88),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4851 u8 8) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,Z6006,Z1354,Z1354⟩,⟨Z2240,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2240,Z2240⟩,⟨Z3359,(R Z7706 u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z575 12),(R Z5204 u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1476 29),Z6366,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2409 109),(R Z7387 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3641⟩,⟨⟨Z936,(R (R Z5365 u84 84) u103 103),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6787 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4160 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z994,Z5420,Z994,Z994⟩,⟨(R Z1787 u36 36),(R Z6813 u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2755 u62 62),(R (R Z7484 u16 16) u80 80),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z256,(R (R Z4705 u63 63) u127 127),Z256,Z256⟩,⟨Z1202,(R (R Z5704 u63 63) u127 127),Z1202,Z1202⟩,⟨Z2107,Z7066,Z2107,Z2107⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7632 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z471 12),Z5069,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1393,Z6114,Z1393,Z1393⟩,⟨(R u45 Z2299 45),(R Z7265 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3465,(R Z7769 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z692 u16 16),Z5254,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z6510,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2508 113),(R (R Z7416 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4254 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,(R (R Z5498 u63 63) u127 127),Z1042,Z1042⟩,⟨(R u100 Z1864 100),(R Z6831 u104 104),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7505 u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z291,(R (R Z4776 u8 8) u103 103),Z291,Z291⟩,⟨(R u29 Z1266 29),(R (R Z5801 u63 63) u127 127),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2176,(R Z7095 u88 88),Z2176,Z2176⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7654 u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R Z509 u76 76),Z5122,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1419 12),Z6218,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2322 109),(R (R (R Z7302 u16 16) u80 80) u118 118),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3543,(R (R Z7808 u104 104) u118 118),Z3543,Z3543⟩⟩,⟨⟨Z750,Z5294,Z750,Z750⟩,⟨(R u93 Z1580 93),(R (R Z6610 u104 104) u118 118),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4420 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1111,(R (R Z5571 u63 63) u127 127),Z1111,Z1111⟩,⟨Z1936,(R (R Z6936 u16 16) u80 80),Z1936,Z1936⟩,⟨(R (R (R Z2889 u88 88) u104 104) u118 118),(R Z7534 u118 118),(R (R (R Z2889 u88 88) u104 104) u118 118),(R (R (R Z2889 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R Z325 u8 8),(R (R (R Z4812 u8 8) u63 63) u127 127),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1336,(R (R Z5865 u63 63) u127 127),Z1336,Z1336⟩,⟨Z2219,Z7138,Z2219,Z2219⟩,⟨Z3323,(R Z7676 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z558,Z5174,Z558,Z558⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z6322 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7345 u104 104),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3613⟩,⟨⟨Z905,(R (R (R Z5339 u63 63) u84 84) u127 127),Z905,Z905⟩,⟨Z1645,(R (R Z6764 u16 16) u80 80),Z1645,Z1645⟩,⟨(R u49 Z2586 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4592 u103 103),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1160,(R (R Z5642 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1987,Z6994,Z1987,Z1987⟩,⟨(R Z2971 u62 62),Z7581,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4868 u8 8) u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1358,Z6030,Z1358,Z1358⟩,⟨(R u60 Z2245 60),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3385,(R (R Z7711 u64 64) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z585 12),(R Z5214 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1486 93),Z6386,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3649⟩,⟨⟨Z959,(R (R (R Z5372 u63 63) u84 84) u127 127),Z959,Z959⟩,⟨Z1729,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1729,Z1729⟩,⟨Z2626,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2626,Z2626⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4019 u8 8) u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z981,(R (R Z5393 u84 84) u103 103),Z981,Z981⟩,⟨(R Z1736 u36 36),Z6799,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2666 100),(R (R Z7471 u16 16) u80 80),(R u100 Z2666 100),(R u100 Z2666 100)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4620 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,Z5659,Z1187,Z1187⟩,⟨Z2032,(R (R Z7011 u104 104) u118 118),Z2032,Z2032⟩,⟨(R u126 Z2991 126),Z7591,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z429,(R (R (R (R Z4882 u8 8) u63 63) u103 103) u127 127),Z429,Z429⟩,⟨Z1380,Z6050,Z1380,Z1380⟩,⟨(R u60 Z2254 60),(R (R Z7200 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3437,(R Z7723 u118 118),Z3437,Z3437⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z5227 u103 103),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1493 93),Z6410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7404 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4187 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z999,(R (R Z5463 u63 63) u127 127),Z999,Z999⟩,⟨(R u100 Z1801 100),(R Z6819 u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2793,(R Z7489 u88 88),Z2793,Z2793⟩⟩,⟨⟨Z277,(R (R Z4752 u8 8) u84 84),Z277,Z277⟩,⟨Z1210,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1210,Z1210⟩,⟨Z2136,(R (R Z7072 u16 16) u80 80),Z2136,Z2136⟩,⟨(R u60 Z3055 60),(R Z7637 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z478,(R (R Z5080 u84 84) u103 103),Z478,Z478⟩,⟨Z1406,(R Z6138 u104 104),Z1406,Z1406⟩,⟨(R u45 Z2305 45),(R Z7277 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3495,Z7785,Z3495,Z3495⟩⟩,⟨⟨Z714,Z5263,Z714,Z714⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6538 u104 104),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u113 Z2513 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4333,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1076 93),Z5527,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z6838 u64 64),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2846,(R Z7510 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z296,(R (R Z4787 u8 8) u84 84),Z296,Z296⟩,⟨(R u93 Z1293 93),(R (R (R Z5822 u63 63) u103 103) u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2184,(R Z7109 u88 88),Z2184,Z2184⟩,⟨(R u126 (R (R Z3208 u118 118) u125 125) 126),(R (R Z7661 u88 88) u104 104),(R u126 (R (R Z3208 u118 118) u125 125) 126),(R u126 (R (R Z3208 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u12 Z518 12),Z5142,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1424,(R Z6274 u118 118),Z1424,Z1424⟩,⟨(R u45 Z2330 45),Z7310,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3563,Z7821,Z3563,Z3563⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z5306 u63 63) u127 127),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6674 u118 118),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4468 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,Z5587,Z1138,Z1138⟩,⟨Z1957,(R (R Z6942 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u49 Z2895 49),(R Z7567 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z334,(R (R (R Z4825 u8 8) u63 63) u127 127),Z334,Z334⟩,⟨Z1345,Z5974,Z1345,Z1345⟩,⟨Z2229,(R Z7162 u64 64),Z2229,Z2229⟩,⟨Z3335,(R (R Z7686 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z5189 u63 63) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1469 29),(R (R Z6335 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2382,(R Z7362 u104 104),Z2382,Z2382⟩,Z3618⟩,⟨⟨Z927,(R (R (R Z5351 u63 63) u84 84) u127 127),Z927,Z927⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6780 u16 16) u80 80),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R (R Z7455 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4047 u8 8) u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z985 u84 84),(R Z5399 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u100 Z1751 100),(R Z6805 u64 64),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2719 113),(R (R Z7475 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4636 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1193,(R (R Z5679 u63 63) u127 127),Z1193,Z1193⟩,⟨(R Z2051 u36 36),(R (R Z7030 u64 64) u118 118),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u60 Z3008 60),(R (R Z7607 u104 104) u118 118),(R u60 Z3008 60),(R u60 Z3008 60)⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4900 u8 8) u63 63) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1384,(R Z6070 u104 104),Z1384,Z1384⟩,⟨Z2269,(R Z7219 u104 104),Z2269,Z2269⟩,⟨Z3454,(R Z7745 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5234 u63 63) u127 127),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R Z6450 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7408 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4219,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R (R Z5480 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u100 Z1848 100),(R Z6823 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2817,Z7495,Z2817,Z2817⟩⟩,⟨⟨Z284,(R Z4759 u8 8),Z284,Z284⟩,⟨Z1219,Z5739,Z1219,Z1219⟩,⟨Z2156,(R (R Z7076 u16 16) u80 80),Z2156,Z2156⟩,⟨(R u60 Z3062 60),(R (R Z7642 u64 64) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z502,Z5093,Z502,Z502⟩,⟨Z1410,(R (R Z6174 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2313 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3501,(R (R Z7798 u104 104) u118 118),Z3501,Z3501⟩⟩,⟨⟨(R Z721 u80 80),Z5281,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R Z6566 u64 64),Z1553,Z1553⟩,⟨(R u113 Z2518 113),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4366 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1091,Z5536,Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R Z6859 u104 104),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2853,Z7516,Z2853,Z2853⟩⟩,⟨⟨Z300,(R Z4799 u8 8),Z300,Z300⟩,⟨Z1321,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1321,Z1321⟩,⟨Z2197,(R Z7116 u88 88),Z2197,Z2197⟩,⟨(R u126 Z3306 126),(R (R Z7665 u88 88) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z531,Z5161,Z531,Z531⟩,⟨(R u60 (R u12 Z1429 12) 60),(R (R Z6307 u16 16) u80 80),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u45 Z2336 45),(R Z7334 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3570⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5316 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),Z6735,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2557 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4520,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R Z5607 u63 63) u127 127),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6950,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u113 Z2928 113),(R Z7571 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z349 u103 103),(R Z4840 u8 8),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1349,Z5990,Z1349,Z1349⟩,⟨Z2237,(R Z7180 u104 104),Z2237,Z2237⟩,⟨Z3352,Z7699,Z3352,Z3352⟩⟩,⟨⟨(R u12 Z569 12),(R Z5199 u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1473 29),(R Z6354 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),(R Z7375 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3633⟩,⟨⟨(R Z932 u84 84),(R Z5359 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6784 u16 16) u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z991,(R (R (R Z5407 u63 63) u84 84) u127 127),Z991,Z991⟩,⟨Z1763,(R Z6810 u104 104),Z1763,Z1763⟩,⟨Z2737,(R (R (R Z7479 u16 16) u80 80) u118 118),Z2737,Z2737⟩⟩,⟨⟨Z244,(R (R Z4672 u63 63) u127 127),Z244,Z244⟩,⟨(R Z1197 u88 88),Z5693,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2056 u8 8) u36 36),Z7057,(R (R Z2056 u8 8) u36 36),(R (R Z2056 u8 8) u36 36)⟩,⟨Z3045,Z7616,Z3045,Z3045⟩⟩,⟨⟨(R u12 Z460 12),Z5066,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1390,Z6086,Z1390,Z1390⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7233 u88 88) u118 118),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3462,Z7752,Z3462,Z3462⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5247,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1506 29),(R (R Z6490 u64 64) u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2505 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4250 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1007,(R (R (R Z5487 u63 63) u103 103) u127 127),Z1007,Z1007⟩,⟨(R u100 Z1858 100),(R (R Z6828 u64 64) u88 88),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2836 u103 103),(R Z7501 u88 88),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z288,(R Z4770 u8 8),Z288,Z288⟩,⟨(R Z1226 u8 8),(R (R (R Z5795 u63 63) u103 103) u127 127),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2162,(R (R Z7080 u16 16) u80 80),Z2162,Z2162⟩,⟨(R u60 Z3072 60),(R (R Z7651 u64 64) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z506 u76 76),Z5104,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,(R Z6202 u104 104),Z1414,Z1414⟩,⟨(R u109 Z2318 109),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3531,(R (R Z7803 u104 104) u118 118),Z3531,Z3531⟩⟩,⟨⟨(R Z746 u16 16),(R Z5288 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1564 29),(R Z6601 u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),(R (R (R (R Z7429 u16 16) u80 80) u88 88) u118 118),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4417 u63 63) u127 127),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R Z5560 u103 103),Z1101,Z1101⟩,⟨(R Z1920 u103 103),(R (R Z6933 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2865 u64 64),Z7528,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z318,(R Z4804 u8 8),Z318,Z318⟩,⟨Z1330,(R (R Z5849 u63 63) u127 127),Z1330,Z1330⟩,⟨Z2209,Z7124,Z2209,Z2209⟩,⟨Z3318,(R Z7671 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z555,(R Z5168 u103 103),Z555,Z555⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7341 u88 88),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3579⟩,⟨⟨Z883,(R Z5331 u84 84),Z883,Z883⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6749 u16 16) u80 80),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4551 u63 63) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1154,Z5632,Z1154,Z1154⟩,⟨Z1982,(R (R Z6974 u88 88) u104 104),Z1982,Z1982⟩,⟨(R u60 Z2950 60),(R Z7576 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z380,(R Z4852 u8 8),Z380,Z380⟩,⟨Z1355,(R Z6010 u118 118),Z1355,Z1355⟩,⟨Z2241,(R (R Z7191 u16 16) u80 80),Z2241,Z2241⟩,⟨Z3370,(R (R Z7707 u104 104) u118 118),Z3370,Z3370⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z5207 u63 63) u84 84) u127 127),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1483 29),Z6374,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2412 109),Z7393,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3642⟩,⟨⟨Z941,(R Z5367 u84 84),Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6788 u16 16) u80 80) u118 118),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),(R (R (R (R Z7463 u16 16) u80 80) u104 104) u118 118),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4164,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z995,Z5427,Z995,Z995⟩,⟨(R Z1788 u36 36),Z6814,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2757,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z267,(R (R Z4707 u63 63) u127 127),Z267,Z267⟩,⟨Z1203,Z5720,Z1203,Z1203⟩,⟨(R u109 Z2110 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z3049 u124 124),(R Z7633 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z5072 u63 63) u127 127),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1394,Z6118,Z1394,Z1394⟩,⟨(R u45 Z2300 45),(R Z7266 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3467,(R (R Z7771 u104 104) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z5257 u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),(R Z6514 u118 118),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2509 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4286 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 Z1044 29),(R (R Z5502 u63 63) u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u100 Z1865 100) u104 104),Z6833,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2840,(R Z7506 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z292,(R Z4780 u8 8),Z292,Z292⟩,⟨(R u93 Z1281 93),(R (R Z5806 u63 63) u127 127),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,Z7101,Z2177,Z2177⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7655 u88 88) u118 118),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z510,(R (R Z5126 u63 63) u127 127),Z510,Z510⟩,⟨(R u60 Z1420 60),(R (R Z6234 u16 16) u80 80),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2324 109),(R (R Z7303 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3545,(R (R Z7809 u104 104) u118 118),Z3545,Z3545⟩⟩,⟨⟨Z767,(R (R Z5297 u63 63) u127 127),Z767,Z767⟩,⟨(R u93 Z1581 93),(R Z6614 u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2529 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4428,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1114,Z5573,Z1114,Z1114⟩,⟨Z1937,(R (R Z6937 u16 16) u80 80),Z1937,Z1937⟩,⟨(R (R (R Z2890 u88 88) u104 104) u118 118),Z7546,(R (R (R Z2890 u88 88) u104 104) u118 118),(R (R (R Z2890 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z328,(R Z4815 u8 8),Z328,Z328⟩,⟨Z1337,Z5875,Z1337,Z1337⟩,⟨Z2221,Z7143,Z2221,Z2221⟩,⟨Z3325,(R (R Z7677 u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5177 u63 63) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z6323 u16 16) u80 80),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2362 109),Z7346,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3614⟩,⟨⟨Z906,(R Z5340 u84 84),Z906,Z906⟩,⟨(R (R Z1653 u80 80) u88 88),Z6766,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3824⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4595,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1167,(R (R Z5646 u63 63) u127 127),Z1167,Z1167⟩,⟨Z1996,Z6999,Z1996,Z1996⟩,⟨(R u126 Z2978 126),Z7582,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4869 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1359,Z6034,Z1359,Z1359⟩,⟨(R u12 Z2246 12),(R (R Z7195 u16 16) u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3403,Z7712,Z3403,Z3403⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z5218,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1487 93),Z6394,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2457 u16 16),(R (R Z7400 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3651⟩,⟨⟨Z960,(R (R Z5382 u84 84) u103 103),Z960,Z960⟩,⟨Z1730,Z6793,Z1730,Z1730⟩,⟨Z2628,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z2628,Z2628⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28988 ok28988)
