import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s25070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94563637493795) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 86867056361502) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 1044909887320621064) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040943791)) (node (node (lf 9740061028098481635332) (lf 83572548075544) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1044928033423917192) (lf 8264952088618760306734) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 53331750395977) (lf 135253084520516) (lf 53331750395977) (lf 53331750395977)) (lf 3260675)) (node (node (lf 96216999387275) (lf 109960827142216) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308920467) (lf 1098963530357309448) (lf 16308920467) (lf 16308920467)) (lf 6510321693) (lf 3342663)) (node (node (lf 118207768879239) (lf 6346391615862070296604) (lf 118207768879239) (lf 118207768879239)) (node (lf 1548443) (lf 2097307) (lf 1548443) (lf 1548443)) (lf 1892455) (lf 131952335257712))) (node (node (node (lf 1597579) (lf 1080959575597105187) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855906) (lf 8264925063722461151272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 40136939708425) (lf 6125057700878335901710) (lf 40136939708425) (lf 40136939708425)) (lf 132507124990184)) (node (node (lf 110511187370117) (lf 756691608480841758) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315234853) (lf 8265006135112823734324) (lf 7315234853) (lf 7315234853)) (node (lf 64327135043605) (lf 17181818990) (lf 64327135043605) (lf 64327135043605)) (lf 3211543)) (node (node (lf 79724190736521) (lf 702645110390882328) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 1098963530625744908) (lf 134702591025301) (lf 134702591025301)) (lf 14967038111) (lf 3228003)) (node (node (lf 3825410057) (lf 774704903452196892) (lf 3825410057) (lf 3825410057)) (node (lf 12953559197) (lf 1062940781927301158) (lf 12953559197) (lf 12953559197)) (lf 16040911047) (lf 1008889885857439768))) (node (node (node (lf 10000343173) (lf 109956263641123) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1008898681950863400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047028745) (lf 6125057705276382412822) (lf 7047028745) (lf 7047028745)) (lf 974935)) (node (node (lf 2885804043) (lf 1008898685172187176) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 963875879145603136) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510272597) (lf 8707755005684329529380) (lf 6510272597) (lf 6510272597)) (lf 3211559)) (node (node (lf 29139004497941) (lf 6641602569237720039448) (lf 29139004497941) (lf 29139004497941)) (node (lf 855785096216887446) (lf 738675560972320788) (lf 855785096216887446) (lf 855785096216887446)) (lf 1876163) (lf 3482023)) (node (node (lf 1269899) (lf 8265006121918684200988) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 1071964473856475204) (lf 12953575599) (lf 12953575599)) (lf 1080992019110461640) (lf 756694358199435294))) (node (node (node (lf 4764852231) (lf 123151745450019) (lf 4764852231) (lf 4764852231)) (node (lf 3825541129) (lf 900814488574951468) (lf 3825541129) (lf 3825541129)) (node (lf 59928551710733) (lf 101166210285606) (lf 59928551710733) (lf 59928551710733)) (lf 140753327849660)) (node (node (lf 95117487743115) (lf 1008901983707070510) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834159) (lf 1080981565829988436) (lf 7583834159) (lf 7583834159)) (lf 598041) (lf 3350935)) (node (node (lf 810731505810817156) (lf 8265006119719660945432) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622761) (lf 85222218137622) (lf 12416622761) (lf 12416622761)) (lf 7315693637) (lf 94568939913260)) (node (node (lf 52228882882575) (lf 6641602572536254922782) (lf 52228882882575) (lf 52228882882575)) (node (lf 581699) (lf 17181139024) (lf 581699) (lf 581699)) (lf 132507057873069) (lf 900827139132686376)))) (node (node (node (node (lf 155659) (lf 1080958476085649452) (lf 155659) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1080950779504394270) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027664485213765386246) (lf 9395896332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7584211053)) (node (node (lf 9740205152083657170950) (lf 711654512695427100) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 90068884478223274941366282) (lf 8265006131814288850990) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271053890756680) (lf 135253218738246) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 3547567)) (node (node (lf 9731956871) (lf 9664364620) (lf 9731956871) (lf 9731956871)) (node (lf 31339638464533) (lf 698139315498287116) (lf 31339638464533) (lf 31339638464533)) (lf 1843421) (lf 3375445)) (node (node (lf 10671546503) (lf 711654508668895260) (lf 10671546503) (lf 10671546503)) (node (lf 1466539) (lf 891802896575283236) (lf 1466539) (lf 1466539)) (lf 7047274535) (lf 756694357796782104))) (node (node (node (lf 1089541) (lf 98966985867316) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 810740297004122152) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 8560027918612425900046) (lf 7047028807) (lf 7047028807)) (lf 1990771)) (node (node (lf 110512261177481) (lf 900806796556959774) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884109) (lf 98961684267060) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839052823) (lf 7305658340891777351716) (lf 5839052823) (lf 5839052823)) (lf 3440925)) (node (node (lf 9731948680) (lf 6420178589958019465240) (lf 9731948680) (lf 9731948680)) (node (lf 9002857885867424759956) (lf 10403037198) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1585320401457348688) (lf 3309929)) (node (node (lf 828746454143238280) (lf 783712102170083356) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548469) (lf 140748629696550) (lf 1548469) (lf 1548469)) (lf 15503777959) (lf 1080971123154092056))) (node (node (node (lf 11074117765) (lf 1080973874818842696) (lf 11074117765) (lf 11074117765)) (node (lf 3825541159) (lf 6641611587432091074604) (lf 3825541159) (lf 3825541159)) (node (lf 128106595131529) (lf 8560027923010472411158) (lf 128106595131529) (lf 128106595131529)) (lf 7986913385)) (node (node (lf 13624270987) (lf 864785696119324716) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 8855446067257749012544) (lf 131403384938639) (lf 131403384938639)) (node (lf 712777) (lf 8560118003799113007142) (lf 712777) (lf 712777)) (lf 3244331)) (node (node (lf 46731190509573) (lf 8264916047727113371672) (lf 46731190509573) (lf 46731190509573)) (node (lf 1107989974287171734) (lf 891797948303196180) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 1892547) (lf 3219847)) (node (node (lf 10478164998020038606868) (lf 8265042150715703230492) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819226783) (lf 108862053679174) (lf 12819226783) (lf 12819226783)) (lf 1080992019110232232) (lf 864777994370547742))) (node (node (node (lf 9597689991) (lf 1080981571400237142) (lf 9597689991) (lf 9597689991)) (node (lf 101716168335525) (lf 963864884029259820) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 135251071254566) (lf 59928551661581) (lf 59928551661581)) (lf 210014103650366)) (node (node (lf 95118293082253) (lf 98965710798900) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834153) (lf 698139315229851656) (lf 7583834153) (lf 7583834153)) (lf 1810635) (lf 3522881)) (node (node (lf 47830836387863) (lf 8855337958876459368472) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 1107970730551590934) (lf 12416524441) (lf 12416524441)) (lf 6778560549) (lf 107214061830190)) (node (node (lf 999886538786652302) (lf 6641611579735509680158) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630403) (lf 1099009161364930670) (lf 1630403) (lf 1630403)) (lf 16175177901) (lf 1008898681950724136)))) (node (node (node (node (lf 1204357) (lf 900815593925050414) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 6641602578033813061672) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512007) (lf 1062926485121794060) (lf 13490512007) (lf 13490512007)) (lf 7584194665)) (node (node (lf 110510650499207) (lf 810733704497758236) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452171) (lf 1008901980485681198) (lf 11745452171) (lf 11745452171)) (node (lf 16309182611) (lf 15972810832) (lf 16309182611) (lf 16309182611)) (lf 3293449)) (node (node (lf 96217938911371) (lf 117657408553044) (lf 96217938911371) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 747682759690207244) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 794719) (lf 3539291)) (node (node (lf 1253401) (lf 756690504405811228) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 1098968479434702884) (lf 4362575925) (lf 4362575925)) (lf 7986798663) (lf 783715955561054232))) (node (node (node (lf 4630585349) (lf 900825489529700416) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 8265006128515753967656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729796874309) (lf 107762072190996) (lf 57729796874309) (lf 57729796874309)) (lf 16577880275)) (node (node (lf 7379454313395251101828) (lf 1080950781652107294) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763674252) (lf 8265105214304626065460) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 122609976533143) (lf 8560118002699601379364) (lf 122609976533143) (lf 122609976533143)) (lf 3490079)) (node (node (lf 12013707411) (lf 711652309645639704) (lf 12013707411) (lf 12013707411)) (node (lf 12416606375) (lf 882790748645785614) (lf 12416606375) (lf 12416606375)) (lf 17181712604) (lf 3244397)) (node (node (lf 101165338640520) (lf 810733699934355484) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564735) (lf 1044936279022436408) (lf 1564735) (lf 1564735)) (lf 7584161833) (lf 900827138327379996))) (node (node (node (lf 13221798021) (lf 117660831105100) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999399) (lf 7084360466799689891884) (lf 57728185999399) (lf 57728185999399)) (node (lf 127556839325832) (lf 108862657576996) (lf 127556839325832) (lf 127556839325832)) (lf 958569)) (node (node (lf 42333143932939) (lf 963864887921655852) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664260750) (lf 8855401035659521736776) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 794709) (lf 1044942872669454404) (lf 794709) (lf 794709)) (lf 3244337)) (node (node (lf 99516339626131) (lf 7895990173451506008088) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543157) (lf 1107970730417373204) (lf 4362543157) (lf 4362543157)) (lf 1925283) (lf 3408255)) (node (node (lf 121506572181645) (lf 1008892084881096732) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197728441) (lf 1098987171132375110) (lf 141300197728441) (lf 141300197728441)) (lf 16040960235) (lf 963877533244899358))) (node (node (node (lf 10134610055) (lf 711652313672171544) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160359) (lf 1008900880974118956) (lf 128105521160359) (lf 128105521160359)) (node (lf 16040648847) (lf 130854232637496) (lf 16040648847) (lf 16040648847)) (lf 17248821441)) (node (node (lf 774704907479523466) (lf 1080962876280012852) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1369155863667130408) (lf 747682759421771784) (lf 1369155863667130408) (lf 1369155863667130408)) (lf 1826971) (lf 3227973)) (node (node (lf 10256777031044749778950) (lf 1080947480969445400) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 106115288604825) (lf 12349300792) (lf 106115288604825) (lf 106115288604825)) (lf 15638241445) (lf 109964250185800)) (node (node (lf 303139) (lf 8264925058224903012382) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 91268592222216) (lf 46734412161093) (lf 46734412161093)) (lf 7584210991) (lf 810742501865848876)))) (node (node (node (node (lf 1335431) (lf 963877534318641198) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 8264916056523206393896) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 6051207674188580175886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 141303419363565)) (node (node (lf 84122371432581) (lf 85771571331100) (lf 84122371432581) (lf 84122371432581)) (node (lf 3020251173) (lf 8265105211006091182126) (lf 3020251173) (lf 3020251173)) (node (lf 7852433477) (lf 135255500439656) (lf 7852433477) (lf 7852433477)) (lf 3162383)) (node (node (lf 10671480967) (lf 1080981567977685078) (lf 10671480967) (lf 10671480967)) (node (lf 134702322573477) (lf 85221547048972) (lf 134702322573477) (lf 134702322573477)) (lf 778271) (lf 3490145)) (node (node (lf 1677910025) (lf 6420241642551826022428) (lf 1677910025) (lf 1677910025)) (node (lf 4094074909) (lf 882796796832153638) (lf 4094074909) (lf 4094074909)) (lf 16577798375) (lf 89620398833688))) (node (node (node (lf 2483200005) (lf 963875879145463872) (lf 2483200005) (lf 2483200005)) (node (lf 15503532199) (lf 92364614500392) (lf 15503532199) (lf 15503532199)) (node (lf 57729259970569) (lf 90170020102166) (lf 57729259970569) (lf 57729259970569)) (lf 16443662517)) (node (node (lf 1138699) (lf 900812294115098664) (lf 1138699) (lf 1138699)) (node (lf 7449468967) (lf 7896107289032050409536) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568553951382) (lf 8707745998485074772004) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227941)) (node (node (lf 1220629) (lf 7084306412609045069848) (lf 1220629) (lf 1220629)) (node (lf 16577405095) (lf 1071941932995690510) (lf 16577405095) (lf 16577405095)) (lf 827427) (lf 3244399)) (node (node (lf 253979) (lf 8855247889082935050268) (lf 253979) (lf 253979)) (node (lf 4228243487) (lf 891820488761327684) (lf 4228243487) (lf 4228243487)) (lf 132506789404841) (lf 1008895937198424092))) (node (node (node (lf 2617319431) (lf 131952334995532) (lf 2617319431) (lf 2617319431)) (node (lf 7046766629) (lf 8264952087519248678956) (lf 7046766629) (lf 7046766629)) (node (lf 1663115) (lf 130852890460196) (lf 1663115) (lf 1663115)) (lf 17248985325)) (node (node (lf 9887652997285959254020) (lf 900815592649981998) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362461229) (lf 131948912214092) (lf 4362461229) (lf 4362461229)) (lf 696345) (lf 3424565)) (node (node (lf 99516339626117) (lf 8264952076524132401176) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543145) (lf 747682760361295894) (lf 4362543145) (lf 4362543145)) (lf 7315726437) (lf 89620667826204)) (node (node (lf 990895282651873420) (lf 7379454321087469649950) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 140750441922748) (lf 129752774836304) (lf 140750441922748) (lf 140750441922748)) (lf 1071986469458493610) (lf 878296496611885096))) (node (node (node (lf 13355901063) (lf 810731505474502680) (lf 13355901063) (lf 13355901063)) (node (lf 128104447385737) (lf 8855446056262632734764) (lf 128104447385737) (lf 128104447385737)) (node (lf 130855441318030) (lf 108864805060676) (lf 130855441318030) (lf 130855441318030)) (lf 3187075)) (node (node (lf 25840603750411) (lf 963875883037933632) (lf 25840603750411) (lf 25840603750411)) (node (lf 12148170899) (lf 85221278613512) (lf 12148170899) (lf 12148170899)) (lf 999920077649821850) (lf 3211591)) (node (node (lf 87421443301511) (lf 8265105198911463276568) (lf 87421443301511) (lf 87421443301511)) (node (lf 11584834534455200006170) (lf 15570526312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 16443547845) (lf 123154966773795)) (node (node (lf 1351843) (lf 864777994974527518) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 135249057988616) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507192090799) (lf 900814488306475052))))) (node (node (node (node (node (lf 90119) (lf 963864889196724268) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 1008893184392658974) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026930679425286276) (lf 6051207673089068548108) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040911023)) (node (node (lf 9740205143286557491204) (lf 963853892805378072) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1044936279962468488) (lf 8855247898978539700270) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192781) (lf 17181474884) (lf 62128917192781) (lf 62128917192781)) (lf 3293443)) (node (node (lf 9731956875) (lf 963880281084444744) (lf 9731956875) (lf 9731956875)) (node (lf 1482805) (lf 1107970729612066824) (lf 1482805) (lf 1482805)) (lf 6241820749) (lf 3178833)) (node (node (lf 14429659287) (lf 6420178592157042720796) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 747687708499165220) (lf 1564851) (lf 1564851)) (lf 7449944167) (lf 131954482741360))) (node (node (node (lf 1335443) (lf 1080959579020197934) (lf 1335443) (lf 1335443)) (node (lf 8412490009117514285188) (lf 8855220874082240544808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 6789140487533087719438) (lf 5436416071) (lf 5436416071)) (lf 140753663541484)) (node (node (lf 110512261111941) (lf 774706006990356510) (lf 110512261111941) (lf 110512261111941)) (node (lf 7315234829) (lf 900818886621462580) (lf 7315234829) (lf 7315234829)) (node (lf 102762974726246480931749908) (lf 135256305746036) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3277079)) (node (node (lf 79724123619464) (lf 8264843990133075312664) (lf 79724123619464) (lf 79724123619464)) (node (lf 134702322458773) (lf 1107970729880502284) (lf 134702322458773) (lf 134702322458773)) (lf 1826975) (lf 3178857)) (node (node (lf 84122774184073) (lf 8264916049926136627228) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581245) (lf 1071947981182058534) (lf 1581245) (lf 1581245)) (lf 16040911015) (lf 1008889885857701912))) (node (node (node (lf 11074084997) (lf 109964249628744) (lf 11074084997) (lf 11074084997)) (node (lf 1384489) (lf 1080956277062533160) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 6789140491931134230550) (lf 128106595147973) (lf 128106595147973)) (lf 16577880279)) (node (node (lf 9597722763) (lf 1080956279210246184) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1008911876090396736) (lf 131403384971431) (lf 131403384971431)) (node (lf 712789) (lf 9002902910864219226148) (lf 712789) (lf 712789)) (lf 3227943)) (node (node (lf 46731190542357) (lf 7379472332187444281368) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287270054) (lf 747682760227078164) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 1876131) (lf 3252619)) (node (node (lf 33537050976269) (lf 8855301932278463594524) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953575583) (lf 1098986071620747332) (lf 12953575583) (lf 12953575583)) (lf 1080992019110461608) (lf 774708756708950046))) (node (node (node (lf 2617434119) (lf 123151745450051) (lf 2617434119) (lf 2617434119)) (node (lf 7046897705) (lf 900814489111822380) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162629) (lf 11140726822) (lf 59928820162629) (lf 59928820162629)) (lf 134156258083004)) (node (node (lf 95118293049483) (lf 1080959577745129518) (lf 95118293049483) (lf 95118293049483)) (node (lf 4362444841) (lf 1080987063388209236) (lf 4362444841) (lf 4362444841)) (lf 12765570287955020955674) (lf 3375425)) (node (node (lf 810733704834072708) (lf 900803493458673688) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416622745) (lf 1044920335768289302) (lf 12416622745) (lf 12416622745)) (lf 7315693605) (lf 94567664214060)) (node (node (lf 10551960982613777399830) (lf 774706002963824670) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 614467) (lf 1062977065811017832) (lf 614467) (lf 614467)) (lf 15906726061) (lf 107213658619944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810743601377476654) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 8265105202209998159902) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736542807803314182) (lf 129751768203276) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129856913489)) (node (node (lf 9740205152083657170948) (lf 756690508969213980) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745468587) (lf 900815588086579246) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 17181491270) (lf 5839167571) (lf 5839167571)) (lf 3178761)) (node (node (lf 96217938927759) (lf 117657408553036) (lf 96217938927759) (lf 96217938927759)) (node (lf 64325255864357) (lf 698140415009931276) (lf 64325255864357) (lf 64325255864357)) (lf 15101304989) (lf 3359067)) (node (node (lf 14429708439) (lf 7895918118056491204636) (lf 14429708439) (lf 14429708439)) (node (lf 1466523) (lf 1044925283906158628) (lf 1466523) (lf 1466523)) (lf 7986864231) (lf 878294296514854936))) (node (node (node (lf 872488965) (lf 1008905279020367907) (lf 872488965) (lf 872488965)) (node (lf 10846892702916925472774) (lf 810740297540993064) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 4899528713) (lf 9002749776382260445198) (lf 4899528713) (lf 4899528713)) (lf 7986913395)) (node (node (lf 110512261243017) (lf 86871082958878) (lf 110512261243017) (lf 110512261243017)) (node (lf 846771849111306380) (lf 963869282075836468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7986667543) (lf 8560036937906308562980) (lf 7986667543) (lf 7986667543)) (lf 3490077)) (node (node (lf 9731932296) (lf 6641539518842936737816) (lf 9731932296) (lf 9731932296)) (node (lf 9002839869819446395028) (lf 738675560569667598) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15101313244) (lf 3342697)) (node (node (lf 84122707067016) (lf 783712102706954268) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 882806692436803640) (lf 12684992669) (lf 12684992669)) (lf 1908841) (lf 878294296783290396))) (node (node (node (lf 13221601413) (lf 10939433036) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 7379481350381815316524) (lf 2751782921) (lf 2751782921)) (node (lf 127556839325892) (lf 91270471270436) (lf 127556839325892) (lf 127556839325892)) (lf 974965)) (node (node (lf 7453250302387237781643) (lf 900814493138354220) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 109956800544840) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839069209) (lf 1153049059096592422) (lf 5839069209) (lf 5839069209)) (lf 3457327)) (node (node (lf 46732801187861) (lf 8855211858086892765208) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989973884518550) (lf 85222083919892) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1892515) (lf 3416479)) (node (node (lf 10478164998020038606860) (lf 85767544733724) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 1044943975603830854) (lf 1581121) (lf 1581121)) (lf 1080992018976014504) (lf 900827138461597726))) (node (node (node (lf 10134560903) (lf 1080987063388209187) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 1008900880974053420) (lf 92919941079177) (lf 92919941079177)) (node (lf 13624729743) (lf 17181229094) (lf 13624729743) (lf 13624729743)) (lf 1720439936224313406)) (node (node (lf 95118293049477) (lf 98965710864436) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369129474180087848) (lf 698140414741495816) (lf 1369129474180087848) (lf 1369129474180087848)) (lf 1810587) (lf 3547567)) (node (node (lf 10256524826167014998022) (lf 83568521478168) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115288703145) (lf 140747891458070) (lf 106115288703145) (lf 106115288703145)) (lf 15906709733) (lf 105564056191040)) (node (node (lf 999903581552459926) (lf 7379481342685233922078) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1663171) (lf 1108016360619688046) (lf 1663171) (lf 1663171)) (lf 15906676909) (lf 1080956280485314600)))) (node (node (node (node (lf 1335429) (lf 900827139535339566) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 7379472340983537303592) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 1071933684510752780) (lf 118210990497927) (lf 118210990497927)) (lf 7584194641)) (node (node (lf 92919001325703) (lf 864776900026302492) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772016811) (lf 1080959575597350958) (lf 15772016811) (lf 15772016811)) (node (lf 1089988771729391762) (lf 16509747280) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 3326217)) (node (node (lf 10671480971) (lf 123154966773844) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 828747552983023628) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510338079) (lf 3318163)) (node (node (lf 13745439023113) (lf 756690504942682140) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 1107975678689460260) (lf 4362575917) (lf 4362575917)) (lf 7986798631) (lf 878297595049787416))) (node (node (node (lf 1409392645) (lf 105564055633984) (lf 1409392645) (lf 1409392645)) (node (lf 11745435815) (lf 900812289551695912) (lf 11745435815) (lf 11745435815)) (node (lf 44535120437257) (lf 134150351650836) (lf 44535120437257) (lf 44535120437257)) (lf 1108019665060905138)) (node (node (lf 7379454317793297612932) (lf 774711504548495400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763625100) (lf 8855401024664405458996) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 135804116066455) (lf 9076626836764408348708) (lf 135804116066455) (lf 135804116066455)) (lf 3522847)) (node (node (lf 14161191059) (lf 8264852997332330070040) (lf 14161191059) (lf 14161191059)) (node (lf 16577405107) (lf 891797947900542990) (lf 16577405107) (lf 16577405107)) (lf 843877) (lf 3309933)) (node (node (lf 101165338624136) (lf 810733700471226396) (lf 101165338624136) (lf 101165338624136)) (node (lf 4362592303) (lf 1071957876786708536) (lf 4362592303) (lf 4362592303)) (lf 7047028777) (lf 89620667269148))) (node (node (node (lf 1105927) (lf 123151745384483) (lf 1105927) (lf 1105927)) (node (lf 57727112241161) (lf 7379508371979579588652) (lf 57727112241161) (lf 57727112241161)) (node (lf 127556839309448) (lf 11006509092) (lf 127556839309448) (lf 127556839309448)) (lf 7852597305)) (node (node (lf 24740957888517) (lf 1008900884195442732) (lf 24740957888517) (lf 24740957888517)) (node (lf 1071961176664227982) (lf 8855446071655795523656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510256153) (lf 1062957271447371844) (lf 6510256153) (lf 6510256153)) (lf 3309873)) (node (node (lf 86321931657349) (lf 8264925054926368129048) (lf 86321931657349) (lf 86321931657349)) (node (lf 31339638497305) (lf 140747891441684) (lf 31339638497305) (lf 31339638497305)) (lf 1990851) (lf 3473791)) (node (node (lf 846763051944411276) (lf 1080949679992766492) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115624304824) (lf 1107994370387132486) (lf 106115624304824) (lf 106115624304824)) (lf 15906726059) (lf 1008893184392585246))) (node (node (node (lf 11208351879) (lf 756688309945958424) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 1080958476085788716) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040845455) (lf 134152767569976) (lf 16040845455) (lf 16040845455)) (lf 141303419248833)) (node (node (lf 774704907278172292) (lf 900825488254632000) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 828747552714588168) (lf 1466419) (lf 1466419)) (lf 1728715) (lf 3293509)) (node (node (lf 87421443301523) (lf 963853888913047576) (lf 87421443301523) (lf 87421443301523)) (node (lf 864792845361676440) (lf 13154607172) (lf 864792845361676440) (lf 864792845361676440)) (lf 16443613413) (lf 10939924556)) (node (node (lf 319523) (lf 8855220868584682405918) (lf 319523) (lf 319523)) (node (lf 97926090784102505085681668) (lf 101164197019656) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7449927727) (lf 810742495423397932)))) (node (node (node (node (lf 1597575) (lf 1008901980485435427) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 8855211866882985787432) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 90169483231246) (lf 1646665) (lf 1646665)) (lf 141303419363561)) (node (node (lf 92918464454789) (lf 963856091828633628) (lf 92918464454789) (lf 92918464454789)) (node (lf 3020251149) (lf 8855446057362144362542) (lf 3020251149) (lf 3020251149)) (node (lf 5704818709) (lf 17181769832) (lf 5704818709) (lf 5704818709)) (lf 3211535)) (node (node (lf 11745222791) (lf 1080987065535823968) (lf 11745222791) (lf 11745222791)) (node (lf 103916265447573) (lf 1044920335097200652) (lf 103916265447573) (lf 103916265447573)) (lf 1843423) (lf 3514795)) (node (node (lf 3825410071) (lf 6641602571436743295004) (lf 3825410071) (lf 3825410071)) (node (lf 4094009373) (lf 891803996086911014) (lf 4094009373) (lf 4094009373)) (lf 15638257863) (lf 83568521404440))) (node (node (node (lf 4630683653) (lf 1008911880586788928) (lf 4630683653) (lf 4630683653)) (node (lf 11745419399) (lf 1008898681950797864) (lf 11745419399) (lf 11745419399)) (node (lf 7047094345) (lf 108861718052886) (lf 7047094345) (lf 7047094345)) (lf 16443547829)) (node (node (lf 1006739467) (lf 92368641032232) (lf 1006739467) (lf 1006739467)) (node (lf 7449468943) (lf 8265042170506912530496) (lf 7449468943) (lf 7449468943)) (node (lf 1108003719927611542) (lf 9002893903664964468772) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3309861)) (node (node (lf 15944596496403) (lf 7379454317788934766616) (lf 15944596496403) (lf 15944596496403)) (node (lf 16577405079) (lf 1107970730014720014) (lf 16577405079) (lf 16577405079)) (lf 106994141370981130044981282) (lf 3285391)) (node (node (lf 1286299) (lf 864776895462899740) (lf 1286299) (lf 1286299)) (node (lf 516143) (lf 107762542051396) (lf 516143) (lf 516143)) (lf 132506789388489) (lf 1008892084880957468))) (node (node (node (lf 4764803079) (lf 131954482479180) (lf 4764803079) (lf 4764803079)) (node (lf 31338833158153) (lf 8855247897879028072492) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921925) (lf 134151425392676) (lf 44535388921925) (lf 44535388921925)) (lf 17248985309)) (node (node (lf 9887797121270128132100) (lf 95667175915566) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583686701) (lf 1008923970718318668) (lf 7583686701) (lf 7583686701)) (lf 794697) (lf 3359035)) (node (node (lf 6641530511650192507012) (lf 864774696439644184) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543129) (lf 828747553654112278) (lf 4362543129) (lf 4362543129)) (lf 7852597349) (lf 107212988088350)) (node (node (lf 8117414155484147122316) (lf 756691604454309918) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140750441922744) (lf 130852286480464) (lf 140750441922744) (lf 140750441922744)) (lf 1941613) (lf 783718705078321192))) (node (node (node (lf 13356032135) (lf 864774701003046936) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 7084360467899201519662) (lf 128105521160329) (lf 128105521160329)) (node (lf 130856783528078) (lf 13153992772) (lf 130856783528078) (lf 130856783528078)) (lf 3195139)) (node (node (lf 25840603750407) (lf 1008911879311720512) (lf 25840603750407) (lf 25840603750407)) (node (lf 16308936883) (lf 1044920334828765192) (lf 16308936883) (lf 16308936883)) (lf 1810525) (lf 3227975)) (node (node (lf 10671562903) (lf 8855401009271242670104) (lf 10671562903) (lf 10671562903)) (node (lf 1564861) (lf 15838961772) (lf 1564861) (lf 1564861)) (lf 16443547813) (lf 123154966773827)) (node (node (lf 1368227) (lf 864777995511398430) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 17180983304) (lf 125907571875973) (lf 125907571875973)) (lf 16175194343) (lf 900827139401121836))))) (node (node (node (node (node (lf 155655) (lf 1008900880973791267) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 963857187447930910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125357547602052) (lf 90169349013516) (lf 125357547602052) (lf 125357547602052)) (lf 1080995317913796782)) (node (node (lf 9740205152082650513412) (lf 1008889889079164952) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1044936279962452104) (lf 7379562416274619760686) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62128917192777) (lf 13288210502) (lf 62128917192777) (lf 62128917192777)) (lf 3350935)) (node (node (lf 87420906365063) (lf 1008916277358231624) (lf 87420906365063) (lf 87420906365063)) (node (lf 31339638579237) (lf 140747891343368) (lf 31339638579237) (lf 31339638579237)) (lf 6241820701) (lf 3211601)) (node (node (lf 10671546515) (lf 6641539521041959993372) (lf 10671546515) (lf 10671546515)) (node (lf 1564843) (lf 828752501791981604) (lf 1564843) (lf 1564843)) (lf 7986815079) (lf 734172511369134104))) (node (node (node (lf 1597587) (lf 1080959575597277230) (lf 1597587) (lf 1597587)) (node (lf 8412526037914533249156) (lf 7084360464600666636328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729796874311) (lf 7231862345302922264590) (lf 57729796874311) (lf 57729796874311)) (lf 140753663541480)) (node (node (lf 92919001391241) (lf 783713206245113886) (lf 92919001391241) (lf 92919001391241)) (node (lf 59926403915789) (lf 900818887158333492) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 17181884534) (lf 1761367) (lf 1761367)) (lf 3375389)) (node (node (lf 79724123619464) (lf 6198817661073102192664) (lf 79724123619464) (lf 79724123619464)) (node (lf 6936804533563976614036) (lf 140747891376140) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1843297) (lf 3211625)) (node (node (lf 101715094462601) (lf 8855211860285916020764) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 1098969578946330662) (lf 12685058221) (lf 12685058221)) (lf 16577781959) (lf 1008913529116033048))) (node (node (node (lf 13221568645) (lf 963880284506996808) (lf 13221568645) (lf 13221568645)) (node (lf 2751782949) (lf 8265105207707556298792) (lf 2751782949) (lf 2751782949)) (node (lf 110514274869385) (lf 7231862349700968775702) (lf 110514274869385) (lf 110514274869385)) (lf 16577781975)) (node (node (lf 13624254603) (lf 783720902826508332) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971407) (lf 1080969471202066496) (lf 131403384971407) (lf 131403384971407)) (node (lf 794711) (lf 9076689887159191650340) (lf 794711) (lf 794711)) (lf 3309863)) (node (node (lf 46732801155093) (lf 774702703892070424) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287270038) (lf 828747553519894548) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1925351) (lf 3449251)) (node (node (lf 10478020865789331144716) (lf 900805692481929244) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564847) (lf 1107993270875504708) (lf 1564847) (lf 1564847)) (lf 8855486620552901755048) (lf 878297595452440606))) (node (node (node (lf 4764917767) (lf 123158389325908) (lf 4764917767) (lf 4764917767)) (node (lf 7046766601) (lf 8855337969871575646252) (lf 7046766601) (lf 7046766601)) (node (lf 44535388872717) (lf 127554489745446) (lf 44535388872717) (lf 44535388872717)) (lf 210014640652382)) (node (node (lf 86321394720901) (lf 864790094165835828) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583670313) (lf 8855446079352376918102) (lf 7583670313) (lf 7583670313)) (lf 1827037) (lf 3408193)) (node (node (lf 810733705035423876) (lf 900803493995544600) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 12953526441) (lf 1071941933532561430) (lf 12953526441) (lf 12953526441)) (lf 7852564549) (lf 107213927612460)) (node (node (lf 10551960982613777399822) (lf 7895981169550786134046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 680003) (lf 1071984265065775208) (lf 680003) (lf 680003)) (lf 16175177957) (lf 107213658685480)))) (node (node (node (node (lf 1106053) (lf 864786796906020910) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 8855446048566051340318) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 135249326424076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584211049)) (node (node (lf 84122371432583) (lf 774704907478728732) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 900815588623450158) (lf 11611234443) (lf 11611234443)) (node (lf 16309215443) (lf 15570108496) (lf 16309215443) (lf 16309215443)) (lf 3211529)) (node (node (lf 10671497359) (lf 123154966773836) (lf 10671497359) (lf 10671497359)) (node (lf 64325255864341) (lf 10403020812) (lf 64325255864341) (lf 64325255864341)) (lf 1810589) (lf 3391835)) (node (node (lf 14429642887) (lf 8264852999531353325596) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 1062939682415673380) (lf 1400987) (lf 1400987)) (lf 7449927751) (lf 774708756306296856))) (node (node (node (lf 1409359877) (lf 1008905279020490804) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8264952085320225423400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 90169885884436) (lf 57729259986953) (lf 57729259986953)) (lf 16577896691)) (node (node (lf 6198790635083801870468) (lf 963857191340261406) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763674276) (lf 1008905279020630068) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426780905495) (lf 7231952429390097743908) (lf 65426780905495) (lf 65426780905495)) (lf 3359007)) (node (node (lf 1543675923) (lf 7084261376612771282968) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 747682759824424974) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 140752589668572) (lf 3178861)) (node (node (lf 101165338640532) (lf 8264925057125391384604) (lf 101165338640532) (lf 101165338640532)) (node (lf 1548461) (lf 891813891691561016) (lf 1548461) (lf 1548461)) (lf 7584161895) (lf 783715955829489692))) (node (node (node (lf 11074183301) (lf 5637767235) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 783720898263105580) (lf 7046766631) (lf 7046766631)) (node (lf 110514207752328) (lf 101166076067876) (lf 110514207752328) (lf 110514207752328)) (lf 974953)) (node (node (lf 1155085) (lf 94567664287788) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 963880277192114248) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 712729) (lf 891820483728162884) (lf 712729) (lf 712729)) (lf 3178801)) (node (node (lf 86321931657363) (lf 7084333434206809341976) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515577) (lf 1044920335634071572) (lf 1515577) (lf 1515577)) (lf 1990891) (lf 3359103)) (node (node (lf 85837127663780156267462668) (lf 1008892084881031196) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702584) (lf 1062958374113345606) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449976939) (lf 107212987531294))) (node (node (node (lf 11208302727) (lf 1080987063388209219) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 1080958476085723180) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040681615) (lf 12348686392) (lf 16040681615) (lf 16040681615)) (lf 17248952545)) (node (node (lf 702640716170477700) (lf 963869285968166964) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1369155862459154472) (lf 10402988040) (lf 1369155862459154472) (lf 1369155862459154472)) (lf 1827027) (lf 3178821)) (node (node (lf 10256777031044749778962) (lf 963853888912982040) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 106115288703129) (lf 11007123492) (lf 106115288703129) (lf 106115288703129)) (lf 16443580645) (lf 105562780491840)) (node (node (lf 999903581552459918) (lf 783713201681711134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1728707) (lf 140753461534830) (lf 1728707) (lf 1728707)) (lf 1080994218402152620) (lf 783720904101576748)))) (node (node (node (node (lf 1597573) (lf 95668450983982) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 774711499985092648) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503909063) (lf 140746884251660) (lf 15503909063) (lf 15503909063)) (lf 7584161873)) (node (node (lf 110511187370119) (lf 900805697045331996) (lf 110511187370119) (lf 110511187370119)) (node (lf 8633859947400709554314) (lf 963865983540953134) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933445) (lf 2097232) (lf 5704933445) (lf 5704933445)) (lf 3195149)) (node (node (lf 11745222795) (lf 131951059927124) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593222676) (lf 882790748511567884) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 778327) (lf 3375457)) (node (node (lf 1677910037) (lf 8264898035527627112476) (lf 1677910037) (lf 1677910037)) (node (lf 4362575901) (lf 140748495478820) (lf 4362575901) (lf 4362575901)) (lf 6912794663) (lf 810737553325326360))) (node (node (node (lf 2483134469) (lf 105564055699520) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 7896107275837910876200) (lf 96218610196615) (lf 96218610196615)) (node (lf 7047028805) (lf 135249863294996) (lf 7047028805) (lf 7047028805)) (lf 2007157)) (node (node (lf 7379454317793767399558) (lf 783718703803252776) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1433647) (lf 8855446060660679245876) (lf 1433647) (lf 1433647)) (node (lf 1108007568553951430) (lf 7305793448880598712356) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3178789)) (node (node (lf 14161207443) (lf 8855148807692109463576) (lf 14161207443) (lf 14161207443)) (node (lf 12819308711) (lf 85221681266702) (lf 12819308711) (lf 12819308711)) (lf 876645) (lf 3342701)) (node (node (lf 1269787) (lf 7896017197248293535772) (lf 1269787) (lf 1269787)) (node (lf 4362592287) (lf 1098979474550980664) (lf 4362592287) (lf 4362592287)) (lf 108807456308923179341512744) (lf 107212853313564))) (node (node (node (lf 1006706695) (lf 123156241842252) (lf 1006706695) (lf 1006706695)) (node (lf 3825541157) (lf 810742496027377708) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 127554355527716) (lf 1663051) (lf 1663051)) (lf 958521)) (node (node (lf 42333143932933) (lf 1080958478233501740) (lf 42333143932933) (lf 42333143932933)) (node (lf 8781505959233624260750) (lf 117653516222540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 696393) (lf 3162419)) (node (node (lf 99516339658901) (lf 7084360455804573614104) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639465) (lf 10403102742) (lf 3825639465) (lf 3825639465)) (lf 1990819) (lf 3506559)) (node (node (lf 990878240020267148) (lf 8265105201110486532124) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231151800) (lf 140750777180230) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943819) (lf 1080971123556745246))) (node (node (node (lf 13355835527) (lf 774702708455473176) (lf 13355835527) (lf 13355835527)) (node (lf 101716168319113) (lf 8265105209906579554348) (lf 101716168319113) (lf 101716168319113)) (node (lf 130856783528134) (lf 135252279214136) (lf 130856783528134) (lf 130856783528134)) (lf 141303352131776)) (node (node (lf 774704907479523460) (lf 105562780565568) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11289920812058490978322) (lf 882790748243132424) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 1728667) (lf 3342661)) (node (node (lf 10268893331) (lf 1008889885857841176) (lf 10268893331) (lf 10268893331)) (node (lf 499755) (lf 13288824902) (lf 499755) (lf 499755)) (lf 15906676933) (lf 13087408204)) (node (node (lf 352291) (lf 810734799982854174) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 9127460872) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13503521126143666995246) (lf 864785697394393132)))) (node (node (node (node (lf 1204363) (lf 1008901984982138926) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 7379481348182792060968) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453701) (lf 107761669537806) (lf 44535120453701) (lf 44535120453701)) (lf 141303419347177)) (node (node (lf 110510650499205) (lf 1008892088102420508) (lf 110510650499205) (lf 110510650499205)) (node (lf 4094009381) (lf 864790089602433076) (lf 4094009381) (lf 4094009381)) (node (lf 7852433429) (lf 135255768875116) (lf 7852433429) (lf 7852433429)) (lf 3244303)) (node (node (lf 11745353871) (lf 6198808653873847435288) (lf 11745353871) (lf 11745353871)) (node (lf 101716973625493) (lf 1062934733606715404) (lf 101716973625493) (lf 101716973625493)) (lf 15101321375) (lf 3539297)) (node (node (lf 31337759285257) (lf 7379472334386467536924) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559221) (lf 91269867634726) (lf 12953559221) (lf 12953559221)) (lf 15638257831) (lf 107212584943640))) (node (node (node (lf 4630814725) (lf 1008911876090257472) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 1080956277062467624) (lf 15503581351) (lf 15503581351)) (node (lf 5436416009) (lf 135249997512726) (lf 5436416009) (lf 5436416009)) (lf 134706416615604)) (node (node (lf 2885787659) (lf 92368641097768) (lf 2885787659) (lf 2885787659)) (node (lf 61026049810447) (lf 105558754033728) (lf 61026049810447) (lf 61026049810447)) (node (lf 1108007568553853078) (lf 1153029267752779812) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3326245)) (node (node (lf 29139004465171) (lf 7895963151853741735960) (lf 29139004465171) (lf 29139004465171)) (node (lf 12013854871) (lf 698140415546802196) (lf 12013854871) (lf 12013854871)) (lf 1892581) (lf 3309935)) (node (node (lf 1302683) (lf 864776895999770652) (lf 1302683) (lf 1302683)) (node (lf 516127) (lf 1044942876092203076) (lf 516127) (lf 516127)) (lf 132506789388457) (lf 1080953531236483100))) (node (node (node (lf 1543626759) (lf 117653516222499) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999397) (lf 864785692092792876) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388921869) (lf 135250937036836) (lf 44535388921869) (lf 44535388921869)) (lf 140753864851644)) (node (node (lf 9887797121271134789636) (lf 95667175981102) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4362461225) (lf 1080987063388209228) (lf 4362461225) (lf 4362461225)) (lf 6510157849) (lf 3391803)) (node (node (lf 702645114753925252) (lf 864774696976515096) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3825541145) (lf 882790749182656534) (lf 3825541145) (lf 3825541145)) (lf 7047258181) (lf 92369916657704)) (node (node (lf 1302559) (lf 7895963155152276619294) (lf 1302559) (lf 1302559)) (node (lf 140750441906360) (lf 134150821412944) (lf 140750441906360) (lf 140750441906360)) (lf 110016382146554406048989228) (lf 864783498371137576))) (node (node (node (lf 1122313) (lf 900803498022076440) (lf 1122313) (lf 1122313)) (node (lf 828755251310133384) (lf 810743595539005486) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130856783495310) (lf 129755526299716) (lf 130856783495310) (lf 130856783495310)) (lf 3219847)) (node (node (lf 1215997189164187654) (lf 1080969473349779520) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1466515) (lf 1062934733338279944) (lf 1466515) (lf 1466515)) (lf 6510321749) (lf 3260743)) (node (node (lf 118208171548823) (lf 8855446045267516456984) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548467) (lf 15973179502) (lf 1548467) (lf 1548467)) (lf 15369543845) (lf 123158389719136)) (node (node (lf 1400995) (lf 8265006123018195828766) (lf 1400995) (lf 1400995)) (node (lf 125357748953282) (lf 882780299124572168) (lf 125357748953282) (lf 125357748953282)) (lf 132507192058031) (lf 94568939356204))))) (node (node (node (node (node (lf 548871) (lf 1080958479508570156) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608610) (lf 1008893184392724510) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 107761535320076) (lf 1630279) (lf 1630279)) (lf 1974385)) (node (node (lf 79791760605869319544422404) (lf 1080947483117223960) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 864786791604420654) (lf 1400875) (lf 1400875)) (node (lf 1513271052884082760) (lf 127556637229126) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 3514795)) (node (node (lf 96216999387271) (lf 1080973871396290632) (lf 96216999387271) (lf 96216999387271)) (node (lf 31339638579221) (lf 698136016963354636) (lf 31339638579221) (lf 31339638579221)) (lf 6241755165) (lf 3244369)) (node (node (lf 14429642899) (lf 7084261378811794538524) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 882795697320525860) (lf 1564827) (lf 1564827)) (lf 7047274567) (lf 878288798956634136))) (node (node (node (lf 7158066364012550996100) (lf 1080971124630487086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 7379508369780556333096) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453641) (lf 7305649321597894688782) (lf 44535120453641) (lf 44535120453641)) (lf 140753663525096)) (node (node (lf 110511187435657) (lf 864777999537930270) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739076749) (lf 8265042163909842763828) (lf 130303739076749) (lf 130303739076749)) (node (lf 7986667591) (lf 6789149506826970382372) (lf 7986667591) (lf 7986667591)) (lf 3391773)) (node (node (lf 9731948684) (lf 6346391613663047041048) (lf 9731948684) (lf 9731948684)) (node (lf 9002857885867424759972) (lf 698140415144149006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 6510338129) (lf 3228009)) (node (node (lf 101715094446217) (lf 7084333436405832597532) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058205) (lf 1107976778201088038) (lf 12685058205) (lf 12685058205)) (lf 16577781927) (lf 1080953530968047640))) (node (node (node (lf 10000375941) (lf 1008916280780783688) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 8855446054063609479208) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 7305649325995941199894) (lf 128106595147913) (lf 128106595147913)) (lf 135805928259798)) (node (node (lf 11476787339) (lf 810742500590780460) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746023) (lf 8265105220901695832128) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510272537) (lf 8781695104366632828964) (lf 6510272537) (lf 6510272537)) (lf 3326247)) (node (node (lf 29139004465157) (lf 774702704428941336) (lf 29139004465157) (lf 29139004465157)) (node (lf 1107986675349635222) (lf 882790749048438804) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1990887) (lf 3187075)) (node (node (lf 10478164980977407000588) (lf 900805693018800156) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1564831) (lf 140750642962500) (lf 1564831) (lf 1564831)) (lf 1049465172316979368) (lf 864780749256523806))) (node (node (node (lf 4765048839) (lf 1008923970718318659) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 94563637755948) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162573) (lf 130853024677926) (lf 59928820162573) (lf 59928820162573)) (lf 210014640521278)) (node (node (lf 95117487743109) (lf 900818891184865332) (lf 95117487743109) (lf 95117487743109)) (node (lf 7583834157) (lf 698134917183275016) (lf 7583834157) (lf 7583834157)) (lf 1810643) (lf 3506497)) (node (node (lf 1237015) (lf 7896107267041817853976) (lf 1237015) (lf 1237015)) (node (lf 12953526425) (lf 1098963531296833558) (lf 12953526425) (lf 12953526425)) (lf 7852564517) (lf 95668451541038)) (node (node (lf 855771350710796430) (lf 8264916051025648255006) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1614019) (lf 1071986464089030764) (lf 1614019) (lf 1614019)) (lf 132507057823917) (lf 963877533915988008)))) (node (node (node (node (lf 1138821) (lf 878307492130979886) (lf 1138821) (lf 1138821)) (node (lf 99517413531813) (lf 6420241649148895789096) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430052551) (lf 17181016076) (lf 14430052551) (lf 14430052551)) (lf 7584211025)) (node (node (lf 92918464454791) (lf 783712106733486108) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 95663149383726) (lf 15772000427) (lf 15772000427)) (node (lf 14430134419) (lf 15838576720) (lf 14430134419) (lf 14430134419)) (lf 3227913)) (node (node (lf 11745239183) (lf 131951059927116) (lf 11745239183) (lf 11745239183)) (node (lf 64324987297813) (lf 738675560435449868) (lf 64324987297813) (lf 64324987297813)) (lf 1826911) (lf 3490139)) (node (node (lf 7895918115861830975622) (lf 6346436651858344083484) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855787295240175770) (lf 1071946881670430756) (lf 855787295240175770) (lf 855787295240175770)) (lf 7449927719) (lf 878296495538143256))) (node (node (node (lf 2483101701) (lf 1080962877555081268) (lf 2483101701) (lf 2483101701)) (node (lf 10847144904496058220550) (lf 8855247895680004816936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5436416069) (lf 101165002326036) (lf 5436416069) (lf 5436416069)) (lf 16443662547)) (node (node (lf 7379382255801213173892) (lf 1008893187614048286) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062944631225090188) (lf 1080962874132299828) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 118211661586583) (lf 7305739405685070168100) (lf 118211661586583) (lf 118211661586583)) (lf 3408159)) (node (node (lf 10134659219) (lf 711652309108768792) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424645268) (lf 828747553117241358) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 17181712606) (lf 3195245)) (node (node (lf 828746454143238280) (lf 8855220867485170778140) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548445) (lf 101165472284728) (lf 1548445) (lf 1548445)) (lf 7584161865) (lf 878297595318222876))) (node (node (node (lf 13221666949) (lf 13086916684) (lf 13221666949) (lf 13221666949)) (node (lf 31338833174537) (lf 8264925065921484406828) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044945627757707400) (lf 107763145932836) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 974905)) (node (node (lf 24740957888523) (lf 94567664353324) (lf 24740957888523) (lf 24740957888523)) (node (lf 1071952929991475342) (lf 1080973869248577608) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510256201) (lf 8560181070686570725444) (lf 6510256201) (lf 6510256201)) (lf 3211569)) (node (node (lf 99516071190675) (lf 783709903683698712) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953542169) (lf 1071941933398343700) (lf 35737953542169) (lf 35737953542169)) (lf 1925315) (lf 3383707)) (node (node (lf 103914386137229) (lf 963856087936303132) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 1071965573368102982) (lf 141300197744825) (lf 141300197744825)) (lf 7449960491) (lf 86867056287774))) (node (node (node (lf 13355786375) (lf 702645114417414168) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 963864884029325356) (lf 101716168335497) (lf 101716168335497)) (node (lf 14966907023) (lf 127555697705016) (lf 14966907023) (lf 14966907023)) (lf 17248952513)) (node (node (lf 774698310208405636) (lf 1008905282241953844) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1369155863667130412) (lf 738675560167014408) (lf 1369155863667130412) (lf 1369155863667130412)) (lf 1827019) (lf 3195205)) (node (node (lf 10256777027746147745798) (lf 1008889885857775640) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101716973658265) (lf 11141341222) (lf 101716973658265) (lf 101716973658265)) (lf 15638241477) (lf 107215269789760)) (node (node (lf 8191210140077751713934) (lf 783713202218582046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 140753998405750) (lf 1613893) (lf 1613893)) (lf 1957999) (lf 878297596391964716)))) (node (node (node (node (lf 1204359) (lf 107214061273134) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 774711500521963560) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430036103) (lf 6051198666989325418510) (lf 14430036103) (lf 14430036103)) (lf 132507192107241)) (node (node (lf 110512261111943) (lf 85771571265564) (lf 110512261111943) (lf 110512261111943)) (node (lf 1417261) (lf 1008901980485746734) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 134155988795496) (lf 46734814781461) (lf 46734814781461)) (lf 3244301)) (node (node (lf 96217938911367) (lf 1008923973939626070) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973740197) (lf 891797947766325260) (lf 101716973740197) (lf 101716973740197)) (lf 6376054815) (lf 3408225)) (node (node (lf 31337759301641) (lf 8855193845887406506012) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 828753601303609382) (lf 4094074925) (lf 4094074925)) (lf 16040927463) (lf 864780748853870616))) (node (node (node (lf 4630618117) (lf 107215269298240) (lf 4630618117) (lf 4630618117)) (node (lf 11342766215) (lf 8265042157312772997160) (lf 11342766215) (lf 11342766215)) (node (lf 4899512329) (lf 17181081620) (lf 4899512329) (lf 4899512329)) (lf 7852433461)) (node (node (lf 7379454317793767399556) (lf 810740301567524904) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3154436111) (lf 900825484228100160) (lf 3154436111) (lf 3154436111)) (node (lf 999917328870719638) (lf 8560172045895129923620) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 6641584554839210524696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 1044920335231418382) (lf 12416508055) (lf 12416508055)) (lf 942181) (lf 3162479)) (node (node (lf 237595) (lf 8264952078723155656732) (lf 237595) (lf 237595)) (node (lf 532543) (lf 140749837656120) (lf 532543) (lf 532543)) (lf 132506789404873) (lf 85767544659996))) (node (node (node (lf 1543577607) (lf 123151745384515) (lf 1543577607) (lf 1543577607)) (node (lf 2751766537) (lf 810742496564248620) (lf 2751766537) (lf 2751766537)) (node (lf 1925323) (lf 129753378816036) (lf 1925323) (lf 1925323)) (lf 860217)) (node (node (lf 42334217805837) (lf 864786795630952494) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154485289) (lf 123151745450060) (lf 3154485289) (lf 3154485289)) (lf 5704851481) (lf 3391797)) (node (node (lf 99516071190661) (lf 7379508360984463310872) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825639449) (lf 738675561106538518) (lf 3825639449) (lf 3825639449)) (lf 8929278100447367282850) (lf 3539327)) (node (node (lf 990895282651873428) (lf 8855446047466539712540) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620231151800) (lf 127553751547984) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040943787) (lf 774711505823563816))) (node (node (node (lf 11208417415) (lf 783709907710230552) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160357) (lf 8855401020266358947884) (lf 128105521160357) (lf 128105521160357)) (node (lf 122059348295822) (lf 17181376568) (lf 122059348295822) (lf 122059348295822)) (lf 3162371)) (node (node (lf 1171471) (lf 105562780631104) (lf 1171471) (lf 1171471)) (node (lf 1482931) (lf 891797947497889800) (lf 1482931) (lf 1482931)) (lf 1663131) (lf 3162439)) (node (node (lf 118207768879251) (lf 1080947480969510936) (lf 118207768879251) (lf 118207768879251)) (node (lf 516147) (lf 1269840) (lf 516147) (lf 516147)) (lf 15906676901) (lf 117660831580246)) (node (node (lf 417827) (lf 8264952079822667284510) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 127552476479496) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175194347) (lf 900814494413422636)))) (node (node (node (node (lf 1335435) (lf 1008901980485607470) (lf 1335435) (lf 1335435)) (node (lf 6641602578041397330052) (lf 783718699239850024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 135249460641806) (lf 57729259987013) (lf 57729259987013)) (lf 1153054011731837160)) (node (node (lf 92919001325701) (lf 1080949682140479516) (lf 92919001325701) (lf 92919001325701)) (node (lf 3020201997) (lf 864790090139303988) (lf 3020201997) (lf 3020201997)) (node (lf 51132995510293) (lf 135255903092846) (lf 51132995510293) (lf 51132995510293)) (lf 3162391)) (node (node (lf 6420178585566483398790) (lf 7379400274593406222360) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 1071941932861472780) (lf 134702591025317) (lf 134702591025317)) (lf 1827031) (lf 3162467)) (node (node (lf 1677893641) (lf 774704902915325980) (lf 1677893641) (lf 1677893641)) (node (lf 12953559213) (lf 1044926383417786406) (lf 12953559213) (lf 12953559213)) (lf 16577847527) (lf 963877532842246168))) (node (node (node (lf 9463472261) (lf 1080969474624847936) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 963862685006069800) (lf 15503515783) (lf 15503515783)) (node (lf 57729796874249) (lf 17181098006) (lf 57729796874249) (lf 57729796874249)) (lf 2023543)) (node (node (lf 5033271307) (lf 963862688898400296) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943849737030778894) (lf 1008911876090331200) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9076798001593970114710) (lf 8560181053094384680996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162407)) (node (node (lf 46731190509587) (lf 8264898033328603856920) (lf 46731190509587) (lf 46731190509587)) (node (lf 16577257623) (lf 10403086356) (lf 16577257623) (lf 16577257623)) (lf 1925349) (lf 3342703)) (node (node (lf 1269907) (lf 7896071240443822080028) (lf 1269907) (lf 1269907)) (node (lf 1581247) (lf 1062957274601717828) (lf 1581247) (lf 1581247)) (lf 132506789159081) (lf 1080971123422527516))) (node (node (node (lf 2617368583) (lf 117653516222531) (lf 2617368583) (lf 2617368583)) (node (lf 57727112224777) (lf 8265006130714777223212) (lf 57727112224777) (lf 57727112224777)) (node (lf 42336231399437) (lf 17181212708) (lf 42336231399437) (lf 42336231399437)) (lf 140753864720572)) (node (node (lf 86321394720907) (lf 963865987433283630) (lf 86321394720907) (lf 86321394720907)) (node (lf 7583686697) (lf 1008923970718318676) (lf 7583686697) (lf 7583686697)) (lf 794649) (lf 3506491)) (node (node (lf 810733705035423890) (lf 7896071238244798824472) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526453) (lf 891797948437413910) (lf 12953526453) (lf 12953526453)) (lf 7047258149) (lf 107213659177000)) (node (node (lf 34636696838159) (lf 8264898036627138740254) (lf 34636696838159) (lf 34636696838159)) (node (lf 565315) (lf 135250333057104) (lf 565315) (lf 565315)) (lf 16175177963) (lf 878307491728326696))) (node (node (node (lf 40133852209159) (lf 83572548010008) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044936279962468516) (lf 810743596075876398) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071978770662473870) (lf 134153572876356) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3227907)) (node (node (lf 87420906365067) (lf 109960827076680) (lf 87420906365067) (lf 87420906365067)) (node (lf 1990835) (lf 1071941932593037320) (lf 1990835) (lf 1990835)) (lf 6510321741) (lf 3293511)) (node (node (lf 10268893319) (lf 6198817663272125448220) (lf 10268893319) (lf 10268893319)) (node (lf 1548459) (lf 16510050422) (lf 1548459) (lf 1548459)) (lf 9003074085041038983332) (lf 131951059927075)) (node (node (lf 1466531) (lf 900806792530427934) (lf 1466531) (lf 1466531)) (node (lf 109964384813188) (lf 8560172030501967134728) (lf 109964384813188) (lf 109964384813188)) (lf 16175194287) (lf 107213927055404))))))
set_option maxRecDepth 524288 in
private def p25070 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15d42004cfb878a33ea1e8c71b0dbd0b1e0fd8d5b05860b1c705431b87a20c6a706c30302c11b1e37086c69be3098c6f84e0184a23802705c331071d38262cf86469aab07cc15c860d1aa9381e6a985b49a6314446984e05878e079a701cd9d0b69365e1ef855d1b2d0fde1ef83f6845f07cc1174e0183e616241174dff87520e3a6fec587081537ee016819f010d366e0f98d9a9bf316246d44df78aba160c30685b48d7f1d1c35f8d8e9beb18b42bc808a854b1a4c15285b49be70a943494df18c2216d26f7c12d032a05ba6f5c1a71bd51cbe6ae808089670fa403c84b30831002600480fc88fb1d24397447988f213bc23e46998e8e1a6239cc7430e71372e151856108d2372a6f6cd5105d937ae02080b28e7f17d436386e10e7d37a605c80fc9bcf0a8c23480da8db71d3c36d83788e77166c39d4da983e6092c6d44de58c5a191a6d0c4a91b41378e2b585d10c2e17b26f0c5330815377e34986e10e0210261f084089b430f846d04ddd87520c926d0c24f0b2a36846d54da580ce36946d54ddb834602ca6d2cda50d8d37662b68d498c3635226ebc49b1201100e1f384029b4336842064dd58816374e07e869d0df5374627984ef0969373e2e18557052617e41684d519aa21afa6dec59d04e611246de4dcd8076126c09683f702de1bb434fc7470d3d10061f3804b08010c6e18d83729b4f369c0434dcb8b9a17726e4c32102bd36ee1f08d951b5636866d086fe9a970fa42b5804b0886100239dc56f1b751a8e351873b1a95371e2e686090b1a17d26e2c58d0815370e284852a9b8314cc6a74dbf8b36110c6dec56f0b8d022e190863c81130224000808a9b77110c2e04db987be00c41fb4db78b2a353a258c4b109f136d635386ae9b670a4c1c74d5788e204a2377cd570ddd36c60e781629b5f00c46cc4dad83e6164c1174dab83e616541174d5f83e6065c6af80889b530adc1164da78d26369637087011ad1368e68a86f89b431c4c3624d9f8cf21bb26cecd450e45366e15c822c9b330f7c2b2849907ed352e1f086fd081112f61f484451a9512ee25d84ed0979365e24d83f699df0f9c6774d958b2212b420646918e261a421a4c5a500de10621a3c34707060d226c9c03f024235f26c8c56d0b8d34ce0f88d329b1f07cc6c7469d8e861a726c7c58900c608ba197c73b0d450cae197837d065536360dc8511077a199c67281e29b17147c20784b48a5b146c2964d8983f2012410f495586ba0d644aa40c988fa11d4064811e8227044c0134d878bde11d26c2c3c50681360e2aa80268e5704bc0c742a58dc21caa104c1f1006a0a941044d81825e05826bfc0c3023d35f606180ee9af718b431e4d2387ce348a6bcc3c11a3514c627284e908e910161f384048a5f14c4272852e9aef0f9c2bc84049aeb0ab4159828d01d907b61e481ec9ae7191c19f84b683b306ec0ec4d71818603b26b7c1c1037603b26b6c1fd051a009a6a7c05b1a9d1bde1e083d28cf319e437b840a9ad700642ab4d698b2a102e1f0840a87fb0f9c1fe4d6789e211da6b2c2f7071d358e1c0838d055535860fd85a30aad357e1178d5d8e821a2a6adc26f0b4601b41204d59810a1ade35b8d578e921a32368c7430da135562da822d1aa71d043914d518e8e1b326a7c3e1081602146a6c6f70e8e1a2a6a5c045080535262cb85c29a8f0e541e643f587be0fd26a2c7470ded350e6a18c65048a31526a1c259049a312a6a0c1f1041134fe034806f08ed34f62cb85c09a772dfc3268b789a730f7c2ae843107e934de34b86b88a57146c2954d358c5e13e2699c3090abe00e41054cf18516031c08f40f5825e0572078c0f1001e03d233ec3c719e10f76320866483d706f40f541658cbe198431685730aad057e0af801102c90f6e0fc80430af60c7c13a8224816f0f741bd83da816b02dc00680b48cf7002c33e867a9a6314a4334874d0e2934be2b783fc9a5b157c1044d2b85fe0e3a694c2f70685349e1f381f900a2009a692c57507f9348e2ba84049a430a2c15547378e8e1cda59ccb3909f1347e2be805108011bce38986f28d7b1d2435b46858d0a1af2065c1c101951a2635985290d121c7268ec5ef05a11aae28586aa9a370a2c16841ed8a4606f408e81ec9a331bc434bc7430d2d345e1d183d88e631d0c3984d158e921bba003c007000215842ee83f50e621d0c3784d0d83763432689c6f30e261aea688c6d90e8a1aa2686c50d1a19343e37787490e4934361d781d8950b0edc1dd8a84992f0a2c16645cb8ca2195463745c98b9214f42e54c7398e6195c64b4d0b873e0f4a684c36d19c5341e1a582d587120b52682c1fd03fe0e3a681c28b0561340637286a78e961a9a67fc20f074a0aaa36bc6e50e961b5a67ec3eb07da13e267dc2f719f30a2c1d2838e99ef0e9c0aa81d699eb07640ea83a702c133ce1b481b099e306f40bd81ea99df15e42014ced8d6a1d063a386be8dd31a24374471f8cf21c7c29d46cb8e821b2a675c12f004d33a60de81ec99cf1b8c356c74f0d5933963aa86b18e361ac23a6c74f0e99338e1ce83d299c30e941564c138e9a1d3c37146ab87560762343c6870d55304660886091825337e2a6853f075e14340eb866302aa18f20ebc1bb03ad33760db8501072a072266dc1b90a260ed40f14cd9815606ca66bc5d9071a13e266ac45708e9) (q (ReplayFast.packedGroup 6 0x2442624c44718a1311e2318d38988734e4615cc2b090d2b465688478984b02d42228cbf0c9a19446128cc49883126c1f94ad198ba2b4462d4c2980c63802613c3c107ad30966618ad108f12ae630a8e210e821c8c70e85b5197632f42ac86591971259e26f84c511051b1e710861519690d26205860b1c050c36391819b9a8a34ba05acc1b069201b455c819b04e602d20cdc34900da2ae40cd80b5816a02cc01f81268337314c1868ab919560d24363806d19ea09bc6288967033631324b3c4a912cd300e01b8dc495a318b470446c780da33d436380b3008a00fc60146c784de2b421a4cc1b18960d2465582319a5e1c04363859500c208c2611c56507ed08c615b823086930d246aa8c508693306c1868cab0692311c55c8c251a86308a612c3491956090c7074c238e36276649d8a3502d22762610c2b7045919fe33f80fc983316642e34c178bfe090255ccc1b157232bc655830d1c4a02940468c170b3a09042e48478982f0c346558caf1c4a029455c8c17034e314461c84a908f2165c5668d91185a127462d4c1798a2305c2548a35189609246264c1780c2310c6d08c4095a3310c32b8c4895732b441868cab195e38940528c1708f234cc2ff836718722ae46284c17989a30e462884a9146a098c62a4ad1995e32ac627803f061a372c0d38c231832305c6148c21184e162403384a9081a1be468a86eb15a23092611ccaf1956313c1868c531c4a02946548c22988f311c6204ca99896311c2548d431469308e6548c22988f017c6238c49049a36aa6e5ccaf195637c2657c06f18e60d261a48dca8b9317fc2e44cab98a632ac6574de18c3617026d1c27300da02c26cfc5991bc932c60fd80269957313c01f83fe994f32ac658824d194d313e6028c531bc232bc6278465024e23fa6b9c53307e932be6b9806f18e632ba33fc69d0cfd31166d1840c9807300c6248c47188a161c03080371b3e3712615c6df0de12b463288c2a957312a451a8ab905d22b42712c9031c3f31442548c389be3312c6268df104a231526f8cda518a1378602283fe9abf315432b8c4c9aab01bc6394d53808a3892696cb8909f1341e1e28d0699830e241a54cb388ca0fd23a7cde107e90c366608d2d00d632cc639874f061934b60358cb318e60c340228d7318a532ce6598cc180d60c340088d54995332fc1268ca8996732cc629830d008a32bc3a7c09912061d3c48284c1120132ce186801100d6355425981a51be232ca65bcd0f1c3932d66a98e1c995f10ec2178cb6995b38742ae803b0e4a34541fb4c23997e309c6548d5f0b1238843a087230b6a38742ac8cb508023302186c30d00d6387c0358d2d18e60c34629824304e609ec6538c23195e017c6d5841d195a38962b784029c47131426f89669c43017c15b8589045938762ae85b49a5b0c340358e1d1c3e314c6968243189a09bc7074e1f816606946264e1d8966372e62a864d18b9331e30a860f198d32ce659864d19610c1e18386809b8b119469c430d80d6314c6e280b3034637c463984791b96165c18685c50c36317a186cc2d069a15bc2b68c4f0656316c24d830d1549371603582431b8a37c41398c731c1f306c6288c4b1c0b01846d54d979b2e34ba6fcc575080537c632b8c549b9b13b427984769b8b0d340358c531b8a31cc6e5c42318a1371613f8cf51a5936ee06f80269b5734bc2ca82b71b2d36a628e8ce89857100c2bc8c2a9b4334bc2ca82b70492365e38086c7045932ae1318249195536562d182409ae710bc2118cb49abf185465f4d55831e0f1c2918ce89a5b10ec2118cbe99eb16a420c4c738b3610623a7c52b0a36383a3a5c1951b991d262d38d728e8f093c6af4745837633d23a1c5891aa91c862ac8df08e3706f4702471980ce36822e5c5cb18e51c4e02a8df88e2318246e5470f80b236a2386c0671b751c2e1f08d948e0f07c469643dd8a2a0f720e4c1b7039107960dc81e4840f07c4103420d83e20832102c1f10409082e0f8820a839706dc0e541cd836e07320e2c1b70389071e0db81c687e70f7c1f943f987be0fe20f1c1b903c508c60f98230845707cc115440d87c21032116c1f304591bae21a8d968d671bac35946d58e361b52370c71b0e311a4e37086928d071c4c34146ff8e261bfa36cc7450db11b263a586c88d031d2c34046dd8e9e1b72144c74305111b7e3a187068d2b1d2434a42f58e8e0bd233bc7470ced14ee390853a89c71c4427146dd8e16138a36ac70f09c51b2638684e286f31b7c1bc46818dba0de217ac6d505e90a26364828880171a04005467f8cfe002a33bc67700151a0e341800a9ad301846e24d5b80ce36aa1a4c3e9069134ce0fd8d5a8413158c1044d2f80ce35a212ec25d1a65342e1e08d0a9a4b0f9c69246ab87ce34ba2d2c1bb0d5504de0df8136852b07f414a424183f609020e9c1bb03a507560dd81d483b706ec0ed422783f2089a112c1f9044908860fc8220844707e411143ff87ce0ffa20cc3e90831124e1f68492843f07e410f41e9837a07a20f7c1bd03dd079e0de81e6896716942594d1f87ce347a70dc389070a0d0a70cc0270a92090229ac173004d03fe07f8026856714d42fa42af855e0dfc1594e1789d211ea70ac5790979384e2ff862087a3138c1bc83d10e1d365e01d8d969aab09346aa4e1189ca383e27484768803) (ReplayFast.packedGroup 6 0x13e27a0c1fd03f60b2a79fc5011d693cf668680471e193cee28881b70a021b2279cc29105a13cde2f285df0aad3cd631c863b0aad3cce1e38521031607aa798c5470a7a18f26bbcd0d0a1a0ebc0eb8047080a35dc2f286629e5f0f1c0bd81e683d314840be81e89e5b14840be81ea9e570f1c0c481e69e5313cc27784b89e4f1d3435683bd1e0607942f780f708fd363631f81671b193c9611982ce9e47042420b84789e43033407b81269e3f08cc1b94f1d811e04a278dc3af0cbd3bce2868ef29e1b14347864f19814a04aa78bc57b044d3c562868cf685a70da411b827c859f0b4c1c282ce9dfb0e9c77e4f139c360b32788c18103613c3e2858cf69e1b0ebc0eb4f0b891e04da74cc3a30ce23a62784c3a30cc13c1e2f88f029e0b060c1a24f03877a14643344f01829e055c0134eff872e080c1aa831488b311640654efd82aa074a684c3c11a113a162b98e850bd93bee285852a8c6318c4249496589a22592296c5090ce214b268ec0f71a393be62bb82209def167c3024ef58af615dc3314ef3875e1982778c10702513b8622c8ee09ddf08ec6c245e18bce17842ab4ed38a2a3b4a776c3b70ccd306e1df8c1a9dd7043c1654ee986ca0f4a767c3ab01d2074c0a68153011a02946b68ece9daf0eb476b4ee381ce3b8a773c20f06493b962f886689dc703840134ee18206032a76fc20f04f93b7617b83289db718fc0b383468b4b142c2d281d7008e038c0a680269daf142476b4ed98bfe0b3276bc66d1d853b56336852e9da719043334ed189a2271a767c0e903a60ac415581530aee0892766c20f1d923b2e32c82ac9d93083c1934ec781d23432762c073004d19ce28586729d8717a43304ec1821e35e2339c6730a593afe28e867c93d70eec1de89ea9d7b0e8c7564ebb877a199c75ccce503c93ade69a863c9d6b05040e44eb3865a3ac61c482ac9d5f1b543aa4ead87820f62755c3970a06035c0a581cc86e30dc405b4ea982160b42753c57b04413a9607481d89d470efc671c35f19c5087e026821e9d43059c31f83449d3f08cc1654e9d8ae2088274dc50b03b13a661df836707ad353602c842b0b2a021c6a6840c9d2f15a4719472b83461caa74ac5710086088a749c2551c653a466aa8447030602ca6aac4471aa93a3e02a80809d1b067471886b701113a2e01e8e4d1a2636620e8c04702c606ec0e884f899d701c46754dff8b2a08b2384c63d05ee37fa251c70909453a266ac8e329d0f00bc6ac8e70845f162402c822e984716242af86150b690c6e18d868c894312846114c5980e631626d8c0471b62058c6828dba9d0b153431e4e83805a10dc6e34e818092088a73fc309040939f612b8567061e020473dc6b70415394e0268e52997715a465d4e79825203c26d8c0471b6139de2be8051120539d6026857b06460892739c907081e2462738c55f1c6539be2be8051080939b61df8d089cd71b4417642a58b0e10b4017855f05490a5614a838e8baf175c14a453f8a9a14fc31e4e698abe160c3068df11c65399e0158e6580aa0212305c02b0b06182c152c2a50109398e0d080888693160c1a44e618ad2371a72fc5691a820a5c6be4e5d80a2357a677c04f19dd396e14f82ec9cb3159c7194d5f84da357a71ec56f1c79366e2c78d9a9caf121c72ac6df0d1d394e13b8571063a0892726c30b1c9939462b685c09c9f15a41fa4e4d8ace082a659c5691965392e2c6802b1a9d392617b83449c8f166c2218d909c8b02146ae822c9c87181c2e14e418b3a171a71fc0771abd38f622184029c7716a41204e378b1a016c0158e37081538e620d85c69c6f35340414e358c2a10942da4a3388ca28ca687c3f51a1e16d2719c035053e3502718c03b1c5f0c241054e2d80c608ba715c57b044938a617b83c50689389e27284b89c4b15c42238e1f8b36171a707c177026d383603581a50165380e13c804300da357a700c571044537c635e87250b6937862b784bc9b9700f42b48dc706121bd4342820a9b8f126c1fb4dc583361ad26cac30d0b6912c612c84351b2912be25784b09b43165c6f04d958ad2350468983f69abf16742b889038482089467d82229153240c43e8169115134e616c88749a33010c10f4cc580de111c0584cc3808a11240584cbf807a157c2da87250d7a350465ec2971b2532ee01e8e0d04151b1e2c486c699731624129822c996f149433a4cb58b2a019c15c8d96988300ec6204c5b8b52043c12040ff825e03fc3954c5985923652625ccb71805306e1b383d2816b02d460d4c49877e0f5261cc03708ca30b624387050e0634546a2874e95a301846b482bb1ba51bf617b83248c97169c120431b9a2a0fd2163c2d107120a440138137046313b4279847a816b08c403680b50836312c203806115a209bc19c8b6d18ba164420586fb0dfa1ce41978c490b3a0cdc1208e1f1872192c15a8def18b6317c616856d034e0c6c2e182c70c3a31646e38c5695a3312c2038c4d0caa193c5684caf89e213dc23b4c51880e11e2625cc4b195e3142624cc4918a930ae6018465185532be05a844718a9312e11885ab1893357c326833918b92ae61868e1c8463306c6258ab9016a106c1184c258ac202ec01b82a301b634641fa4ab9989602d46248c53016a106c6128d4318aa16243288ab89957165c2b586170b8532a62628c4f89a2))) (q (q (ReplayFast.packedGroup 6 0x25022f9cafd07020e34158821706922df43048b3909d613c427b84f519ae00a45878ae70ac6095c6a086b50e82182c2f98b1100b2366a2f9c5cd0c122c3c2b1802904ae350435c87310bba1af439286b50ff62c6c2ce82711ec62c4c58781f1002600541c0838b009e15bc58483250aae0c2431487f3149217cc38f47fb8b0611042da460b87020e3415887fb1436182c5884afd961a085c0228381071a0ac41a48b7d0c12173459c8afd163a158c10486b90e623d8c2ee4b1d808a07040de8b8708d2293450a82bb0136047c5954afd808a18241218afd170e11a45268a6d0572182c5c14afd8486011412c824515fa11a45de855917312bf612285630486010430485cd005206ec4cf85dd14da1cd446686850132182c106894502822d0a3d7c46914291cfe0a1894486930d245be45598b3a09021a4c1c1037e349c10b804300520e041c682b10b9a18243d78559162a2b9c2b0873f162209042d4859d162e2c6c210805b04ca0d2458c473f84961cfa2acc6090546156423485610e222934536873305721bcc1fa860b15e210cc5ce460b84821674310455985462bd43fd8b99048216a42ce8bb9177a016c216855904ca182c5dd47fb8572092c50747af8c12013402181c1037e349c0148243042a1ebc15187fb15ea2d1c57e8b990572163c02c82ed1aa208b257ec243038206fc693826904da2eac5de819d0b06204c3908df30111204e21f8bba8ff70a8c0dd84690ac21c44526899f14aa1ccc15c86f307ea0fe40a58b4315d209b421c8b4c8f5f090c30485cd008607040df8d2700522c54573873f162209a41368b13163610e42c1872116321c9468a8c468e7f0ae42c780590e7e08b210bc381071a0ac40df83870382085c3fd81f90402349c700802707d22e343d782a31e9e2c7c58a8b1716223d34166860905722c6c41382790b7e2b9c21088128f5f0fa41c681bb070e2c745f38bbf179a2bf41668ba10572205c06b87ae95fb163401b824304d609b457e8be30842016c042860d1be638725c6cb7b07020e3415881c1037e1fec3fe81f9004e080410b83871e9e0b346588bd88ff7085c1c0838d056206fc1c381c116721ff43fd82cd03f6009c1f38f6307ce2c747aa8bbe8ff72ce43fe81bf03821fbc5ec8cb117ce2e3415c8035174207ec01385490ff609045f182431ea532c63f787fd09ee06fc27881c108ce2f6c23a82b907d232c45ce4bd98fde06fc0e08b1d163e0ae458881fb004e0f9c7b14b3996723d2c58e4b39853e0a8c5c646798cf20aec15b8ba28cf313dc27884eb09ea2cb415c8b38842f0e041c682b1037e0e1c0e08f5117b2085c16586791eba07e46938e01004e0fa47b58b11160e2c5458b805f1b56107c2108b1b04f22b9a7b5c2a31ede1fba7aec38707020e341588f51042e0b2c5ec81bf03823dac1518f5d0fde009c1f38f6f8ffa11a47b6cb99056e2cc27b5cb11160e2c3c15b82a10fdd3d765ec82a307020e341588bd9042e3d4433c87d70a8613dc27884770ffa3d747b146799ea219e27b2c3e908ed38060df81c11ec9216e121885a842f2f641c0838d05623d4410b8679848619e442dcb11048a09345878e01163519e60df81c105461ff47b184671a4e2e741228c52842f11c40df81c1042e0a8c3fe8f6308ce0f9c6938b9d1792009c629859500ce150c10484030d6a106c33c4217837e07040de8b190c26216c58782a10ffa3d8c1f380270aaa150c2a585510fae201c20185ff042e02a408f485b88e22c5c58c81bf038206f40fc8d27004e2c547b1841d0fc6216c42185ff0b7e047c054844e9ed302a42df844e9ecf35740424f65844607e42a080268fff0ed41e647fd837e07043fe87ff004d3d8e7b1846708c62c527b1cb1908d22eea7b0cf5708923d7e7af824504ae2bc27afcb8304962bba7abcf5704b209345c14f57971609145cf4bd987020e341588f51037e070458e8ba117b2009c0fc8543171a0a7c12287d71eae2efc7ae8bcd0b2a2c740fc8b8d053e1f5c01a85430806106c3b08d4f01522bf27aec403088a110c1404f5787020e3415881f9171a2c7414f8f550ff92f661c0838d05623d4458e83e7177e2f647ab8b8c97b32e841f48bcd0b2a0f9c5df80370a82088c1218bd917c609e457e84211a9d2f661218ba107d22f34033859507ce2efc20f855d17b21bfc2054bd98b2a1ca471a8bd89eb334542504f51837e07040fd802707ce0fa42a08f51163a2efc5e680371eb22e34111824304d609b457e8be308723d6e2c38d4e9eb30f9c5df8f57853e1ffc7aac46517b13d4e1f38bbf0ad20a7c01b83e9179a1f641398afd08423d4a3fdc76507d22f341f38bbf083e096438387fb0fb21aec054869115fa016c0424f519e9e0f9c15087ff1ea22c542318b189ea30f9c7a84f5380b63a227a7c54107d20f9c7a782a30ffe3d46234846717753d3e0df81bb162a2c5c58785610446090c134826b04da2c4c5738b1b006210e402d86110b0e16d43948691010e06440ce815d16113d3658f8b1d0ab20e041c682b1037e0e1c0e08b11059a0ae43f782a1161e07e46938027162a0fa458b8067083e1d0a3f7c1bf03821fbc3f680269e970a845874e778b5201ec73b4221863e08827a4c0d703953d1e11983690505085e2df828103f2009c10b85569e8b134448a4f4391ba133c46c45d58baa) (ReplayFast.packedGroup 6 0x64c040413b870206ec1c5899f14ce28540a5813b14aa0dbc192413b8e7e267a03fc0bb01b5001e1c0838d0562085c003807f15da04ec0228b730082010c151856108d208245a08b4b0c2629b4466809b142a09145a185a3182d08263418209013a2332104c20914c2010c0dd899f0052285417589450282050c1fc86f50d0a16cc1068b8a85d70264466420980860104175859704123642175c1bb133e0e041c5832d0c522952104c1bb133e010402183810716027c13d8945064a050452a413b95ce0114021804116723d8c5848b150936299a03fcb0d00fe0a8c03e8007042e00a41c0838d0562082417584671ec62f5c5e4805104ca314c0f88e710d6a1aec3488471024a2cd402a813b1d1d0bae151807d07020e3415882ea863710fc2388bca841301fc151807d042e0e041c682b104120bae09588cc8413016c2338f6317ae01443088265054a314a09dc02903762334446876308ce3d8c068804f0cee04ec5a5407f80fe001c10b85dd04ae158c71986b90d2e0a8c014820901b6000c744841b0ada0a8c03e8381071a0ac4466812508e236845f0842717a9082612b85630052119c7b186ab0836110c744805b179101fe00382a3042e00a41c0838d056206fc0e0807f05d6090c1048d27009a15c410a82770bba0c6c2348bab17322d1c0ce805901021a2c3a08dad1af62f1218dc2430b2e0e042758a550cc2186c728841b0da62d0c5a38b4500b215841ab831b01011b4e0dd899f0c53052c5334209854601f41c0838d056218a462982090c2629b42df847114c2109c5c4460b87ea1bbc04242eb80fe001c17585dd0ada35245ca45dd870213ac33142eb800e0e041c682b1037e13ac0e08d270ae20bac2ee82210cc517761518b971756092c3d742eb85460984305407f8546001c10b8381071a0ac40df81c100fe09842ee82eb1a4e15c4305ca151a9211a45e342eb8b2e090415a8261069a0a8c1c0838b0c162e543478dd90da20c9c17583511421177603f8007054601f410b8381071a0ac4136820904c2182c34784710dbe314c5c4861308ce109c243407f80fe09b41388b8480ff001c2cb82a3042e004c00a8381071a0ac41c38c59048217742b8807f0a9a373a2eecc5900fa08261c0838d056204946298467119901fe62c8597002a06fc0e08d270ae2358403f8b2f175611a471c8c2480ff0e2c27a83390e21001e10b8013002a0e041c682b109ee13c41c384eb071613d466b807f059a001c121820904ae0994130872d0bba2e3c5f286d317651cb61c584f5161e2c6c58986d38ae2167419c872c8bbb13ac27b821709e213d466b838d070e01fc16680070486082412b826504c21b4c168838105623d8c15185dc8e5b155c388c2210c651b4e0098015071613d4028804f161e2e2c5c28b410b3a15bc19c83490aae18cc6c88e47083638dc5c44209800e090c1c6838700fe0b3427584f109ee13d466b8217002600541c582090da60fbc38f825904aa2bec579859d0ade0ce42ab86331c8e11d2369c20915ce0a8c1c0838d05620e1c03f82d115ea11a42eec10f119908261c6838700fe0b44087821700862ce40228381071a0ac41c3807f059a001c5be84f109ea082438f825517560ce419b8bc516ba12e425588d084130e341c3807f042e010c59c80450082001c16682b500520e041588209161e11a446642098c1209547b185610b9a06ec4cf85dd0e5a1ccc39a87370de61a142fa83f9041a162c0a58b4506722d42003c38d00fe0ad410b83810562001c01486d30c120824573804500862c5459c8b0f0ac20bb46a0847d8d7a1b3a104c60905460bb4367847d0d7a1c44104871f8e3e01440228aee8e3f2bd40218b868da72c7c57f82a3008a2f042348a150d07026c4664007871a0e1c03f82cd056a085c014800716721a0c2b18d410d721b4417686090c262f6a003c38d070e01fc166821707020ac402681c1037e349c15a8029000e1c7c30487f30e620a8c17686cf0da611f4348871101022d1c0c9819d0ff72d7419b8baa8fe718240e081bf1a4e0214346868f1a2a1b443f9471f963e2f04151846904662852003c1c1037e349c001871f000e0224346868f1a2a1a5436887fb163e379c5e047fb8c121fce17682a3162a15847b183f4800f07040df8d270fe6015c003833703421fea003c6090b9a2c2c0038b5c8ff718242e68b131756001e1518469000d1fce02b8b4f16ca067419b8bb28e3f000c398871f178210cc5ed4731962a10cc58c471f8c120a8c17686cf0d2a3d8c06d468380522ce45878b8f0c120bb436786d308fa1a543488711170e013c5a083490102000c06d862988ce314a1a4c19d03262e1419b8b5680ff0d2403f8b6c8c17398c59c802909ee13c427584f508360684040805b00ae34b45ab8cf50306314c23389448be737cc042407f95fa0d2403f82431ebe095c12c82410b3a2bea03fcafd15da17cc1a48b7d0b9a2ce4304856304121ae439885dd08ce1b4435d82ed05722dbc7b181f11672085c0148013002a0e041c682b109ee06ec278804f169611d42d482410c162694068807f0836110c7348bd680ff20240dd89a50d22299467a8629129604ec03f86828c5306440c1808100ae2d82305c5a9169613ac27884f709ea335c1c0838707161884138856f0b7e31cc5d783250aae0c240ce86431e0a)) (q (ReplayFast.packedGroup 6 0xe2c1928cf509e213d425c81830e3e1cec14f8b850c9e2e4a39dc1bb133a294c4a181410e6f06845a2471f87020e2c1928b0f16122c4c0ce830912ad1b3e08788b88d9b13c427a8271066e193660c84b88b8b001c0f98381071a07040df8d2705560acc410844319ea07040df83e903f6009c0278d2700520e041c5843d18a62d2c14f819f0b8a0cdc1928baf0612060c4a045c584ae2d84106868d0d7a39fc6df8271175d0fe630e85c0856707040df83e903f6009c0278d2707de2b9c57c8aff0e3e183c14f8dbf15d20e041c5827115e60c941848a5b0c3a2c120f9c1bf038207cc5738af915e21cec1fc85c515fe0ae42c7860f0c9a349c5778035053e0bb436786cd0d7a1cdc1598d408c9b2be42178af48b8b0fe420d864d0b360fa42e243f98e7607cc57c8ae70c9a001c2b583e9037e070448485d10c2e292c0fc8d27004e2bd402685ed08ca2ba410883f89497001c32689090c2e17442b5838d0702287e15585ec92131cec0f98af115f22b9c326838d037e0e041c381c1059a2bfc15c860f1212349c22182ab15de0a7c525490995f22b9c57a8465143e2a2c2df8a928e7707cc5788af915ce1934003838d037e0e1c0e0824304923d7c5798d271ca62bd45748465093632ac1668aff05722a3a0f9c64d037e07040f9824b04c23d7c5888b9d172e349c7298b991686119424d812b121107ce32680070ad60fa41c681bf070207040f98b1100b22ed439d8b67010a1a2c3a08d9b17522c7a39dcbb503e62c4402c81bf0382349c39d8a83163e2efe0428d5d1b352ed60f98821887a2c620f9c1f307d219342cd88208e77193439d80069043106c27b838d09e20e1c0e081bd0b8a0b34410847a8ff32eec5c3860f1cb51cbe02c872f1b351716003856b071a06fc1c081c10ba2185c2f685c5055608440fc802683e71934003856b07d20e340df8381038207cc3fc8ba98ba2185c2f682ab03f2009c1088caa8ff300ac1f481bf03821fe40fc8027009a2ea402c80850d1a1a2c68a87411b362f6c5e08b4f08ca31025d4c7f9038206fc1f481f9004e01345ce8ba317322d0c30784651cae067c04447f980561fe45ce8b9917063a5c511cd1319651fe60158059010a1a3434586bd0e82366c5c78e97178107ce326859b07d2001c1c681bf07020704693844305561cec0f980590ff107ce0e081bf1a4e15ac0f987f9973a2e8c5c1860f053e299430e8ba883e700ac042868f0dbe1a2c3a0868d0d7a07040df8d27037607cc6cd8b8f053e08143fc87f7133a009c0278b4f0b8204f4303867b01a2121c5ed473b8c2e1cea326c489071a06fc1c081c116362bec5eb8b9f04962ed45f28a23177a349c1558b8b05020a7c32688b294472ed45f28059049600ac2328433010a1a343458d150e820fd4299870f14452ed602c824b005606fc0e0860f0572366c36186c50da21a441768085053e10cc5c58d2717792e861308bb0971b0cdc5b14b6b96222e8c5cd873516592d9e015803116292c762ce8b1c91af235c5b388c905b623f25b3c2d905c2235246bc8c511c60b9c46b4b658b1a353a5a8c68d0d7a29245e34b3984ae09845c24b1d84e2170a57ecd3701b52b466768d9a950700bc0158b0e9493095c74b4a2388e22cda4a5c0bb1ba9251613685c2904b106c41284211a7a2f2a412c41b1a7a2ef2244c0070912106c6928813904a10e4409482595f210c457a48218256047a404c04d168e00ac5e0838d03760e1c1688b310176015415d8825144626bc4108215150604f40a0867b0d1a02023f9cc59066e0a12152cbb9054a2e1a2f9c5f31c390a9602d82a48ec7021402d8b748e9313dc27884748e7f019c3a1473581762b42326c471024916ae12c8e708913001c244864d0ca216aa388c02b011202140d0819900b22e145ab8337170519361328007037e070432b86510c9a16b469387350e222c845da8b911d0e016419c8ba48e6b09945918b931d0e39a402d805517d62f4c2388b3a8e2307040df8d2707ce099432c8b25172a3a1c73480590e6916b65e18659178d122600386510b56099424445ab960219645824489800e1934328865700621cfc3f986ed1a2a35143928df70912387430a85ab101216b402d840d099a021a2d6c71117a116ae02c80848913001c32b873f0fe634543928df70de21b7c326865107de16ac2c385ad09111c4627884f517a62e6c31687488913001c4a587310e22202423881251e8a1222388c61908a62fbc25987108e7f00c432686510aba1a343488d150e520fdc6fb84c3128a161c2c4873107d21d8c39f8c031641251634887291bee252c3458d451c3a10343038615128a1cc24a5cbed0cb22fa24a2c5a10ba20fa434887291bee1a2c3a0868d1a2a1d8c02c822d056a1812206c05b0819202658c8bdb1cce11c459a47118e222daa3f9c26500621bac6cc8b71011202140c887f300b206ec5d28dc916851fce0dd8089032206643f9833702be0c845b347f3866e2cf23d7c1bf037601340ae47639b5e2f7439fc7350cb22fba39ac5730c5a19645f68ba90e6717446b0473197aa19645e8472d837e06ec0ae471183320222369c1bf0382154c6c146ab8836100a33bc05b04b619da341c24f0cef0684043462989ee13c42eec5970b3611d21fcc49b14710bae2b586170b81085e23288cc800f001c5bd420d80ae) (ReplayFast.packedGroup 6 0x2f457c81f31792016c0da8b190912037427b84f108ea11dc09f81c3173a316406d8243017e314a09fc1f309120374003841b027502f6003848903e603742b584f7071a06fc1c084f1038202f409f81b508ea11dc30b8de30556349c41280db02d611945dc8b990387092c6db416b962e2c442ca816a836b06fc0e08a831a4e2d9a0b5c05b1a9e102c125825704c21c045888b0f16261a4c729833701062c240c98b0a827f02f424481f301ba001c27b838d037e0e0427881c115ce119457a8d27055604fa05ec007091207cc06e84f7037e13c40e080bd15ce2bdc0b58aef1a4e2bd401b841d0e9211dc5828659160215941fa86ed1a8a34bc57880db84da3162001c41d006e121c61c870500061a5406d416b83e613dc278847507020e3410082ab000e12240f98de301b904ee2b5816a817b001c24481f301ba15ac05e841b084e04ec5e7816b8c2e34f209dc4f709e2361a05ec007091207cc06e856b037e070405e8b1700b604ec121824b04ae2c445878d27093e2d9c58a8607185904ee02d81bf038204ec5878d2716ce2c54042868d1a2a37041fa413b80b6001c1c68381040200bc15580850d1e1b7c1778de3163d02f624481f301ba001c1c68381005602f4100825705660aac09d8bb91bc6392c5e0413b82d602f412b8381071a080415581f30ffa013c09d8b4904ae00ac02d80be817b05ac24481f301ba001c27b838d070213c427584f5017a0aac69681b51ebe2ce419b833916ae12fc5c984ad14d106d672581c2817b05ac0158007091207cc06e856b037e070469382f5177202f4121826d17360164042868d1a2a0fd42b28730817b07040df81f9037602f450a89910fc6009c0268219169228a40a58a38817b07040df8d27177200ac0da824b04c22e6c5d6859d04820cdc729849f056a2d7c5a4860701790bd6015848903e60374003805b05ea1c0434980850a6f090c29b43f397820fcc598453789ee13c424bccab08e90bd602d81c1037e349c0b5802b091207cc06e800705ea0984042868d1a2a125c1368538892f07cc45d812509ee13c4697840b0a6611d41fa83f398b22e6217ac05b038206fc693802b05ea0fcc24b85370a7334bc2058d73173114de729805b038206fc693856b066e127c303861718722f045a38b5d032638da24bce5300b607040df8d270dea1a4c0428083049614dc19b8339092e2d743858bc48a6f06440df81bd1686064c5ac833b031e2e9c25285910819125e02d82f50ad6167424b449f8b3a170a24bce4318590fce02d81c1037e349c0158bab07e6092c5cb84970d1a1c14041849f0de21a5c03f8b2f18b20bbc5d9449f832207040df8d27175606f41fa8533081a1ebc2528b45031e064c5ad44979a2a1d3a1f9c1c1037e349c5d581f90376021450a89910fc61a340138d15009a08641f98b45029628a217ac26d04ee34bc5cb42ef8c1e121a0b5c007091207cc0b580dc8387378c5c7416b852e13dc278813f9bc611d206ec1bf0376070458d8afb17ae2f2c015842707c2016c0b580dd053e2e2c0fc8d27089e2ef44e288411086033c013804d169a04fc34680850106092c1308193173e2e345d8413f9a2a19ec09f83f281bb2c6c57d8bd7179605ac02d8427005606fc0dd81c101ba2e2c0fc8d27089e2ef44e28a611086009c0268219169a2a8c0a0814b01061bbc1f940dd80b6109c01580dc82d7016c213802b037e07042328bbd1a4e2e2c06ec257017f370474440bd80ae04b40c980830d1a1a2c3478d150d2a1a7c36883f507e6036c06e816f02d60bbc29b8539093e125c0a580bf017a070c28b83b505ea0f420f9c48903e62de2159c433144629220f9c1f3000e0e341c0856b0566174430b8cab04da287a1fcc27119550ace003856b038206fc1f481f303f6009c01485a9071a13c41c384f505660fe413883371c760ce416884b918e6316c2e287110b8618745f0471188361c445e08bc516ba183c2558e730c3a2f1a388c4f109ea12e420d871116462fac5b484650c1e015c0cc84871caa020a388c41b0e22119458f8b0b0c1e12ac739861d16491c46320890a8b8b13c427a84b915ce2be457a8aeb16061194255890a87f3001c2b581f30b52171420d83f9056617145828bc708662f82366c437087a2eea2e2c2b3038206fc1f481f303f6009c00386cd0b8a18745928bb704c20684044868d16a234545f08bc7172a11940268c4116a5171636682b303e617145928bb704c2398c5f087110c1e2fb2388c68d0d7a09845e38465149228f41368b948b8b1b3415981c1037e0fa40f981fb004e00a400385c516262c541308e630d1a34546cc86591641171636682b3000e15ac0f985a90b8a2eec5d782611cc61a3435e8a49128a314a2e2c6cd056607040df83e903e607ec01380290b52001c3888bc117561714307826101121a3435e871f04da202462d88c28e3f2e1c726865917851c4623280290e22183c5d982611cc61a3468a8cb318822e3c0268b4e8e23001c2b5838d0702170c13682ab14da0a7c32c8b850caa2e42366c00715e62c1432a8659160117160d08baa8967146475d42b3800e15ac0e081bf07d207cc0fd8027071a0e040dd838b1a4e110c02782ab19ea0acc2e286cd16720c9441084b3035e1c7c39d829f18a61c445c78b410d1e183c1a486df123e035c24348218702)))) (q (q (ReplayFast.packedGroup 6 0x3740da80a301362f5c1398caa813702f406e81fb0b52028c5dd81bf0382026c04e8043004e0fa45e4841f01b6098c5d7833907b62f7c3248bdc81b706ec3d5875f0fc2029c3c587e502861ebc5a5409d81462c6406e809b017a07ec2d48bbb071a0e040dd82ab05ea314c12c80db142a027450983f1142d026e05e80dd03f616a40518bbb0aba2c6400381b50ba20e340df83810382090c137826b175e0aac17a8c531d261af4392809b004e0fa42a08bc90bda107c2c386071c39026e6298baf07020e2c020809b16960c9418488c6814702f406e81fb0b520e340df838103760e2c0e08b0d0412090c139826f04d60aac1f983e9004e010404d80a3013e0c942c88217086207cc5a3888d10ea05044634217977a2e2c14f821687e70fcc5de8b8b1796119401b829f0ad2350420e86299a260fd21f9c4f709e213ac27a86150dbe0fcc6018c4b0dea161c34285ab1a590fce5dc8b870b0e16ac2af8df0841302f406e81fb0b52082431483f30dbf10942188bb887e718a410480dd036a168c12082b5161a17bc05e81fb0b5208a436f8bb907e6161c030894a8dbf07040df80dd03f61b7c01381b518b22c3423281270ee91b7e1048615000e037405e81fb0b5206d46558b0d071a0e0402182ab18561b7a314c209000e037405e81fb0b5206d42d18cab04822c341c681bf070207041f4802700860aac31486df18061bd434285ab16d91b7e02181bb03e61c2c04e8a128c53185421885ff03e61c2c50d4209800e037405e81fb0b5206d46558c59161a0e340df838103822ef42328caf07d2009c021804105562e2c5a6829f0ad20822256cf65004d11f61e58372836b02f406e81fb0b5206fc0dd81b5095a090c137826b0c5211f45878b1b163e2c54589803d0abe10c46fb87250d7a082c12e8303161201040b1447d817a03740fd85a9036a12b4121826b0c520e041c682ab09ee13c423a826b03f616a427b81bf037613c40e081bd07d2009c04d80a30b2211ec08f82b508fa085c21886de8c532c645dd8bdb17ae314c21a8e68895b06d405e80dd03f606fc0e08629095a2c645ed8bd70c1a1d241f48e3b004e0ad40218c5304b21c162d587019cd61ae2256c0bd01ba07ec27b81bf09e2070425680430e0112b605e80dd036a18a40fd85a9071a0e041c382ab0e0a01043a48e3b056a0b44256847d021e085a23ecbbd170e2f0438587f908fa16aa256cb1b162a10c4256470b977a09645c3470589ee06fc27881c10e03009c379c3e908e918a614b86ed0c520bd2376c0431c0118a60fd85a903e618a42188b1b0dbf0a7c5c5462983f616a40f981bf038202fc37983e9004e00a402084ad053e11945c58cc7188512b65878b1b163e2c2412c86150b06126c65641b589ee02f406e800709e215ac139859d036a11d217acb19053e314a0f9c1f31629000e232800282d718742e1413f96da09545b840dd817a001c1c68381070e04fc15586ed01ba0b343a4816b04863d5c2b58629036b111c2e3416b82d612b4586416b8dbe1fba06ec0dd000e02f45bb813f07020e34155816b05ea06d2379c4f709e213ac27a8b17053e34b2376c0dd02d60e041c6813f05562ddc05e80070de60bd437646f3836a1bb65b782b916f906d627b84f109d613d42388b171a5a2f2c14f85ab0c2a1aec3798c0317722f542d48619100d03761c0838d027e0aac5bb80bd000e06d406e86791bc63d5c244829f0b8a16ac35d86f30dda300c7b646ed8aea01142d4876101b602a420145c5966e0adc5cf448997060adc59540dd836a0e1c1c682cb070204fc15581bb01ba1fb43d680d7102903765bb81b5070e0e34165816b070204fc15580bd000e06fc0e085a90912037401385c51eae1b7c14f8b8708622e2a36fc8c50136283a2e2c4f709e214e22d4c1bf03820f9c0228026891306d41c3838d059605ac1c0813f055602f400384f7037e06ec27881c101ba009c2448f570a73378c23d4489813a164404d8a1c836b0e340b58381027e0aac5bb80bd000e13dc0df84f103822c5c5888b07161e0fa4122847b0912009c0228b15036a378c3638b1a89130e1c1c682cb16222c1c15b81270ecd06d658a8de308622c6a0b5c16b080e0e041c6813f05562ddc05e8007036a1d2417a84890a72109420e8bbc8a733d5c0dd8539013a164404d8a3316e5164647f889501ae232a04ec0a3013a222c45d80d7116514e67ab81bf038214e401344899eae06fc0e08045004e122429cc53916da0a7c06d80a90ec114e63fb84ad853e2db2244c41b1bf10bd60038381071a04fc1558de2836b2c44587824503690bbe1868c22836b06fc0e081b5162a15d40228403004e106c2a88cb50bda2c7c30c8b24836b165420e8cb5163e378c58d8615157105ae1c0838d027e0aac5bb800707ce00542a0854f0bda181c0b58b151622216c20e8595196a2c7c6f18ab9163505ae0b5854f07020e3409f82ab000e15042f68b77017a0e1c76c81b483e70a7c5c341b58a9e15042f683e7080e13dc27881c1037a047c23a8de30c323d5c5e38465083a210c05487e282d713dc2038d66827f2ddc0e081bf03f202f4021802701ba2c340e081bf03f2010c0138d2716e6119420e8775108602a43f18b6f049a09245bc8b711ca62cfc24d884e81bb0fa45ba40db837e07043eb87d9004d02fe2038748817b) (q (ReplayFast.packedGroup 6 0x37dc5ed425d80aa2cd2117c2a5049202d42ad83d10096011c024822f0c2a0c3c238825d0aba0cec6fb8e1d171e2d3c2c28e8d17d60ce45d9433b8e4a1ca468a86bd0d220fdc042808900ae0cec59e83370e6d0cee342834884bb2e1c5a3855f1782160c2da87250e521af4348825d041a1fea187c6150096012402383e9016a2dec19f8b87168e2cc42af8055010a1a3434886bd0e52082c2da830f0b0a160c5e18bc506762f0219fc6150092011c1f4807d016a2dec0dd833f025203c414b86930d1a1a4435e87290e0e37dc70e8b410b0a12842ee4693810a0154594433f8dea34543498725010a387402a80570b0a2c9c19f8b3a8d0b051410545dd971e2e4c5c8833b8ba218b42b98d60845f09241e880470ab602d41178085011201640cf8b42845f09241e880470096004c2ad82a5045e1a44394868d1a2a0fa405a8b7b17320cec5a186150ba216842508e1d174a16142b98ba70c5a155a117c0b50d161d0411743d1854a0fa4314855b049202d40dd81c101e60a5c1e887070d761a4404285a980b22dba1e8cb7b038206ec07982a7052e0fa431480b51706185402c80bd010a2e3c34587410e260f422adc2a507d2092403e8b7b005200c4017802d0c52348c2ad43d188e20f422adcb87168e15dc09f82a7044e0c7414142a584922dec3a482a5005200c401781bb038203cc1538d23170d0a9615280b50ab61a343b1455b816a2dec27b81bb09e213ac27a81c10d7a03cc14b82a70e0e156c69642a596f617441528049001a02d414b80e70b521af43838b6c8b5316a437c8dfd16e916a60e081bd00b6016402a8b9b16660b2408f42a58092011c02580b5054a1a34042805b00b2015c5dc8b4917122e6c5af855d1d1a0cdc5d642a5816a2dec35e85a9168e0a945c386070abe082c2f6830f0ae62f0a2d4c6bd1a2a02d45bd855d07ee156c5a48b890942082c5e88303028a15cc044863d0bda1a4431686070e522f4c2c28e1c8ab702d47ad4537852e03ca1e8c1bb03822cac18dc2a701e5092605a800704920f44039831b0a6e156c5888b9b1c962e8a2adc0b5000e0f44039831b049214dc2d4807100a616242ee8b67005600b458b8b0b0d7e2c7c584873f0e8e156c5898df5164117760038053016a0214345874119720ae405a85891a9e2f3a2d4c00700a62c6c5cf8be500562efa18dc00707a201cc124831b0b522f2c58d8b9f0056070a2d4c24907a20c6c0038053001a02d42d486c50d220214044802b005a06443968b088b5302d412483d10b520c6c3428b7b0ba2001c03880730032006c1c084eb0dda161c6a7802b0d7e167c2ee81648ddb02d412483d1000e01c40398b9b1b1e2d7a342c00700e6014c15a81070dda2f2c5cd868519711bb600380530dda2c6c5cf802b0b2a3912376c00700a601f4376861508a2241a342c00700a61b14348868501091bb658c8b9d00563d9c65c431b86362f5c2168bc88d7f2c6c5858b11164610b438645a98b521a160158b0c8b53001c12483d100e62dec30c8bd50d0a16a40e18b9e8d0b161c21680b51a9d19362ae83f48bbb174430c86048a6f14dc21685a9884e2f5a29bcbcb087e2f2224bcb2b1ad22e3a1e8c249195d0cee5cf8ba31bee2e62124c007001a092420d807d16f60cec6fc8812867710f45eb424980ea01ec02980b504922c6c59b8b9f0b8a1a12124c07500f201ec02980b506762cb45938b0700560924042433b80f602d419d868b0e8238845b7433b9cce2c32124c6bf0d1506d65ce82b7166902d65bd8243016a0cec0da8249027e001c03d8243016a0cec124813f000e06d4039833b09ee13c423f85d1016a090c1c584f5036a0f441328257171615dc09f8007003600346b08225063e0ce431943d184ca2e8205ac4f709e217741e88243027e001c2b580b50b8e39bc208844c827f012409f43d1816a090c7af859d07a205ac58243d1816a3d7c12182570b3a2e540b5c56b02d50026004816e867702d4576424996da097c5bc41f3834602b209fc577054e088a05ac1f316de01b405a8243000e1bb409f41f3816a09245b840b5848602d40f983391a7613c40d284f5067212e427b8d55092d07ce05a81a5048613c427a833b03e615ac223864d1aa90cee29b81f2831f048400340b5848613dc27880b5031e01a4036806f00d62d6412685a8831f02d412181bf037a001c01f80b30dda1c2c5aa818f06760f42385cf57066e2d5c12c8b628ddb0a9c37645a996c632ac23f43d189e213d422384b4816b02d40cac00d007e001a05ac70b0b520f440b3824309e213d405980ad000e04843888f57088e12dc3968195048a02d2388c4f7037e13c40e081fb095916a61e882430e1602cc2d481fb1ec11c2e27b84f11a7d0f4612184f709e215dc11182a71a7e001a0cac4f509e2059c25b8b9b17322d0c254849b032a25ca0f0c6ef1bf5077e0ef81e107a11a163428e668dbf092c15b81971d1e1a166ae822a8c930e341c081bb038203b40788049055918a60df81c103f601ec01345f38ad200f46ac8d408b23091c04243f38a32079218dc42706350c2640985f317750bd65ed8d9b1739085e67383cc841301ec71d41f396f209345b741b5849609945cf40dd89ee13c423d40db9be61c8205ec2b91bda366a051c42b0e3102760cc84a91a99026e01e85690c523a5a003c0bd000e) (ReplayFast.packedGroup 6 0xf0c79645178a32125c0f1863f02ce12e227ac4ff090614a2278c5071e91132e28383cd1a023d22256c1d91e7a03ba24bc3bd0ccd12261198d8488230eac2d2440d81d23bf21fcc18b0e350fbe1c2837b055905a628b816903c50f4628985291a621c542f786ad1af203dc0f2438b8cde345a1c3c52306370434674430f878a3a7a184c17b078e0d0217ac38906fa083c15642d1859a0b440618ec484930e947588326845f1a240f2422b89a22ada0dac049054e089a0cac0310aba161c0ca80870d1a1a2c68a8d4507ee130c20641958b0e00c42ae84d9099a31141fb418f80b232e209dc6bd197503c60278404812f06fc0e0830880a7381c116402980522bb4029809700d2063a04bcb7b012e03c40378cae81e3106c003840116ee10bc5b9409780a6065405a84f7037e13c40e0809701e212b4594838703f63d0440882b716dd03c60ca84f7037e13c40e080a9095a0e1c0fd8f410fb62dbc15b8b28812f0e34278838709ea06f4037809100da01ac047808d059612dc50e89d90455014e0ca80531ade001a029c053016a13c427a806f00da025c04a806900d612dc1c3838d059606f445a8873114222fc0b4822a80a702d40788007070e01b41c68069059604ec029806f09e213d403584b7037a17140da822b1172024c454422b96b20adc59341b5887606d209dc06f09e213d403584b711b222d446f8093099621da029c0f1000e2dec09d806f00a503c60ca8d6e81bb15a401e8248817f00f42b48d4080a713dc278806908fd00a65bd822f0052106c09d8749045e2dec27b84f100a6001c03a82f508f5014e014841b16f610043664029805202fc5ba402981ba00a411780b516f60fa43148d4b00a603c42d48b7307d218a40e081bf004e07e41158031010a1a2c3a08d9b08e20e2a115c30f173103c61f480290c5203c402c8055165903c61c383e9005218a41c682cb038206fc029802703f21b4c06e822f16f6352c05a80f104562cc45cc8b87056e00bc4088085081e1a2c3a08e091842164c5e2422b816a00a41f4862903f20c3c01880850d161d040dd81c101e60a5c2f9848904550c3e0dd81c1061e2e0a029c0dd045e2dec6a583e9005218a405a81bb0382014c17a831b01e10bd62cd856b0c2e10442e040f1871603c45dd82f500623d9a1c5c1bb03822e3c5e0830f8a6e17ca078c1bb0382183c29b80bd170617cc5cc40dd96f608bc27b84f1000e03c403a80dd1ac614e2078c0b5017e001c0298b7b045e2c5c01580850d161d0465780731736366c0788bce81bb00a4003801b045e18a403c807501ba0e2c1c3834081bb2dec13b8cab01b902fe014822f037e06ec05f802b005a0c3c5418b091ca62c4c0b183230caa2c82187cb7b045e00a405f802f006215ac1878405170d0c3e5bd80290376070418d40bf861e02fa19fc26d027d0c3e014830f16f608bc30b85971ade2dec2e8840709ee13c4302810f08ed0ce600d8d6a861f101c5bd822f000e0c3c078c5d10c2e165c078430f80b602d4042868b1a8a1d045bd822f0ad60c3c19c859d1a9e14cc2c68b1f1d12125c13685c30c3a2fb219cc40716d619e46ff430f80b602143458741000e01cc5be8d9b16dd03c627b84f101e21812124c3f51a263502078c11b08ed00a61248749045e00a42ce824916f613dc2788339059211da014c02904920034003804900962dec11780b5071a06ec1c38b9917062e6c02d84210e92165c19c82cb021e17cc14b80f080530164124802916f608bc05a830f0e92165c19c82b5067e0f445e985931c890f462ca8d96867f2dec05a8249045e0c3c3a48597002615ac00a85d10aae00340038047009600a43168059010a070c3468bb916923d645e8430f801a001c025830f084210cc5e4430f9772109c5dd4249801a001c117824900b2166c0248047009600a4009801516f615ac05a86cd061e0cfc5a080850be61a2c14b87411b36378c5a7433f80961b3402c8029016a0214346868b1a2a1d046cd8e83009202d45bd85330ad208b45c782b50673174430b8604861f1b3402c80b516f62d1c5c3819f1bf61cbc73e868b17822f0c3a085d10aae18b45e285930e1e11c45984249845e0034003804904922dbc0258029016a0c3c19c819f01121a3468a86bd067e2eac7308b84867f0034003804b009200a45bd833f170e12845c8865917290cfe05a8b7b067e39342d643498ad23a3219fc5691c610cee19d88790286224219dc14b028a21ba19cc00d016a2dec1c681bb070e09c41fc820905a2316c45e888b0286052c4398363116d0c3e0068007008e2cfa124c00d000e012c366422f80fa2dec124822f083610044098b78861307e40248026845f08bc5bc42a58aea09760258404845f09245bd81bb038208bc12e8029005e03cc1538c5284bb08bc152824904ba0c2419f83e9061d0c2612482a5045e09741f48309061f18a40258bba86130a941178339016a06fc0e083091a4e314c5ed8b9d0abe0c3a19cc0b500a601ec03a833b1739097612e822f054a0ce419fcb9d00b202d4238833b966a3d9c389433984ba0fbc11780b506110c3e02c8742861301f45ed85830c1a2e7402c830884bb02d415283e90c52092402380490aba0cec117807d0376097434686bd061e11c46298707052e39e212ec3e90c52011c024855d0676021412e8471061f))) (q (q (ReplayFast.packedGroup 6 0x12da5bec07100e6284a46dc8db05b223325bdcb7b05b23d0a5bdc4db11952dde15d82b718cd2dd63708528926332a4207890189a2136c48048a589be134449848a391460b644524b738a260ed411748ab89a222aa5b8c4df12b92dbe10b81e48457136c1154b6b89a2233a5b4c4d114012d9e074812a92bb13444ae447f89e611fa4b9c4d112e51f963a686ad05160f143f24b63821a07a25b0c10d1e5d2d7e052812896bb0f1c1c34b5b989a3a746374603847a180c1674b078c6e2c1a18dc52307860c6a5acc5070c512d5e1198eea96ab362410f81d286630e3c19882ca96a7021c35b8d40967f2cfc5a98556964f03ac0a981d296432c9c5904b538672008408f4b5188e2112a5a7c27f04fa02ac2e04b4d847e0d1a5a5c20314612d260db81b913190b160ba82c4828b05040a24b47948e080c53c4b458406317a541cea71df21972519c1131466009a3fdc3bd15063b4a0b0cf0d1e7a05821a1c3c504660ef428c84890ff60d0a5a1c3ad071d2d062bc863c941f16f45074b0787322c1c5844b3f803e006408f4b3d89862742188c39902820c443144b3b8bd22c1432e4b3985fe0d0a59bc233078a251238cc4e51c2d18ce1db8718892312443194b358d5a1d343f2411d823a35e20b8c391165505b61df8ee8800b05c4002816c9667103c2284145828a2742598c34f147a18a2597c1f903f609fa583c14b160d2cb61cf83d896570edc5894b298dc61d347694b1b892e0fcc78181e30c7e03dc2f7816716352c9e1a8835712c12c963a88ed287a70e8c1e94b23874619bc1eac3bf07a92c86550835b12b10f561b283d4963f0f0c1c54b1b8466341a58cc3c504660d9458c86b10eaa125c781863f0bde3c4a58cc365077a14641f981e301ee059c58bc30f0712122258ac5ff1e492c2e1e28b0a96270d441e642c585fa1222063c2c5018d2c4611d82ca961f0bf41c74b0d8d5a0fca585c6ad0e9a1fbc1c487e496130e64282814b03911f961de87e486231aa436c8310960f34441894b0585620ab4581c0491c552c0614884ac95ff0124023832487af0ea42eb83d695f729b4371475787820e2a10ac2150ead2be628c83bd03c50fce1de83f295470e9c5514ae995d2010c1924aa382aa2a8c77e4af7873a1bda57ac7310aad2bce20789438a3e250a578c5ef01ee0b3a38cc7190cd12bbe148845895db07f40fd82cc95d73c0c1de85191d712ba61928a930445180630086030aad2b9e2f78f02957306240c280269493011c024832a8baf29242c240c7818e175a404c4d915bd05661d3815910112a8e5498e8106491fbe28c83bd0d5a1d343f74a93864a15ec1944a8b8c7e12fa389c2f70e252a0e3aa86b102d129b63a684968317062c50945ad88c616b2534c5230cf92986343875484a309445f98c6104a631ba529c5e90ce9292e0dd8cfa94930c847864a3d9a020f32511c505144528e62868f0d0642198a519c1790e3528a628283951447050c0e4474f82fe3bba18cc38906320ab21aec74f14620d744b04317874a0c5c15684eb063e198a012c015004a057250fc3a50c7617ac32e47fb8c7e059c3fd4a1d82261c6a50dc6410965285e2f0873f8e7e155a3fcc3bd0a321fe47814945877a2512509c2f70681283e2dc855693b333c46bf82b0938b103c39bc51f08e9099e28f873684a3099c128824f17ed099e632826717e126761dd8ed293230bdc0bd89910611209629181eb104a33a24c8c3450b4e090403981e68cd718fc335494585160b2c64b80f70bde25141f94957843609224a5cce505a525166728f029287373425b494187120cb2484c63f092d23661ca8393134522f628281c8915317a417a45d98a3e14e227bc4f70bb1216e0668841841e0aba412c17302252086149873e8e6f1cdc25b4813881e1132408c3a91d99196e32d8cfd1e69202610a83248eaf055c19247198e321d5a3fec40f08f11fee24b87f999ca078a3f7c4971d42078a39dc1ff0e751f967818d1d07e514d6147838e823305e429a41138232044a08bc1bf05f233e2088c11702211f6610c815706551c36277870c8f5f08646b847ab80ee09023c5c15102b2009a3b1c3b506b6085c0b442838b7e0a0a3a7c35906b624fa3a4c38906fe0c9a088c111004d1d1e17d86328e7f115c2ec473b85f2009a39bc4f308e91cc617d838e8e5f0e3c682828f0aad1bce1f586f2862f0e9418b472d84360aba395c219055d1c865c08cfa862f0ab418b838e8e3f0d6c63b4283846602ac14147198dd20f32389c3c7071d1c4610782f506491c3614785d88e1717dc2fd85568deb0e9c0eb46ed841e0a1236fc51f08f517f614582ac8bf317e42fe85568da7095c744441f881a3b3a0cac41f03291b36125872e8d8f016436f468380b21a0a33bc42b0ced1afe12c8e86896300f425846938b0e38d2344c26d1c7d1a162188c4a8cf310c436343fd8af20ff2169c3bb1dc90ace01782b28127024c169420d805a0832314c3991d6918261d28ec88beb00e473f45dd806a32ca2e6c03b1b8d171626d8e22851307d414444f1873613c224bc519092d16b601e8e4e844315ec11044a1807612822d4c06b0e5516961d58ea48b2b0934710458d8c12163415d85cd0be906d62bb81b481e315e4078459387d218a22c2c50d1e35156e13c8e948a7301ec67a4517877a1ab43a685168a6f) (ReplayFast.packedGroup 6 0x2c0a33cc06b0082376a2c8c02f0b2119de02c824b010918be13c813e8b9722d477645c5968e2ad22ddc9070902243a2bfc48511fd14c63148db502d113761d1867107b112461cf8c1a88f716e43104419877a3b4a1f7c3911625086e1cc81c8818f01cc2ac4025883211e2007c0c7074e0094007861d1471003e06383a7004a003c30c8a38801f031c007802507de188432c87e106c2086a141c3690505065602d819488e700bc33b446f849a19e2162c369058911b62b68b1c88d70e6479f438d822a2bba180c30109210e061c680290bb60e0415842c79e820b1a1e8c3bd07a1077e0dc81de85f700f472f42d195da0b4212ec5191e4d03fe03880fe84a30f7c3a5421b81ca037c31083a7027e0bdc196812902a2043c0848d770e7e114c6a1893a818f00941a683ef001e19bc09580cd1752031c30d8129021a11c4228821a818f003c063866f004a17a41f7812b019a0d3423d8621021a09442dd8b9b04b909465d4821b914a2dc41da813509b9031e00782fb018d04d61ca870c818f003c1f7866f0252043c07b8025069a0d845b888a50a260ed40f286ad0dc60f341ca8393123a0b744cc4025801e031c5b380250c32003c06383ef0256039c09a801b002e057410d4135818e009430d86ed0bf617fc1f7824104a204d217dc10d025104d649d8b3312e5009600780c716ce031c1d283ef0bd218843af82fb026a16e44548609041e18e4192802509d104d6063800f0bd2188417d83ef0256039c20283a50ebe11ec08489731026171c2e285490b36166428f82671dc604d425a42fb8ada255a063c3ef001e0bec30c861b0bf617dc1d480c7025211b4239899303f624841288788818f0bec30c85f70bf6186c00787b10206031c2bf812a85f7003c29883e9025604a4084810308d611bc1d482fb0a1a3cf47868b9513b235dc39d876f02a218bc24985431242196440985c70c410bee17d8659149203ca17dc3e90c42166c1d480f3123e292431d82fa8a630fbc00785310c3a19642e545318c4214c44a0856d075204ac23c8103021209743ef86f50ede171c490878b0de6147c2e247df85ee247a3b7c5490a961e2a1f7c36307de186c3d887e30dda316412883a50c321d7c00787df08e2114408181090bde20845d4876f1e02086a410c3a518351f8e3ef800f0f62040c3f081b302ae03ca3f0c12b001d086e1d4875f0bee17ec10d457f8752247c079838307520054009804b1746012479a84eb0afe2bd23b7c7e10fc612043b747b18252003a39fc1fb1c311c66268898887df19bc78a8363036606c40a7818302720bdc00781290212043409580c30752247c2f4875f0c423b8c5d783e90a6209744a0832307de2e1c5d387b10fde1a9466e470d947a072a17cc14f05f1196e09c81a889ef0ed46a344ed85760fca007c00f0c362404498845088f72e941d2861d09da1c643af83e90b3611ec5d0838d09ed11ee30d87190b3618741f4847b0e1a2e82276c61b08f112de28f84b688ff13b423f42fb83fe0bea20cc6df08310bee1c482fb0e7d003e007893108f10926272894084373cd41d2875f04920ca410d882089d3155c1478a1688f717a41d2859b08f61d7c27484570cb525061d48662916b2dd43aa48258a223bb2410c2fb0e151f7e0aa81b28cb70ea432d86628023007400880ee8f5f11a4604400f8cde003a3b7cbbf0fbd003e410800f0c362dec3768c5904a218641d2875f08e617dc2fd847108da17fc2f789930ede18ec31c865b037a2cfa3b7c6ed04922ea4737844f116a2e241dd8d308ebf07e45dd400f96f60e9441084730bee17ec23885ff0c36186451c8b9d089e1d7c0078b8c8ebf0e9451c876f070a1d7a3b7c3a5055a1ebc158475f837a0e9451c8d050cb6250410c820f171a20943b7875f05ba1da24a0c3a512812e761f383a51cde0ab46ba8385009e2e725e0c50d0cc52dee337882108e217fc30d8b7a93272e5428683ed13252dee2288b7a977f0edc6984b8d89b6137c43e4713837a1c4a265c39b09951dc63ba84810ee127663c581d6801f0e944ec800f00e22e346ba47d9874a08643ec831906492ef61ca81ca977707f41564bb98d4e1b945dbc3b707992ed627f84fd151d2ece2ed802896f72dec11542f9891e0be23d8c4db0f612ec60c18a1297132e2445c4baf8ada15c41934821904224025d6c3a914712eae6868f3d1af92ea628084ff09fa272a5d3c4c509a2281218cc3a506312e6627f84fd109d208641089310a622e9c22783a91732198c31d8404974f208449885bb080a11325d2c5e90c4120864988821089e013c02883a90c42196417b832c904324c4298861d0b6e2e944108ba2974b14c4007852319aa2e8e009801517430ea44c9cf350cc5247648e84d313252e7e28084fd11312e760098219062e0a3c79a8b909737103c4b94b998bca101239dc3a70e760ca419381f90f152e560dd850d09f124860fc8b94923f2bfc07942f985f2383a007c00f001a047a397c3a50e5d137648f84dd099e248248fc4df123d2e5e26d8ed0972b07ec13e4b938d4e13c25c8c3a51d650976095825d089925ce26f8972971f01bc02180b092e713144b94b8d83560c740d8478989be1e225c5c157029e044a5c4c481117524ee26f84db1275228e45188a6970f13145c2c4d1158125066ba82af055a011c4a04b8382fa)) (q (ReplayFast.packedGroup 6 0xf761528b410cc50f4600a85770e65025e00a8097000d019e2788b09140100561f6877d002a019a010c3631c51005600a83ed098a1df200ac3e907ba0f4423c83eb138a00841f380150fce0b743bb810f10310f46263802082d3042c7974015802a20dc6e184d10ef900863ce8020823f1b8c3ff411d87220d3c1e6408b87923aa2010c3ed0ef9006e1ca8bb6802b00541cf8c1b023a047c1f6877d0042144429487150e9a022c00d801507ba05a41698ec10f8905a608e811f07da1df428885290e2a1d3404583d105a605a21e8c11d023e0fb43be83d1002905a635683e907d61e4c1de825d02d2147c40c411f803600541f6877d09f6140427f85a50f69022e08f801b011600541f6877d09f614042d287be823f022c01087d5077a0fb43be8513023a00541ee85291a621c5435681e501ee35e415d8826823b022c1f6877d07ba0fa41f584750a3e04742628868823b0fb43be848300360fa41ee8479021e03dc1f584750a1e00840458553102e252c1f940218636006e1f6877d0eea13fc00d852301161e0c00a83dd0a2214a438a874d05a604743b4401b87da1df43ba84ff011616ec3ad8015003600842a783d1023d153e1f6877d0eea13fc04585bb0f0600541ee8d790ed20ee439f4541877e15022a4c3bb0e7d022e00a83dd0bd2022a2a0c35f1c9114be1de8168889f329c12a8259048a3322211c10f059d0f9e1f483e70b7e02ac22742238746306a077c3a1183500561f6877d002a019e1f583dd07d211d428f80670f0d022e3378622802b0f9c00a83e908950056045852f07da1df41f383e9089a156c629854f0a8217b41ee8549002a008458e85c3015203bc3d486f31821022e33786250a5e0fb43be808b084600542a089930446314c01080f3182a1bce14f84df0f1d1896312866f0116005429785410b7e088c6298015004203cc60a829f0ec9154e3e684830fa9148e1f483dd08f20fac23a852307da1df42a785490a82154c379462587ba19bc312452f87d20fb43be83dd0a9e15242a083eb0aa611d423c85230a5e1bce2dd8757167d14be1ee83eb138a0fb439d877c87db1bcc1eec3ed0efa0f7433683ed0a5e1df23cfc3b706b604d21f6cb9907da1e7c1f683dd0f9719bc64a479f8a22203c294477182160fe21f6c3ed12821dc43cf806710851e7e1ee87710bfe14442f783e909021f2c4f58f030eaa1ac40f281e301ee059c4a18787898a21123b8c3ed0ee2108c26f87868ee30fb428885ef07d20fac78183bd0eaa1ac40f280f708ee147c39dc4230f3d0fb61ee83e900360fac01085ff07da047c23b851f098a1dda1f6c3dd0ee20fa400d801507ce0fb4225844d0b7e02b4290873a901f0f742f787150e9a203a569c39d15a5037615080dc90a303dc575480f8cd20edc1dd85ff101d213e232846318152126014861116f11ebe63d87af191d1f4607b83f28dc3029c0944665827203340e344c787d20f9c59443dd8bde153c2a48605109207b46e1877d07d20fac1f3851107ba1d5435886e10cca13fc29485bb089a043c263851f08ed19966e1877d0a220fa41f687cd077a078c0b384b710a2130442743dd9b861df41f685110cca3c0c31f8d8b07ba1f42424c1ed1b861df403388490f96144478187550dc213d442145bb8b761e0a594c44d163b15242a083e907ce112c05585c28b77120c3ba457f8b76120c2bf479d89be13443ce4531877214c23cfc4df098a1e7a045c66f0b0a15042a98f0d011602da577cec715dd171e13c85c6962714341d78b131de519761d685e90cb921961d68ec28f4b2ee40e4477d8efa219426c87a4962717a42564b038cde17a47844af585160cd22fec5e90bf92bbe2f68ef295a30edc5684ad386be31223d8c39d0f612b461c88b291655211e1b680b68efb019c42384230ef914862908b82942f029c0d942f585ea18223d8c2f706be0ca2211c3e907ce285a033cad308461ec40338ad095a70f9c3d883e918f11d2e2b1874a95a30fa41f38ad1199e10ec6664ad18852108c6684a498e82356a4abc323055d1bce28d86f2916b146c27c47b187d210bc45a806787d2321464a89570842106c2a485410b8e17046d082430c3a32445fa8c8f04f609e4139856118da314c631803d00ce2b443d84a3985ee0e947734a3786c62ec2340c1f503ee1a0250bc0a708991ea626f87a893270fa41f38f6892af0f9c63d494187d20fac291810d08ed24ee1ac813488cf119c63e44c7890621a43c184c7014e1ea239dc4c509be1e7c05387768a8b158c39d4335866a382a29ec53d0a8a17b2498c06d1bd5247602a843f010912a602b84a8921f157c2da44a9805e065c12d8086894f0e84756409b88ca026a01bc561006d127624e8c3b0956322224ec4a9094e30f224cc49d18621264619449d893a126c63f48ff8ac61ec245ac8b5191a10a464248b58876108c64345b38abe096434945af8b66291c2d78a368b6716c42d98ad2915300f41fb47b1854209546a0425380a2164c73b41f384a6162430a87b080d701ac0f9418f8572063a234c0611bf900de01b84689043016c016819d010d1f8e19181b48fc31bfc6fe47df8aba10e46dc47b18b6a37cc33b478980560212234c46907e91dbe20d8d1e897b15f425e474b85423502029c05f049a0adc2c480528e7f17c4698473b8542095c5a9470d863e) (ReplayFast.packedGroup 6 0xc343494035848a381460f8069006a303401f819b02421ad417d8c81089210046618c9d04f6158c3a582a118ea00e41038c35061633bc6514035848a32d464f809b190211246e280350b2e1d2c72c8c9d1946185c72841a5834a1f9c64447eb8976127451a47e7848a36920d2c245045201bc66280af04f631d41a381a31b9630d2031c06f040208a46f08445193202c4057855f0e8609fc0d280631879131e26387d99aba1e0a3e1c33718791df6121826b054e31a46c9877d183d1ef63298c748f5b195c63a47a7875e2f0218fc31f1c550e060df8591070111661e28f41078a0a2c165823b075a11642c881bf161d11661d683c505160e04695845888eb141423a478380b21e0a035c04100d5142641385088f3309bc4984469884a11a2198c3c506611e060ab87d88eb70e9c3ad44e98dde13a2369c0350da50d2612d8348842b0dbc10a475f877e0e2a295cb0b0dc5056e0fe83ad1402056a0fec3ad0ebd056e0fe81ff01022d0a014c15b00522112154c351026900a60ad87810552176c01481fd03fe17a4295478182b607f40fc82ab075a056a295c081071d056e00387f502b61f5c16e87610fda1ecc295455193b21ffa295c7c3074307ec0fe83c5059a0b2c2f7885082b7056c2a181fb03fa0e8463b8b2f18c21fdc20d8da118e20ae43f683c505990e860fe876107420ec61e28b5687430d843f880070fea1e640ad87ed07660f3437186ad0e9a2b444018f330f860dee3f383f282b70d340ad878d10861d820adc35b000e1fd2076c03515fa3502040c3c7010224841d8837b10d203b42a8854b03f607f40ff81f90a560ad4403815b0c0a3b1c1558b77019a1e041d082e1069a1ef442c88431022141c3d38837105d1e0641f87c70a323ae4783452b90d214ac1e2880c8a57020443487810a1a14ac33a4781810224841d8886901da07f40ff8781069a0f14411815b0f5a205442188110a0e1e4441b880a8f030ec41bd88690aa2150c0fd81fd03f21e041ca83cd0dc61ab43a687eb019a0aac2f688231032252c3e147eb876204d4366850510951e061e287ac87430b843de86cd10b1056e3ee87eb05c21f6a040c92101da0e840408aef0f020f140fd8c6b0aa2152c00980230c0a32841b08a250572056c4058791028230da366c5070269020649080ed0322152c2a181fb03f231ac62f8aef014a0a045fd85c100b200bc040841b0d9a1a2c650819b1aae322a577c54b0a861fac2e18c9b0c2a325255cc24504b2332a490c1f903f6090c49b8d4290d30efc3b347818a96150c5978921015217023b3c869000d0e8607685510a862bba076c0ed0742209c3c083c50ecd1e063b582e10f011d7e2f4875e8bfb0eb42fe493983fe07e46ee4787881e1e1a3cac35b06a21e52076c013003e03b40fe81f9157224e41d682aa957307f40fc83a30556001a1e1c1bd078528ce009801f01d928963d685f10f7928761ca85070391062e1e3818a828714140a1879c941f14143ce4a0197661d7a40bc361102d27ae0fd81fd10463bac49c49d98dc61ab43a6894a85470a8c1508c0489630a7c2584993872a22a23c5c3950f15252e1f98af11e0522a62898501079a04d437180cd0d5a0794414c0f702491ece0fd81fd079222a23ccc39107261fc2235c7b30f3211ac41447f792422cbc00387f7015216fc49c49418a1a075249cc76b0ec20b9c3c04823900e1fb440682e71045201e49c87f505c2201a49cc2d905b620fa003c3bf002607f400c81ff003e0e8c413838f01e6001a49bc54b0a86170a454c10b059521a60fe81ff073e1d7c5d9838e908b0eb43af43c387860e8c6824843814a248241bc3991661209e0dd81fd03fe0ebc1c743a183760e8240cc2a3053e315a1d0c3bf0742341204fc09f042209f240bc2331a51203e1e184dc842f085c0f1432985ee0d8c19447e785763c0a3eac10d0e351f361e4810b03cd1f164a184790f7f059c2f787f88f6b0edc1ad8ed30f53304c00d47a5881e12da1e8c28b07a111661458d1b07a30b2c68183d10555045614580e3022a11623cec3950f491e4e0878b5e8f1f0e541ad878b947a288a27dc43309f51e260508095004d1e1e6e68d8a8f07092c6cd460b806210cc02c860a8cc3030c02380148a3b10dc73145098a1214741d781d71d363cf46d481eb018600522e8c59f0cc217440b2477d80be366a3bbc569093622a23bac1930a451da62ca8d5d1d1d16862e885a10aad00ae02a802b010115e602582a5080a15e43314765884e022200ac01519d51d6e00a89d88e5f005439744e9802a13a239fc01517411cee00a8b8a8e6700543c5470b802a2ae2382c0151465046600a81188de7005450e4601802a1802377c0150e15044e00a81128223005408842d1802a0b42208c0150821178600a85e08bf300542fc4625802a3cda2ddc0151e69169600a8db08b230054771441f802a107a163c015058d03fe00a80fe8aef00546b64165802a05922abc0150aad009e00a80268ab710cc2d64553809a357a0f0c1e11d05153e32583448a4700bc02b8086827704bc0d180410275143e00a8921141d13ee2ee86ef0f11131e02c859088eb050c0e343ed802a0f1414582f719f6045c0e0838115fe009c5be8b1087d70e241bf832487d3096414f870481cb00540728dba87cf0f9c49c8351126d0f9e1ab835b1449))))) (q (q (q (ReplayFast.packedGroup 6 0x3401a8c99009e38f464480f1194600bc63a856f0806106c19b8c3d093a095c0cc805b1bbe148a017c567005e11cc185825b1cf501be7378069804a3172022c7c318e900d601680f1001900ae0128c68801b00ac64c800d006a317402283db005901163d68c98805b1944651400d806a31740068c1f005630d45fc802d008a01a4644876f17f231a402c8c9904ca02143458741031e017a034cbf9008a31a40158c99186a00b421681c280a319440314045805632640288045193d01460288c9d0056326401a8c5d001a307c61a8c5904d231d40378265085a161c06d882080a300d462e800d183e00ac64c8051193e31641348c750ca6018e13d8ca480a300ac64c804584ca30d4016803518ba2dfc649843f16ca01a201cc265087e08340448c3d033a0cdc63a4035801a307c0158c99186a00e4022809d193a00d439286bd0b560a9460640359932018c5fc8c9904b201442388034813b2fe40128c691932096401c82010c221d2c35d86bd0d221c94028890f0eea160c61e87f3193d014621f8c92808b326402886bd0e4a0114031cc890b66324a022c045088a0ffa028c2590b561c1c65e8c0c801b00ac64c805118ba157c12c800d00c62fe42228c89192611a46ce869280c7003420d805118ba00ac64c80550d7e027405e8c0c806b327c2c1860d121d00360288c5d004a31a40158c9904b230d401c8063056a0aec64f800d193a18443a586bd0e4a00d404e8bf8806b00ac64c8d3318ea03646448e15006903662c38429121d02760158c9900a2317412c8c3500721d2c35d869108823992006c05118ba0094634802b193230d401c80630576327c2d182b504b215d42008c0d0b561aec3488403001a01141208bf9050a08343e1406380c632742008c0d07d201c630a8c9280c70964308874b05421c02028c02b193230d40318001006600b46068bf900e215f40288b7f04d601b4129813f1206322464e85a3193e163468f873d08361f82031c57d00a200ac64c8b7f00c62fe404e826b00da094c4818c890b46018464f8d1f083637f439a86fb181a1ce409f858d193902760318bf900563264038cc690b2a1b1437f84bd191211a464940638afa01440158c99186a018c0ce819318ea30f419b8c690b2a1b1434886ab0ced018e1328b7f0ed231a40318069991239dc13487ac80c7347c20d82651d1e1a2c6a280551bf900ae61a8063183e01a4644802b18d200940f98c5c805737845fc802d00aa38f40f9804b18ba303412b829f017600ac07e82b5041209c463a81a10bea1adc747402b817600b434d869d0d2a1af434780d9040a050401540699926018c60f80610ade30d40388597013a03b40348c69004a171c62e40698ade01a2076cc3500c6307c030809d17f200b421381c318d2018c0948bf9186a2dfc0cf81a510fa31740d580510d1102762038b7f083611245fc802d0386067c63480830d1a1a2c35e8d4508161024299849d00ee0cdc72e8c7518ba0954717407180c63142034c2731c81018e61a806300e201a403a8073187a2fe46448c69005a092c04e406380c631740f980ed191107ce2218d1e81db018c62e80ed17f22dfc72e8c69049630d40cf802d00b210ac6d340ed8892347a031cc93186a0094634806301da06945fc8273008a02c20d2c07d04ae10f40cf88b910fa09c40d940ed986a018c01c841b0892110c5fc8c8904ae067c02d876516ca15143468c9f193a1af462c82c90c2e09c466c8c7510ee221c16d85f480c700e4031841b0892110c5fc812b1912067c02d8545017b0a9464e406380c62fe4139810f018d018e01c807d04ae10f40cf812b011210043468c9d0d7a1d2a01ac6531945009601a8c8903e62fe40128c811bc232646498615017a307c2388c9f0572018c09083e91819018e0128c8103e62fe401a8c89017a307c2388c9f1926378464c80450876018a05ec1f317f200d464480251902378464c8c930c2a111412282b70b2a0fa43618c0d0da2100417682a1193900966498025183e00d4644805f004a307c0f98bf9006a3224122858f0c1e10bc04d8c0d007e048465f8c99088e0692037c4711911017e2388c9e804b07cc5fc80ed181a00fc02f82b7006a32240378245192611bc64c859b088e009405e80bf0d6a1ae434c86d101fa0bb405c86070c263274014856b1ca216841808026817b00d464481f317f2111c2cd82a105d63272012c035191207cc5fc844700de166c649805f01ee091464f80250c1e115c05e8297054232742b585ed0c3a3292076c569048a0a7c05d80ed08ca324a0f9c22d19020c340f98c99045a32042b48059048a324c263860b0be6327c23182971bc632720f9c22d190215a4017843903e508b602c8035191209141168c9905f6366c2ca8c9f08e2307a17dc02f0d821d0435e82fb0b561d2c20d8c0d08023272116c02f00b200d464482450886158c3f38c1f056e3994346868b0d7a1d043a5822d193a14cc2008e3318191f9e01a8c8908e2131c64f4563887a324a186c433192500d601a830d17f2109c649430d806a0c34212cc81083a324a186c0350836354c1864035884a00d45fc4425805e070a186cc990abe0c342128bf9005e07ce0f98c92884b0c3401ac03519250c3664c842519250bee017868b01090bbe105863704f719646514035848a00d41778c98840f) (q (ReplayFast.packedGroup 6 0x116022802b18d209bc63a80030cae3262022c037005631a429c84a50bb201b40fd800d1902000c64c855d16fe08241e280b30162060c010810f187a12e460f805d091e09440138c350b4a0e3201bc00319320034640803f0082010c6068c3518ba126c258402f85fa3c2a015c003193209340158c891926000c64c800d19021574103402b804a31740018c990b1200346408037183e11c40158c9f008a18340174037801a32040018c9908de324a015c02518ba00ac64e8003193216240068c8108e2327c3068df70e461d043be802f981a1a14649402b804a31740fc8003193216240068c810aba00ac2da87250e4634543a08037181a00bc644804504ea31d42ca8c29183e30f433086eb186901160018c99001a32045c78121192611bc60f402f801a32040018c990b1215746ca802b8006184464c4003800631a4034802b186a394c02a402b992601145fc802f1c4a3224015800318d200346408d2f0df23454620846308ca32743178c0c80ab31d40178e75013900ae015802f808a2fe4001802f18d100ae20d802b18ba15c402a8e1f191101560068424808b00346408437000631a4125804518ea0034640800318d2016c61a806118ba09dc02a805903c2158402b406180b215a412381e080b7011463a800318d2394c03440579956327202ac00318d2092c64f804518ea000c6348059005631747298c350fb237ea022c00318d2003464080310ac6011436286910d05011e0068c8107ea17342318465186a32743f18c0c808b000c634800d190200c40238c1f008a1b1c61e4045800631a402c824f001a32040188047008a3224042868b0d32307c0158c5d00f2015461a81e10a661c3a02ac1f9000631a4026812f004e02e415b80fc808f0114644800318d211c43c18c9e808b000c634824f1ab500ae0158003801a3204001827317f20c340068c81000609cc5fc803104e231d41368c5d0486011434686bd11fe39340318c9c808b011461a800d1902000c1398bf9006209c463a826d18ba090c0fd8e650952307c61e86611926026c6064045801a3204001827317f209c463a826d18ba324c2198348806b01ec6af4003808a000c5fc800d190200d461a8b7f192610cc0238c7506923174130805700e6357c024812b00a9015e6498003008e31d45fc8261006a01140948055836621ca023c00317f20cdc61e8057001a32042198045006a30d401d80830d1a34542508ca308da011c606870d0eee3172023c00d1902177401b8c5d193a17a4110404580062fe401a8c35033a064c0224003801a320401a8c3500762dfc7018c5d008e000c60f8c0d192600346408465053e01fc34b86f1085e1772001c047181a2dfc7018c5d00da156401a8c3518b2327c649829f001a320430780031912111c087842f1bad011e0068c8116fe380c62e856900da15641e28035186a00fc0238c59058204841688cc51b4602b4644841b02ea30f40328054808f307c01f806d0ab20f1401a8c93008e016c64484470b920b1a02dcc3d00ba00346408b7f1c0631742b48035186a101c20e8055893a0942023c03f001a32045bf8e0318ba01b401a8c35066e31d47488c89083a003464082551b9500d60fd8b7f006a12940238bf900da01046aa8559078a127409781a300d616a419e802701fe33a414884ef071e032c0e780f4808f324c0068c81006210cc0238c3d00ae015462e8e531cea31d465181970aca020c3468d1507ea118c2328c9d067e303202ac2571926011c61e8057001a320421980310b3a02143468d150ab632740b58ca4808f324c2ce81fb001a32045bf812f066e01dc3d58c750aa60ad41308c5d0342011c60f866105663032023c00d190210cc018805509f6021c606868b008e1a646f48026806b003464080351ca631740308559041201b46448bf90842095c02d40619926003464080351ca6317401e8337187a16740308bf90f32069c20d84471912019420486f91a2a16b46cc8c9d194605ac1908373094e057a030cc93001a320401a8e5318ba15a419b8c3d16fe015c2198061183e0b0419a82570da617cc60682970186011c0e780f280c300346408c93086601f407b80610252095c45f805b081e3222030c257192603dc0068c81086601f40444035801a320463a803517f201840378c9308660984044c129117101be030803517f231d406382611926003464084330d9d018601a8bf918ea2dfc20d8061191201ec2a9826118ba00346408e8b19462fe4649851d0d1a34542ad8c9d0cb23292030cc75006a2fe4130841b00b72fe402d800d190200c46ef8084806b07ec03680410ab20ad401a8679025e01ac20d8447004e040464480b9183e0184037403580da156415a83c516fe380c62e804118ea07ec0068c81187a38a41a282fd004e02e401a841b088e324c644806500de307c0618c0d04aa026a037cdd3081100d602081fb00da0bf401383890ab20f145bf8da30b4a3b82006c00d17f200d464c806f1b7a31a2017c27900d1003601a8c99005e317400681f3191100360068035193200bc62e8e5318ea2dfc02780a3187a1a24634824f034210ac0448a490d15028e0068035193200bc62e8e5318ea068403e8167036202f464484bb093a028c634826d04c224f205ec00d006a32640178c5d1ca631d42218cef013b1954651402f8056) (ReplayFast.packedGroup 6 0xf7c1f280bd0945014e03d8dc30f76218c26c84c30f46219c786817d02a6053402940bd837202f2061c3ab01d2076a03dc07b09a21eda03dc07b025d02a603784ba80f7044c06d813f01da0f7c1f08f0d1a1a3cf40a6807b03d2030c009807518f101ee288812103720ef4054807b02ce1d4435784971e060fcc31f85ef02cb03dc0adcf290dbd04fe1d7850d07be0f846868f15081e04fc0908521091a0f7463c413f8a2206e41de80a900f6059c3a88909097503f609d85c281db03f41fe80ed128104ee2b6856b0f4d04be26f80fe824313443e74119814e04aa089c4c50225031e1f283e303723abc063411389a2217a063c3bd018d044604681aa8137199c334863f0bde026a07fc4d10f3503f60278cef1bf21e9a076c2a50f4d03961a8882c81b7370c06d88630a06215a06dc4fd01b503760828f2a81b713fc42640d9875e14342bc8941009e03c420285750f4d032e1f283e30a2a1b7205ec3e507c602f2036c3ad00d9031e05484ab092d02f628c86dc80af053402b40b98dc605c2022c40f096e099c4a1848d091e186c5a8804707f60112058c6c9164902be1e38508815b0d6c00d40a983720f941f184e30d66078a051c0f7013b079425986b10c7e1d54573809b881e37444e240898d5a1ac437187550ffe193c7764087881e1f12042c2130b7a0a1201ec03d03dd020e17b8edd065a0d84740408185160df417e82ad1a060124009407f878a08cc166855107120d341a1407d8d5a1d341bd407b87c60f94364403b947a071201bc037007501e60a6806a80e70e0c16a4007800e0e02038c0070f1101be00385d080db001c1f6406b800e039200ac007002901a6003875a80c7001c2744061800e1cfa02fc0070e75016e003873280b3001c3854057800e1c1202ac0070231014e00386f280a3001c3004047800e1bba022c007022500f600381108073001c2f04031800e17e2016c0070c4900a600385ba804f001c2c84023800e104200fc00702c9006600385568027009c003c007005a006401c801f0ed5001e0fd801303f2113c01182430a96150c2e1861b006200a401c8297000d00e600c880d00260b5c0144031878a2bb2016c023079e1d9a011c0230026090c016402383fa001c00c876b0fea004c16b880d003f1ecc1d087c68033004c1718028802700c40098081104d004e01e8031003e07ec01181f902c2004c13e8281175a18742eb40138046007c0b08f0d1a1a0ebc0ad886903f6004c00c81ff03f20d8413f83270b7e33bc0578121008a3bcc30b82cf008e1c7c01c404783f620d44198831101a0fc45bb8c1c808b07ec0fc827f02b619b430d82cf00aa00e402384df103900e63c882d90f19007e1d7850d02b6150c0fd855503f2007c78a863d0f4e161430e84ad014a0a02018c86900a6014401887b909be1e12018c057007a0114029805100721e540148395079a132c37286a70061015e029805100ab20ec26f879680a301440ad808113d50146336805080a700f42a5854303f607e41b4827f10862d3c3ac81f902b628cc3b082a300a2014c30e8c0a80a7033406b8f190ee501460ad801303f2007c62f8029053e03cc607404785b200a2022c15b000e0edc3b583bd07761f1c3d9880c807b011c022815b0079011e1e18045808a21a43ee40458f8200a416c83a10fb500f63eb87dd05b21d743d987da8077213c60340398026008c1b0815d127100de3d7884f08cd00c62358854805b07ec0fc89371572317a012c74d0d5a146401281e28057059c54540259db6125a006c3c91685000e02e80bb0cfd00060018c99001a3204000843119250006001800d0002114c01540019926000464e802d18d2009462e80031932162401c800d19021854342846f181a307c1538d928003000c64c802d18d2162401c800d1902157430885b500a61c943918c1f1a2a066c6448c93188e00043a1805e805b00e40018c99001a32045bf806d0062160464980370076327423180dd18ba09ac481857b005900ee0018051193100c60018c9900e20034640803900063264018855d0b6a324c3428c0d1a1e116c3928d1507ee140c39386d10d7a00ac2258651092a17346518c35008e317405f820b027632fc14e8299060630f460f871b0076029c05581a7114231d418281de807702fc14b803f1976004409880a904120f1415a834508fa0bc2018c00319320034640803b007a30d462e826b1cea328c01887bc8073000c64c826504b2098c5fc8c5d18ea00c61ed8ca30006194464c402b994a00ac5fc800d1902000c64c8031008a34543268c9308ca30346238c9d00aa016402b8c890fbe157402d8c9f0b0616d439187290e821a4448e8c1f00ea030c0308c5d03f206d402482a701e61ccc0c78c35007231a2030c6bd001a32040018c990aba0bba02ac0031932090c02a405b801a32040158bf90062011468a80031932324c6238c9d00b2015c64484710c3204a44834059800601c464c4057800632640068c8100562fe4132819480ab097c09f8c5c808b1c94346800d190200ac5fc8031000632642ae82651bee399464f8c1f08e232243498c928057000c64c802b18d2011413787ac808b00dc02a8003193201143f58e0d0f5901560018c9900aa096462e4055848601140158c6900063264006804304c631d41ed8e0d0f32127424c84bb1599))) (q (q (ReplayFast.packedGroup 6 0xe3a040c2ff047a02020f4c33303d104de1c481370aed096e2078caf04b509861f58cfe84bf0e2414783450c8600620e2c20f0389096e28f818708f2373425f864503f1061e2078e10805f061c01742558a3e11e423b8dd108ae3bda108c2111a4107e62ea860483d314d400c41ad888210d45fe4005800a032626888f680bf1344562405789061522002c00500ae1c8402b8005196e0e9412a405784b618fc1168057000a240420781f901920d340be81e900be06b212dc22d1202103c25d817d019109661d2871083f307e43d4882484af103c1334255841617a43248cfa825f144409742538a0213f44de425182961e72127c5110b950036145800c83ff136c4794005800a015c7998901081e093c064c51f045a22ac06487bf03fd093e1d685e90bfe17f46818479009235c2032c40f114a144c1da80a30f8900161278191094a094420d840f196e060c6458c3f03fe001403286a284a315fc65b8c94849f015c292815f049e19d461b424f86762264440814111d508be1da83ee8193032448041538756004c071815303b50606289822e82ef373425f4095830205dc04a424d8bc6092e29f87a68193103c064424789a22a1a0aac2af056209a466040eb89be21fa04ac0e31a19015e06c852503fa2404116809500ae22ac480840f040a123431e813b08950256286815501d6060404a8363035d03ae1d5815505f203aa122c4e71c4d08b626884df1101089617b834a844319143218338807b0f2401e402183060082109c48d1b15083638e86e907dd07ce0c081f281d7076c071c0e301d5082e2f48d02840f0bf45a142058a3e12dc6c684b483ff12ec31f84b301ee250a0fec58514a61e9a0fdc4d113f507e6268889883e705dc00941e188261132038c01300e23c42064c0c90302099a0efc3bf1659073e2688a94838b0fac765832a8387083c67f82af0cb21d22098c04d044d007600e8131052906d678b81b50f4d06964b9880912f1068e35386e502e103ae075801280af3c340a980571a1906862688a6e833f05bc0cec32f0015066e2f585e3003106661cc81ca832b0eac593418f89a22b820adc28902b505ae2ff807e80a7083c670400380a6000a005c0530015056e029853a8197014c33d4037806e1eba040c0390101015e07180568173143458140af817222b46278917019602bc44d40cb817222b46278917101e23e40ad891905c2032a0adc0b9115a313c48b815b1d7e220a0adcc4f122e3b5c46880b9115a203c47c83b706b6132c485413f8cba17a450f8639008e018c2db861e825f14a4089c71d0dd205c2065c1ed11bd02e605c88df0196234416d82d905ae246447c8b23117d032e06588ed0172237c03e86e3022605c447c4113819623b405c88df00fa1c5435285190226246416f88bf022624641cf83d50ce2245c27a890a822717a43378ef302d6226a065c0b911be01f435280cb11a20b6c16c891911f2244448584f1113619cc2688916819702e446f80cb12320b7c17085f1117e23e43fc816706d60bdc1df8a130a82182411c8de481973b5c06540b9817223440c7812f11da02e446883970eae23e417188bf04660d442a840b9825e02e409f891902260f040ca84dd122d04fe1d785e90bfa1e9c68180490af62cdc112412f81720664468812f12320b9c47c83c1027e056c48b412f8332234405c83af025e23e41718121117d066652580b8831f246417382e511f22c6445f412185ee0d841a140b9824223e40c788ed0332234417188bf01721ab43a68233129506660c788ed024223e444d83bd075a066448c8ed70bd2340c48b80cd0a020aa20ccc1210227044c47c418f9136048447c818f11a2242c0cbc3bd099613c41a68b0b0d49063e1d4812111f2226c1de8b37117e0ba448c8ed70bd2340c48b80cd0a0224ea090c89b024223b458c88bf1d7a19bc48c818f05ca23420cac3c10a320a2c59a890b0e2a13d20c9ca831689063e1e0828b166a1a940b5cb091221056e33883d6827f143467b8966825f19bc1af8c2682430d7c57b411385d20b9c45f8b3711a103fe3578751092e2be431f81670a81032e6278916818f19bc56940bd814a06ba029c0cb018e02f402983e507c63cec3578751022614dc09080db9e060fcc57c84970bde04ba065c0cb01fe02f2065c4df0179031e06d80cb017a1444029850107ca0f8c79d86af0ea21f2478180c707e62be424b85ef107204be07b816701cb18fc0ad40db96ba1db4065c0bd00a60f941f18f3b0dca1d441ca83b7104a193c1e640bd9b8602f43d184d910c502f66e180bd0a3214543e9886716c61dea05ec0cb069a370c05e883d01b6014a065cdc3017a20f402980cb0fd20d6406dc0db0dc6006a06dcdc300a606dc1f283e301c9032e6e180530196207c3bd80a5025e1f4c06d80531b8602f441e83b7036e0f941f186d509c61d5435984ed0cd104be0bd81b081cb1b7406dc50510c5032e6e1877b1b86032c0b487d2819708cc6e180bd107a014c1ca83430aa20bdc07240bd9b86218c6e180bd09b21e8a05ecdc3017a1f4c29b84c310cd02f66e180530a0a02f43528b09105a0db4684881f036e0f941f185190daa1d5405b8f070cde21b205ecdc300a606dc05e87d3019614dc433407b891a1d1a029c07b1b86218c26c87a300a61f4c3dd8f0d1e2a04e4416863701b6) (ReplayFast.packedGroup 6 0xbc0e289530cde0e8c1ea82d7127d028e03e86e2805f25bc0e28885005e030c4b081270416248c06682a90d4a1ab4051893302161162051c7d108b100be4b08949018600bc08583b7003a0fe4491897909e22984769402f92662524061802f124613c4352874d014610644bc402f92c225241c9802f12b20484041835d0aa100be4b08ad102e200bc4bc40c3818625d479984c312f1030e4a98293129217a449989610f42030c49182b712b201f416e86a5127e216c15442b78a0e0ecc1a88ad102e21b343ce86e301aa0344356819e8187143406180e90f4e04e4157863504020c8c4ac839106a205c4159c6d706290a4e4a982d912c107166e1888505660c6c6e182b3074625f449981c512920adc1e08d0b0516251419a84eb000e212411a8293093d0ade4be83a312a60b7c0b6893e838b0b6c1728953163224fa0e1c1c30cca0712159cdc3110a370c4be896105ce25244be896104d60b844a942a98a0e2ef20cfcaf907e604b407d819e845308a476f42a186322c12149c3ad0bd615b4331428599a210dc600420785160f1410342759c5a30fa00ecec700820072125c385167508c61b08a1283c70b844d2408f85220a9a02dc0e906c2083c67f83eb051a016c04782371dbd075633a8230834b14940d240df919213c444940b3877e0cc41e9404182160102034cd0d1e7a007406f80590f9901061e38ce903ce139406e818500d61d14091804103a9007668680df1e1a0ebc28681bb078e03740358069003a177c125409182120242036c3c50516078c036403f8022137c43f80b309be004401f41db82ca1b8a017c02f0dc5028e3a686ad12962c2c1498f1e8137082c2fe85e901ce00d608785ff08f2384c01a82ce807f026c3b8896b09fa00fc04d84df00221dc40ed892e807f004405182848023026c0f684df002221c400884df013609d401f8935125a043c1738459124d09d600884df10e2026c13a826b0022137c49a83a301361bdc26f8011124e0d941728924812302440944065855212b2008c01109be019415082b683b7144c15941618a3e12e2032c1db00c9051e0a3813d0005019628984ff013614a427a848112d2043c043401189be09d4059800501360044240887b00ca21f2008c51309fe14a415c83af0a1a12b41488d0d002206ec153816085731c5c353887509e221ba15bc51309fe0ace0ed85288553031436f42a7878a359213ac757013509b61718a2e848b0f140dd810f08b209d2118c50d1de614f4118408383760ebc1e282f7071e0a446d9850d047a08ec030802904da016c2f2808283b71c540b2c74d092e18fc78185ef0d5a2be40b3816507e5049e074820a805f1d3424b863f1e0617bc3568af902ce0fcc07b894b078a2c2c11d8233166a3ce41b9837f00b600bc035824503b502ce04d803f821e17fc094812704ee3c94791803f01650a4e3a686ad078a2cd457c849712960a4c0b3863f047a00a403d802d048a0182152c10f16290a8e1b98c7707ce0d4c4aa4277821e1ff2135c10f08b1078e2f4831681e7043c2ff8f39024e04a401f80f2830f147c1358d3509f208c4023841508fd05de33783a30cba17a415882ad0e1a09dc313406f881e0ee40f281e301ee059c23c818700de05da14fca1f04f318e40238622825f120446540eb870a0e2a04dc12f013603aa097c12f013609e2144cb551a8509e618d84df01460a22137cb9301b5028e28880a284bb179c3964255841200aa10ec345068e0e2417e82ff047208dc01c826e8137026c151409d804e066c15882af051e15dc10e80188137026c04e85270147229404383bd01450276097831b0459026e04d87cb025d026e04d800509be0a7a015c74d0d5a147c12e8af9092e13cc015409b825e0c6c207809b0906095407b809d07760ef44f9409d89be027204dc511025e0c6c27f85290e2a1d34139809b077609e2151c4df09b62592150c483110d0a7e14f84d1129d0a7e268897705b6251a0dac0490369082e1d6820a853b0014057429985160c3a01ac59300690a561e28816842f0ed410b412f89be04ba138c3ad0bd2198a097c12f04e20a2626d8962850b258c242897084e3137c138428187660ed44f6409d926a144c04e41f98ffa07e42cf8786825f137c097848112ca09c65b8806516e20a041388876850309c40028d3881b71d4435780da84e70ef413941778a3e05da139c40f0a3e1ab43a681e503c603dc0b387fd1b9a17bc33584be84630ea4014865e825f04bc5da8230849f03a40fe85e9049d08c61398281076a08c2140c12f1e6609e649484d313dd09ce09784df1299093e4ab8940830318643d3412f89be09e40c08f33025e0ecc118c5130a521c5435681e302ce2dcc07b8bbf049e03962f780e4825f24bc27f8bbf049e152409785ef0c7e24d449582d905ba249c49285e906c2014c31186211c3609cc00741819e6614444ad892d0a3e13fc1dd8d310a5206042f7871501ee08c428b427b85762efa13cc4ff09fa25aa13ac6751de616142b985ed0a9a174c3844271821a0fe2137c027056109b602d8940844f089c0268049128109ae28f8eb681030a2c0404005845a1244002426982be30da133c4ff00ad09963218b3883f3103c65781f884c704ec2e041f9881e147c3fe81871b9a07e20f4c6430c8a07a20f9c1f30f49020611d8081012e)) (q (ReplayFast.packedGroup 6 0x29c210ac3cb004a085426c8ae2842b0f2c0128215056a0b9c402835b05fa09144d1421585ce0b8452741f7875e143477a822683bb141c41b41798bd22d844fb817902630d8c029820f04b2024c14682ea824f009404b80cb010b04c40178127152e0eb42f4807d143a0aa409c80cd05620214130886102c22902042c07d0552035406880cd105602140b08ab1145a190405288290965049e09881dd0bd200bc093881b058e0bdc1b182fd06b2288405280530c12058e376828f0c72143a093c3ad0bd200bc0b1818300fa287415481390292033406882b107120e14147808506c60ca451b83450b4e00a2042c3850712060c283882b024e05841a68a2d06820294042823904bd058e1da83ad0bd2146403e8a1d055204e406682af056239bc1c4828f02c607dc1b18329152618e401480470c42367c2ce8e1a83ef06dc058829e82c7118422e845f19a504c60178ec7136e04c44d6409d81ba0bdc1b183c71322027411c830882633b1c17b83630bd204c431d863900c6011c31085b902a104c63048150819700bc01280970262032c0b18b6102f106d66f28241069505e64f882dd13bd058e0178303014a0da40b1802f02f2060c0d8802e82c70eb433e816309ca09c20bcca0b0986281a0b1c3c71e6605ec1b4821d1e623792065c507036e0e441d685e903ba0ed428c83510d9a0aec3ce8217019a034406a86e3027a0ac4356828707e61b6c02e81f701961a84568816e82633b1c4d68ec70262054616e8994826302941b481511d8e2cf44ea4097805e00940b181c511b205a41db813102f2025c52c89e706c604840eb83591431025e1db84cb069a0f140b48359032e27dc4ef83a905ee029411982c5052a3d1c2448215146e09f42dc817f0026191c04b82911a5505e60988169056a05e440289e706a20bf20bcc13106a206d2098c1c5134604c44db89d102f2130c4ea417986c60bdc0c1848902f1075e29583cc826307144d1830303ae27540c18179014a0da41198f47035209f42de813083af0b8c4ca8283099227220e2c50d075e075c6868079011a3bc20b1c163149e00bc0ca8a8107520bdc1b18f15135a06d41ac81d3144106d61db84ca832b0edc5278351032a132c4d641958606293c28683af03ae34340da807901260b8c5104163805e058c0ca82d914b20ea417b81c5100a0e54283816100fa28640e580a5042a033409280f70212040c25980130c820be453a41d39e322d7c081891e832b0b640ca81c596c2279a0cac805056d058e017816305b2268c78a8a5882f30b8c4ca416386060b644d1850d075e075c68681b500f2024c16e8a1881330d8c177405580aa04340738099024500960128abf15ba0b9c53582e104d62a4208fc1090245027e07483ab03a605340ca841f02460b240848012804b009404f811f04d604a2088c0e7004e058c088412994622a2416f8ac8823f297c0ec8ac8813f0094017811f013e0094017811f014a04a418689fc825300940178ac91512047c78387530d961d4435383bb0be23b1c4e08507014a0da40948abb09922b1c0a8c183036104a61b480a502a204a41ba839901ee0afc1148aa082a3024409580cd004e07340ba865a823f047c3c98a88823f297c16d8ac8804b00940e28179148e047c1ac8150823f0714763817913ae07b408f8a0c82a33b1c4eb8a9b02a22d74506415190d605420bcc1c504d60b320b9c10f0dc101561c387d5070a05cc0bc8055004e3b820e2c1c5148e0b8c53c41c585d20b9c50c414f8cea0b42012c02f004a027c0a781c502d228320e2c14f02d20bea0a7c14f14f219d416a819713ad053e0dc82b50cea0b540a782e7060a0d440908a58804b00bc01281c4861b1f54086817302f2009c09141c5838a2d8450641c585c22d844f84025805e071476382ff004a21ac54d807d056e0aa450e8ab5019a04e41304025837202941708305069a0d445408025061708dc11c809c85ff0bfc4eb429393820a4c52f411f872a291c1718a7906b2047a182c395076e006c372868105f90c0617f82e1103628841ac82fc85ff0b844d642fd8a320e5428383b7003604d410b879d0dc6035409686ad0006079217dc2e713cd0bc61b483b107120d0a0a7c2e7134502761b483ad041e0bdc30483250c72053c04e4025876e009476f86e302e22a020e2c2f105c2071453c42f1838a293a00ac01503610a662618ac6813f08cc162829906d2027a177c2f715450bb61718a2c813f041c080809f00250bae0a7815700250b562868cf705a33bcc7428584859f0da458b4261841e0dbc13042cd85d20b8451042c9851a3b82163c9f1152e2a041a88b091a0213da160ca5f01ae270215dc7ff079a0ecc4f842b986b228b20fac1f503ee1b6a14fcadf16122ac2149c39b09e21a9c37282931592283452383590ffd0a4e17381d985ca28c20e2c1c515120b9c54d41c585b60b6456440b18a0602c20cfc1091e39047e3f2811e82c30d640a8407d80fa1a920a8c507076e1b3406a80d1024f006c3ce86e30d5a1d34061c99d033d02e61bf8b0080d70e9c37a815100d60762058c48b016100be0178ed5038900be01781c501862c7c499866f0cba17a405c829f12b102e6337865d12ea2c0c27380b9124617a41818b090d4a1ab43138af91e6215b40b384c300c625e431681608187071401787571292) (ReplayFast.packedGroup 6 0x17ec0304085803a0094024802f0bd20d8c3c0803115860eb4158825d05320e141b1818305f228dc12f823f0aed01fe2f48053014a0dbc0b182f48063009400e8049060600bc2f4809d026200c404280b68093007401285e900fe00d62fe820b009200d203fc07f003a00bc7638025019e025c0658ac301a602cc2618ac709aa2aec05381ab022204cc3d240d3805e032c56184d502322aea067c5e9075a05ec33e8f3301ba13941388f31160a0e241c281b4819701fc09380b795220b7451d409793fa025c50140b382fe05d40134097819627da041c50515ad01fe017801d1e32067c013817502d9011e031804708f500c601889fc80f70b24009806b811a047a012c01d075a009460d802e80d319bc05b80eb02ed00c601783cb004a007450180cb02f100b6763801d803a02cc063802d14be02cc03583b706b600c4034821c806300b44f38a71005a02cc00e806b14be1fec53a83b706b61e2c01889a280d700b4535801d016600bc020809714bd01063378846805b02cc00e80c716ba01044fe806b005a270455f84f10d4a1ab42978ac70a3203f2035c02d016601ac54483c501e501ae01689c1005e0074561839b07520ad41b183bd0a320bdc55f84c3158e0be40c1806b0272055c0e686a50e9a3c0c33385ef0c7e074c79183471c92004c10483851dc2031439b406b83520294574402d8a1a00740358ac30166130c563818d00f6161477985d70c7618e42ef8221169a00b203dc01d016601fc0c08f22806301fc3d385e50062190c03d407f8c7618e401840418082064404b8a03003a3c540c88097139a0d8c56b850500fe0d6451d812105b22a4203fc519076a214c1c983cd026a1e7401d82170dc6034c067863f02ce1ab43a680c31c522a42020c02f05b201041db839300fe020c1ae83cd0dca1a9c171827c81070d6c0ec407f952226b41ad84ca80830b640178393003a02cc02089f106b61d8c09182ba8083020c2ff8422806314340238f2300d5007600e8223006200740c88a5f012e29aa018c01d044600c201dcafb003500c600e80b300762a845568b61072627dc16c8a8109862ac417683c5014a0da41198f4700fe09942de803080770714020803b0039068e282825080770644059803b03462b0c55f89c10c6e3aac0a586a90db23bfc26a8a3105062aea0d1c097139a2b5c0d18b08838b075c79982d90389075e020801d056a06440eb818303b62b0c55f89fd13823aac352874d1e0617bc12b84d51575076e04b89cd14062b5c03e8b0883af065406581c585322b0a0cacad709862b6a020c01d075e306c0fb801d038a010455082d9150101060c88d0d1e1a01e40498041038a0b5c01d40419462025c51d403b95120654548401d81661d7c00e821f003a297c550803b1462080c4b0835303ee09a200ec01d008200ec1db8a59072225241a7837303b6075c3b889e6808300ec020801d0482091408583f905c626543da8a44848b0dcc1ae8393076e075c122424185c624fa020c393003a00ec020835d06e60edc0eb8240843f270452f8aa1007628c44b0835306e6087a134c373189909164ef898d043e27da120c2e313bd08a61de822883b308cc0ec42298d5a1d3458d41d9876e23642a889e7131a132c501403b81660a9400ecb21003a00ea0e6c9c10582141c0e6403b8076297c4b089c103b23ccc4fe81e709e22afa0f3c5190d4a03f613984e1157500ee07e8b5d076e23640f38a8113e226b40b881410dc600ec356824483cf079c16c8a5883cf05c437286a705b2268c0a08a1d14d5076e52c8ad114e903f64a482d912a50076059801d01f907662668ac6829f04340f340fd81fa258426c8ac281fb03f44f882d913cd03f601780fd15022b440b8812383b62a6207ec7fb05b2296453a80d783b605c2059c0d7029e2b24751814f156a076452383550b8a035c56480b301fa0d9c62640fd948e2ad453c81f7048102ce06b814f159208a40ec85c5148e25f455a83a314f20c6c0878603141a048c3fd8b6d15ca02cc07e824193ae0a4457140fd81ae053c564810f0246171452383a301fa0a2462a82c304ee16ba114c1d9029e29e452382d7153507660a780d704d22b22091cd891a32048a0b6c0a519e5053e06b814f02da0c6c52f416d82da0c6c0a7416d829e07b4114414f82da035c52f83a31836053a0b6c1d902da053c06b8e6d13f907660b6814f01ae0a1c684812103b105b60a780d7052627f41d189f702da277c1b382408527053c143822301ae2a841788a310406035c51885b10cea317c74e8c9a852318dc0a58b091a223bfa143c14f044608a2120c20306aa16c45ad414f829e0902122cf2107e509064a484d914e1053e1208245029e09a61d1816c848b0b944ef4241829e091458c82691632090213eca3b09e22652134c2e5127d09160a783a302da0b6c1728a2084830b9426c8a4083ab1fec54c414f829e035c0ea824113fa04841498abe83ab0bdc1d481bb04520f146d981d48453035c120414f81ae053c114424185b62a22114c961154227040a0867504d1035e11480d715b908a606b82e714d5087e0a08203043e30ba113c78b15ad087e10f8c4c842b0d4415c40d7842a0f2c012867504520b9c506822713ae141c06b879e84530f2c33a8215004a279c1ad83b7043a089e28680dd00d60b4210ec9a30f16)))) (q (q (ReplayFast.packedGroup 6 0x10c01f803d008a0be41d4800f00920a72007c0570752144c2688059014e003c0378089072a0e4c4d0405989b6134416c8a6280af0b645b5404f89a2136c565404d806e00f4022803f009a013c14e822b014e014e007813e809f13444de826f14b901362688abc806f0074021803d00a600fc02682f900b217a401b806100f501262f48061006e0124158404d800a228a025c4d113c500f601e818f008600f41708b86807b010c01e804d00ae00fc26884db159e0b6420780a714e61144226856f080a012c027826105ba290a02fc4d113a5015e1708042809b017c021803d009a094c2688057157901ae06a8149038d016e2688a0880b3134416c89e280a700740fd404d80a6013420684df12be0b7402d893c80a7011402982e105b229da029cf1509be257a026c40d007d011678a803e807b00f40574043804a134453f4035814a3b7a00ac15702060052012c035003a010c02284c509a22a5401284d109b60db417c8a8d142e055c207807102061f12021c035003a01140218247176a134426d8a8d11ba3c5405389ab06c6060c0d7813919ba1e74023c6a50c9e29b2022c4d113dd010e26281ce807b001446b4035807e137c26289508063266417389ae805f134454f401d94d208b400e84df0636257200ecb5d003900b626284d1139d00a616c81e2803b0074012c4d111b90076534801d09be21e200ec01d004a001465440258796235c65483a902fa24043d2840f04ae011427380a8803b00740028966803b137c69c4017802e06b41424017885e10ec21e8bfe801b00741d6802f005a06f400b828b0116042c1e4800d0e620f44165811701ce009c2d1823500ee066c01e82a10491005e016831b008600740168ec7005e00940c883ad005200c42f4865d10ca00dc389828d002e00d201bc0e70e5500d614683c709ca139c02c8137020a07ba00bc3c71cea0abc0738059002d00c602180308053010c33a802d037a00bc0128191003a0eb417b83c70e2614d41468037005200d410c831f00b239242d38340806b00bc01683c7003a06f41d682f70a6a00940c88037005218ec31c8713051a17a476382af01ce016400b80350dfa08940f48e091b3e188201ac59d0069005e17b832102ba392400b8340806f0eb4389828d078e0bdc2f48ec704e2139c2728037043201640f78105026e0c742a78340806f0abc5c880e7006d010e017801d005a083c0de83ad05ee0f1c38983610a6a182401482390316386c6cf827e806f03d40f540358b461882016c02f003a001c751802c802f005c325400788b233ec0838006806304a41668a9b05ba291a016c02f003a00c450f802d0bd209e432e402d804a0644018802d005e007401a835d009a00dc09483b70f16010a01bc9c1139a0c044eb40359702287c17b83ad052e090c107836118be1bf4193863901e2320c05f86b50e8200d41c2872f0472386c2cc827e806b090c1d682ad0556066c0738581047203d413a8c6a806300940c8801d005e19d4127805300d6009400e819106ba01342f48035008e033401882af1cde00da035c28f070a17a4420820f06c2039c12c874901ea00a411c823080a700940c8802f003a17a41d6805305620d740668035009b27f44c68143140d00d60c8835d008e00c401a83b70d9900d656187fb006a11d2023c9c102a226b2021c2cd15c500c655f8281044d00be017826b003900be00e802f077e00c43378b2c806300bc18d802500622a0455a89f70ff617c455887f91e06059c3aa86b107e603dc12d84e1154d00c60128357003a00bc7638b49004a0a5c0218047140600c4041804c808f009402384d9140d011e00e802f1d8e010c012850716920a5c023804d8c521a943a686ad077e2be478183bd07e6125c0b3863f009a0bcc3f7834b06ca0952026c58b0c521aa436c868702820e64188831306f207c42b3862b0182173c15e815a808f141c31486a50e9a1ab428c852f15320b4c5724043804a275c4d6898d0ff614642f889d505a61fe43aa81670d620fcc07b825b1392135c4e84031899a2b6a017c01d005e026c017801d004a06441d684590202041c33a80070546081c0138211002500be00e802f0bd20eb40188047008627f2023c02f006200b400e85e9075a011c02189f6808f0edc00e85e9004a0eb40238043878e04340a78189030a009c15782b1024a010c2bb4047940607744c64031804a00c45448aa1157e00b44e083990282141c29881c9006b079c5634031805e00941da80350062011c4db80a30159011e01283b50146047201ac3b5004a0644590801d0bd203a44a081fd055e04e431a82010af6013471580350ff62ac41d685e905620e14157804d008e151c3218d8102aa097a01ac39105660472017c035005e2d744fe402f806a00ba018c031152100d6012803515922a245508abf1e0e1d44353802d16b2270201ac03505c22a0406b81d4806b2ad40b88ad10dc605945724031935a0774540402f805a00940c88b21005e3ccc4f8898d0062281a017c02503222c8401a802f032900d64db8aad150200c61d9878a805f00940c88b2105fe141c41b837707662c1c54b4025803a00941d6802f006219bc020837104960f62018c01d004a17a401a8030809301ac2bb4031805e00c40248085003a0094561829900c317a417c80270212105c7918e110bee) (q (ReplayFast.packedGroup 6 0x2612022c3b70a220e441a88b6f1316130c4c44007801212440034025891e07ca003c007013e0022003c007008a261c4e18049004a269a024c0090a2626ec27a87e50e2901160038169134e270c012c2671375001e02f8007008a144c0128049022613d2024c2e113510116012800905c201544c1402584d60022003c0251372001c01ac4c5001d009601a802504ce010a012c025006a13fc2418b7301ee116400440359362001c00784c11395009600e8985000e009400482dd12fe0c2c01a4007800e0022013c1190122009a01ac36f00690106281806a807b06fc103400f8606003a012c303004900b628c808880570154004401d82d20072014ca1b1369004611083468013088c0048011019100260048011170e00b41154011805200445b5402980120044026802d007900460208513005200ac0088045072608bc1da86e30d5a079407b8cdb02ce1d341a8863301ca2092022c2e711e20b641718043116e0a0c26d88e680830124015c009005200440fb8f0d1a1a01e402083b5005a01141f7841700561b8a022c045008f136c5524045899e0b8c0498a26808300240148a69005a134426d89fe805b3c346868079011a03640f040299952131400480d90052134426d8acc805334347868079011a113403a86e0801300240168041005229a445380f70022016458686a480530104016800901ee043c01485130022011402c4029805a00a2022c6a50d5a07941dc8246808300b426889bc805b002407b8011005a06dc28083950082011428983b503ca1abc35686a70dc633745de84f7008e13c414d830711d1011e0228513001203dc1da81e50d5a1b8c020801107de231a022c04900830024020851301ee0ed40f286ad0dc6043c02283ef008d01161da82d907de010a020c04114d2012a020ca69005a00240878045076e01041f740458022020c4f040418dca1a9c033402d801203dc008802d0082144c1da81e50d5a1b8c02283930ffe0d44448404194d22224016c009005a144c07b83b503ca1ab43718011021e0104022c3ef1335010616c8171008500b60048a691302043c16c8982801329a4004802d114e0104352874d03fe106402d402d805a14040048045002201fc4638077119a013c02b80ae80ff01fc0048045005a0e54171808509e2236c0b588ba810b1a9435386ad0e9a036c66d8825095602ba03fc0450012021446a82e1118a0ba403f88b2810b235c17182e7118601fe1b4807e808b0024024402d8012225c446801114d222240168481112a011402dc087015d00b62898b9f0a5200b438a82e3111e08a4445404994d222aa016c27b16e50026008800904a600a428984d1137a297455e802d0d4a1a9c356874d0e2e14a42408ab7010e2be424b84ab158100a653481fa8013016c014808b0012011c1ca83b506a222a4053803c808f00442688a568013022c1da808f09a20b640248191008e0ed40044049810a2a3a004c049056a140430383b50a261ab43a68cdb0cce12ac1f784db0dce00245ba408f811600442688aa905b2065c02140098d5a0022045cba9011613444e584c5139e01dc28985290902021c4e3408b802213444d9408385b2010a004c3b50a26336c00481e480ef0ed4106402980b62ea401480770116020c5398b090d4a1ab466d84c1099e059c53b8af314c9020e1ca8513011e299c40084f509061c5438b8b7305c21ab4353808319b5023e2898b090d4a1a9c356871705c20ba466d84f5149a28540b382ce8117016c5d4802900ee0ed417384d115b202161a884ca80ef0e542898011010a295452d807709e9021600882e709a22aba014c513010a267c4d284f50e2a1ab4174802919b50216173805e810707240a381ca80ff0d0c1c4830e8013017424387030d321a7c004407b898a2aaa03bc7150e2e1c7435686a70dd2336c0e487ff02ce04e41a680bd00ee296c1748a1080ef0b9c136402982ce00a202dc05b14d213444f182d913de0b8c15289da80c313444fa405b94d2134450482e713c501660168a5d16122942016c4f1005a2af40a58a9c80931b8c1f7402980520b3c024898e80af2b44464404591222b4444940319e6602ba014c0290061004618180450021012617382e3132d004e1b783a705ee0b14024874f02b2004a027c5130a52021c0974045806e3c540278045009b13140d04045809e00f41d4803705f20bdc1b1874f009a01240c180450025013e0f680570e32016402b81ed009e0edc5b484f109961a943a6864f1049013e01b804f03f501660f6805700b20b9c02d405983da015c0308036808f0ed427880470995013e1d4836d009d015e090803700ae0ea417b836300b100f6268803c80c334240fd4059809a2ba202bc05706c600da02bc03703660ea4026404f8cde309a026c2f70e9e0bac024c1c1011d011605081ae8083037c47a4037807e25ca016c39b0a020722008c4c5001f003c0638043001e0044736803709be099c4bd4015881e16fc2284011801e00547368010802b003c01f8041001e00fc016836d009e285c053801503f100f626d8a62805b010c2688915000a0b6c467400f801e02bc01e8043003a011402481a5009a064478a805700fe00b4268885d02c228fa02bc2d90341013605782d913ca01fc16e89dc8093003c5c24045801e134456a403789be25b2007c037009a) (ReplayFast.packedGroup 5 0x337c3d38019091a18b46c540099e1a00240d3801301da005a008cb13175603140c34009800a07dc008800503ee002200ac01f042618f2009c001015e3c34011800503ee0004057802701560046008801500263132013cd0d1e7a3c340a68071018a14340dd81b1095e1142011c1a71665005e00b8022802b000c00a88d28047000c48240138006297c5a58aa080130024119827e8023000c10a8aa106aa28c2004c00311f6234c16c88e0800f000c477835111f500160778efb0012001c00486751de617ac00240098006238400188fb1e1a053468680e3049a0004057809503fa0b74460809306d208dc2bd80108003008c004800100260262004c023074e000414580088047008c68680271e1a05341d78001078a142c25281bb017212b469580c5092622d2011c0270002008c11d83c50516046c1654027800623bc0778ad1001f000c47d4001804e3a64016800f004e3c3c0158d0d1e1a053453d89e9037229fc1db8515094a190400086310a36074453e8455016100ae013852d005500b675f80268057009c787800f11ca00ac16c88c680573b5c17088f0804f003c78a8025800623ba00ec0031225005617188c0801f2b44007852d0006130c489400f898623da004c1bb054d001e1d581bb022a17fc14583c51a56325c11e808100720ab2002c1150a1a0a2c1d581bb078a00f46958b4302a6014411d811b00e5000e0018ca9007e00140044003806e009c0b980090922005401380070012149433a801d0006010c262800f005e0e5428982e1005a2acc1d6806e8007005400e83bd000613445438ac504ce2af2001c0070732144c0c8822f06a2009437186e5042e1a9c001401d89a2002400a805513de2824170826713f100560048069003a0ef40138009014e00ac029802f000e007401380a713260d64268807b002a28aa015c01d077a001c0138009014e134401584c51582103c409820508a215bc24685b700c500ae1a88992803b00240348009004e029c015801d00a60182015c009004e134402a89fb0012015400384d10bd2029c2808351076e04d426280cd055e39bc4098a04804b144c1da8024805312940b74027801209ac0048491004d000e3a686ad0a0206dc1cc8199043607d405d8033027a000a013c4db0056001c262800f004e1344023402780522a142688ab7004e2b2a014c4d113fd009e28084c5072a14440db835102e204d43ce821716de1b8c06880d5027a01746f781f50339000e0618002800f002404f8006804b0d445b74007800e2e5c05380090dc203dc02a809b0256039c0708027004a00a424884c5137d00a60048045009200d4014404980a6))) (q (q (ReplayFast.packedGroup 4 0x2d41d183cf005a005c16f802315ea2512001c671000a06443d3815f000630cc31b801c806319c4002866f074619640048011160a0a2c017c2df004500b60028f33099a02ba015c00f003a007c009814b00490086584801c803f001c0098a0f0039002600484c31229002600480311161002600f800911fa008444f835103462452010c02b110e00241818000803f14b400f4009804223f41df8ce3001100861de80090efe00bc44f802d11860d6427b803b0dc618fc32086ad0e9a02bc1f989150f1e141444381350f3a008401980bb0186238a016c02d11aa0024017889f072a0d840908a3911c604e403e88bd122900b600482e311860484016402f803e0024787802b110d00b616c88e28057136448a400780560034003800f06b2004453480170242008c170801f005a0b6400a402d8bd204c2015c35b000a003a001c0030289009e00187788047000c470401f8006246a00cc0031219005e00188ae802b000c469401380062272008c0031181003600188848013000c6e18ab4800b000c00640019df600240028001015e06ec2868d0d0276004c00a85851e6214fc0088262802b000405780090276004c6d080051a1a0ebc2868bab00c9004e004813b075e143400080af00261614798853f0029004e00080af001204ec33a861d0b6e) (ReplayFast.packedGroup 3 0xc0038031002e003c1da8013072a0f3400586e48007004c018800900463a8c00b866f005a2c640088021001a000c1728014804300941b38b0b0d4a0082004c0130062005c00480250cde00b428c82d30ea2002e35380208013002c33780088017004c0188017006a009c2f880ff15d61fe435380fb01f200741af83bf05ee059c1a083450b4e141451181c90272052409687b1001637941978028806b0d7c1ce839b002a03fc35382df0022007428281c2806300c4019c4d9003900c6534800c805f005400782e3002100b60028008800719c40028031005a000c012402d8ce200140168d0b005d00b633880050bb6)) (q (ReplayFast.packedGroup 2 0xe8c01283d503260042005c0070006077a004c00700062b4a003c01d000e003c009801b0dca1a9c0018c77145200ac1b1800c800700c400b8003001e0ed40038013072a002401183cd0dca1a9c371874d0d5a009c1f98019003a007c07c80411452030a004c009004a000c01880170cea0484036802e8013) (ReplayFast.packedGroup 1 0x1b860014000800300660032001cf1500050006003801d000600040044007803a001c004c4d90019001e0778003800e000c004800b002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25070 : (runProg 6 (evenMask 217) (s25070,get4 s25070 0) p25070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  intro h8 h16 h24 h44 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s25070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4341 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,(R (R Z5278 u102 102) u106 106),Z883,Z883⟩,⟨(R Z1761 u102 102),(R Z6857 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z162 u8 8),(R (R Z4744 u8 8) u106 106),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R Z1038 u88 88),Z5516,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2041,(R (R Z7451 u16 16) u80 80),Z2041,Z2041⟩,Z3323⟩,⟨⟨Z329,(R (R Z4861 u8 8) u106 106),Z329,Z329⟩,⟨(R u93 Z1299 93),Z6018,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u45 Z2333 45),Z3651⟩,⟨⟨Z547,Z5058,Z547,Z547⟩,⟨(R u93 Z1487 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2575,(R Z4034 u8 8)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4405,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z931,Z5335,Z931,Z931⟩,⟨Z1822,Z7082,Z1822,Z1822⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z182,(R Z4768 u8 8),Z182,Z182⟩,⟨(R u24 Z1108 24),Z5603,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2156,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2156,Z2156⟩,Z3424⟩,⟨⟨Z380,(R Z4914 u106 106),Z380,Z380⟩,⟨Z1349,Z6090,Z1349,Z1349⟩,(R u109 Z2421 109),Z3769⟩,⟨⟨(R u44 Z585 44),(R Z5095 u106 106),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u93 Z1529 93),Z6430,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2613 113),Z4101⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4553 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,(R Z5398 u106 106),Z985,Z985⟩,⟨(R u44 Z1838 44),Z7307,(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨(R u1 Z206 1),(R Z4794 u8 8),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1186,(R Z5732 u106 106),Z1186,Z1186⟩,⟨(R u44 Z2243 44),Z7534,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3500⟩,⟨⟨Z471,Z4953,Z471,Z471⟩,⟨(R u91 Z1407 91),Z6178,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u113 Z2509 113),Z3830⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5143,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z6554,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2675 u124 124),Z4190⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4653 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1006 24),(R Z5464 u102 102),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1934,(R (R Z7412 u16 16) u80 80),Z1934,Z1934⟩,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z276,(R Z4821 u8 8),Z276,Z276⟩,⟨(R u24 Z1210 24),(R Z5839 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,(R u60 (R u44 Z2262 44) 60),Z3613⟩,⟨⟨(R Z509 u106 106),Z5007,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u91 Z1441 91),(R Z6262 u104 104),(R u91 Z1441 91),(R u91 Z1441 91)⟩,(R u49 Z2528 49),(R Z3990 u8 8)⟩,⟨⟨Z742,Z5209,Z742,Z742⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6626 u64 64) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2764,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4355,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z906,(R Z5294 u106 106),Z906,Z906⟩,⟨(R Z1787 u39 39),(R (R (R Z6938 u16 16) u80 80) u104 104),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z166 u8 8),(R Z4751 u8 8),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1065,Z5537,Z1065,Z1065⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z7459 u16 16) u80 80),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3339⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4869 u8 8) u102 102) u106 106),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1321,Z6034,Z1321,Z1321⟩,(R u126 (R u109 Z2358 109) 126),Z3707⟩,⟨⟨(R u91 Z555 91),(R Z5066 u106 106),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u93 Z1493 93),Z6366,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2579 49),Z4058⟩⟩,⟨⟨⟨Z35,(R Z4434 u102 102),Z35,Z35⟩,⟨Z936,(R Z5343 u102 102),Z936,Z936⟩,⟨(R u44 Z1826 44),Z7089,(R u44 Z1826 44),(R u44 Z1826 44)⟩,Z2893⟩,⟨⟨Z186,(R Z4774 u8 8),Z186,Z186⟩,⟨Z1141,(R (R Z5618 u102 102) u106 106),Z1141,Z1141⟩,⟨(R u44 Z2198 44),Z7492,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3454⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4923,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1356,(R (R Z6110 u16 16) u80 80),Z1356,Z1356⟩,(R (R Z2459 u16 16) u64 64),Z3799⟩,⟨⟨(R Z612 u80 80),(R Z5106 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6446 u64 64),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R u113 Z2617 113),Z4108⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4576,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z994 24),Z5418,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1860,Z7314,Z1860,Z1860⟩,(R u60 Z3054 60)⟩,⟨⟨(R u65 Z233 65),(R Z4802 u8 8),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1193,Z5743,Z1193,Z1193⟩,⟨(R u60 (R u44 Z2250 44) 60),Z7582,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,Z3521⟩,⟨⟨Z477,Z4961,Z477,Z477⟩,⟨(R u91 Z1411 91),Z6198,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u113 Z2513 113),Z3868⟩,⟨⟨(R Z694 u16 16),Z5152,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1593 93),(R Z6570 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R Z2679 u124 124),Z4211⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4680,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1017,(R Z5475 u102 102),Z1017,Z1017⟩,⟨Z1943,(R (R Z7421 u16 16) u80 80),Z1943,Z1943⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z287,(R (R Z4829 u8 8) u102 102),Z287,Z287⟩,⟨(R u24 Z1219 24),Z5962,(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R u109 Z2315 109),Z3619⟩,⟨⟨Z519,Z5017,Z519,Z519⟩,⟨(R u91 Z1447 91),Z6286,(R u91 Z1447 91),(R u91 Z1447 91)⟩,(R u49 Z2532 49),(R Z3996 u8 8)⟩,⟨⟨(R Z772 u80 80),Z5222,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6690,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u126 Z2775 126),Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4382,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z5314,Z921,Z921⟩,⟨(R u103 Z1798 103),(R Z7011 u104 104),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u24 Z2853 24)⟩,⟨⟨Z174,(R Z4755 u8 8),Z174,Z174⟩,⟨(R u93 Z1082 93),(R Z5554 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2128 109),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3357⟩,⟨⟨Z340,(R (R Z4883 u8 8) u106 106),Z340,Z340⟩,⟨Z1328,Z6050,Z1328,Z1328⟩,(R u63 (R u45 Z2385 45) 63),Z3741⟩,⟨⟨Z565,(R Z5079 u102 102),Z565,Z565⟩,⟨(R u29 Z1501 29),Z6390,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2589 49),Z4066⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4514,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z962 u27 27),Z5368,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z1830,(R (R Z7192 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2933 113)⟩,⟨⟨Z190,(R Z4780 u8 8),Z190,Z190⟩,⟨(R Z1145 u88 88),Z5638,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2233,Z7516,Z2233,Z2233⟩,Z3465⟩,⟨⟨(R u65 Z440 65),(R Z4930 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1388 91),Z6130,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R (R (R Z2487 u80 80) u104 104) u108 108),Z3813⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z5118 u102 102),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1553,Z6510,Z1553,Z1553⟩,(R u60 Z2646 60),Z4152⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4600 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z998,Z5432,Z998,Z998⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z7402 u16 16) u80 80),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨Z256,(R Z4807 u8 8),Z256,Z256⟩,⟨(R Z1198 u88 88),Z5775,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z7742 u104 104),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,Z3547⟩,⟨⟨Z491,Z4973,Z491,Z491⟩,⟨(R u60 Z1426 60),Z6226,(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u113 Z2517 113),Z3882⟩,⟨⟨Z715,(R Z5173 u106 106),Z715,Z715⟩,⟨Z1645,Z6590,Z1645,Z1645⟩,(R u113 Z2708 113),Z4232⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4734 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1024,(R Z5489 u106 106),Z1024,Z1024⟩,⟨(R u103 Z2022 103),(R (R Z7440 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z297 u102 102),(R Z4834 u8 8),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5978,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,(R u109 Z2321 109),Z3635⟩,⟨⟨(R Z537 u27 27),(R Z5025 u102 102),(R Z537 u27 27),(R Z537 u27 27)⟩,⟨Z1456,(R (R Z6306 u16 16) u80 80),Z1456,Z1456⟩,(R u113 Z2552 113),(R Z4012 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5230,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1723,(R (R Z6780 u16 16) u80 80),Z1723,Z1723⟩,(R u63 Z2796 63),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4400,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,Z5322,Z926,Z926⟩,⟨Z1815,Z7054,Z1815,Z1815⟩,Z2868⟩,⟨⟨Z178,(R (R Z4761 u8 8) u106 106),Z178,Z178⟩,⟨(R u24 Z1096 24),Z5572,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u44 Z2150 44),(R (R Z7477 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z3382⟩,⟨⟨(R u103 Z344 103),(R Z4890 u8 8),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1342,(R Z6070 u104 104),Z1342,Z1342⟩,(R u63 (R u45 Z2398 45) 63),Z3762⟩,⟨⟨(R u44 Z574 44),Z5088,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1506 29),Z6410,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2603 113),(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4531,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z971 91),(R (R Z5383 u102 102) u106 106),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1834,(R (R Z7293 u16 16) u80 80),Z1834,Z1834⟩,(R u126 Z2979 126)⟩,⟨⟨Z194,(R Z4789 u8 8),Z194,Z194⟩,⟨(R u24 Z1155 24),Z5711,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2238 u108 108),Z7526,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3491⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R u91 Z1395 91),Z6154,(R u91 Z1395 91),(R u91 Z1395 91)⟩,(R u49 Z2494 49),Z3821⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5123,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1567 29),Z6534,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2661,Z4170⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4606 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1002 24),Z5438,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7407 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z268 u8 8),(R Z4816 u8 8),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u24 Z1203 24),(R (R Z5798 u102 102) u106 106),(R u24 Z1203 24),(R u24 Z1203 24)⟩,(R u60 (R u44 Z2258 44) 60),Z3566⟩,⟨⟨Z502,Z4986,Z502,Z502⟩,⟨(R u60 Z1431 60),Z6242,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u49 Z2523 49),(R Z3978 u8 8)⟩,⟨⟨(R Z721 u80 80),Z5198,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6610 u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R Z2731 u125 125),Z4256⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4738 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1031,Z5499,Z1031,Z1031⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z7444 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3318⟩,⟨⟨Z314,(R Z4853 u8 8),Z314,Z314⟩,⟨(R u93 Z1286 93),(R Z5998 u104 104),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R (R u109 Z2328 109) u125 125),Z3644⟩,⟨⟨Z543,Z5042,Z543,Z543⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6326 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u113 Z2556 113),(R Z4029 u8 8)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5259 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,(R (R Z6791 u16 16) u80 80),Z1737,Z1737⟩,Z2817,Z4331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4346,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,(R Z5280 u102 102),Z894,Z894⟩,⟨(R Z1762 u106 106),Z6918,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u103 Z2832 103)⟩,⟨⟨(R Z163 u8 8),(R Z4745 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1040 u88 88),Z5517,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2044,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2044,Z2044⟩,Z3325⟩,⟨⟨(R u103 Z330 103),(R Z4862 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1307,Z6022,Z1307,Z1307⟩,(R u45 Z2334 45),Z3689⟩,⟨⟨(R u91 Z548 91),Z5059,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u93 Z1489 93),Z6350,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2576 49),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4406,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z932,Z5336,Z932,Z932⟩,⟨(R u44 Z1823 44),Z7084,(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z183,(R Z4769 u8 8),Z183,Z183⟩,⟨(R u24 Z1111 24),(R Z5608 u102 102),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2161,(R (R Z7486 u16 16) u80 80),Z2161,Z2161⟩,Z3427⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4916,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1353,Z6094,Z1353,Z1353⟩,(R u109 (R u103 Z2423 103) 109),Z3793⟩,⟨⟨Z593,Z5097,Z593,Z593⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6434,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u113 Z2614 113),Z4103⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4556 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5399 u106 106),Z989,Z989⟩,⟨Z1847,Z7309,Z1847,Z1847⟩,(R u91 Z3041 91)⟩,⟨⟨(R u65 Z221 65),(R Z4795 u8 8),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R Z5733 u106 106),Z1187,Z1187⟩,⟨(R u60 (R u44 Z2245 44) 60),Z7536,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,Z3501⟩,⟨⟨Z472,Z4956,Z472,Z472⟩,⟨(R u91 Z1408 91),Z6182,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u113 Z2510 113),Z3854⟩,⟨⟨Z688,Z5144,Z688,Z688⟩,⟨(R u93 Z1582 93),Z6558,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2676 u124 124),Z4194⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4655 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1007 24),(R Z5466 u106 106),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1936,(R (R (R Z7415 u16 16) u80 80) u104 104),Z1936,Z1936⟩,(R u126 (R Z3209 u125 125) 126)⟩,⟨⟨Z281,(R Z4822 u8 8),Z281,Z281⟩,⟨(R u24 Z1212 24),(R Z5843 u106 106),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R (R u45 Z2312 45) u61 61),Z3614⟩,⟨⟨(R Z510 u106 106),(R Z5012 u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u91 Z1442 91),Z6270,(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u49 Z2529 49),(R Z3991 u8 8)⟩,⟨⟨(R Z747 u16 16),(R Z5215 u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6654,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u126 Z2769 126),(R Z4280 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4370,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z907,Z5298,Z907,Z907⟩,⟨(R Z1788 u39 39),(R (R Z6941 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2846⟩,⟨⟨(R Z167 u8 8),(R Z4752 u8 8),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1070 93),(R Z5542 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 Z2084 45),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3351⟩,⟨⟨Z334,(R (R Z4870 u8 8) u102 102),Z334,Z334⟩,⟨Z1322,Z6038,Z1322,Z1322⟩,(R u109 Z2359 109),Z3733⟩,⟨⟨(R u91 Z557 91),Z5067,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u93 Z1494 93),Z6378,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2586 49),Z4060⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4449,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z957 u27 27),(R Z5345 u106 106),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R u44 Z1827 44),Z7092,(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u49 Z2895 49)⟩,⟨⟨Z187,(R (R Z4777 u8 8) u106 106),Z187,Z187⟩,⟨(R Z1142 u88 88),(R Z5632 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u44 Z2199 44),Z7495,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3456⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4924,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1357,Z6114,Z1357,Z1357⟩,(R (R (R Z2483 u80 80) u104 104) u108 108),Z3800⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5108 u106 106),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1534 93),Z6494,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2628,Z4128⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4594 u102 102) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z995 24),Z5421,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z7398 u16 16) u80 80),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨Z244,(R Z4803 u8 8),Z244,Z244⟩,⟨(R Z1195 u88 88),(R (R Z5754 u102 102) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u44 Z2251 44),(R Z7622 u64 64),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3540⟩,⟨⟨Z478,Z4962,Z478,Z478⟩,⟨(R u91 Z1412 91),(R Z6202 u104 104),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u113 Z2514 113),Z3875⟩,⟨⟨(R Z695 u16 16),(R (R Z5158 u102 102) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1606,Z6578,Z1606,Z1606⟩,(R Z2680 u124 124),Z4216⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4693,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,(R Z5476 u102 102),Z1018,Z1018⟩,⟨(R u103 Z2016 103),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z290,(R (R Z4831 u8 8) u106 106),Z290,Z290⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5966,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,(R u109 Z2317 109),Z3620⟩,⟨⟨(R Z533 u27 27),(R (R Z5022 u102 102) u106 106),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨Z1450,(R Z6290 u64 64),Z1450,Z1450⟩,(R u113 Z2549 113),(R Z4006 u8 8)⟩,⟨⟨(R Z773 u80 80),Z5225,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6694,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u126 Z2778 126),Z4298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,Z5317,Z922,Z922⟩,⟨Z1800,(R Z7012 u104 104),Z1800,Z1800⟩,(R u24 Z2856 24)⟩,⟨⟨Z175,(R Z4757 u8 8),Z175,Z175⟩,⟨(R u93 Z1083 93),(R Z5555 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2133 u106 106),(R (R (R Z7466 u16 16) u80 80) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3359⟩,⟨⟨(R u103 Z341 103),(R (R Z4884 u8 8) u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1330,Z6058,Z1330,Z1330⟩,(R u45 Z2386 45),Z3756⟩,⟨⟨Z567,(R Z5081 u106 106),Z567,Z567⟩,⟨(R u29 Z1502 29),Z6394,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2590 49),Z4068⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4518 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z967 91),(R Z5373 u102 102),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1831,(R (R Z7199 u16 16) u80 80),Z1831,Z1831⟩,(R Z2942 u125 125)⟩,⟨⟨Z191,(R Z4784 u8 8),Z191,Z191⟩,⟨(R Z1147 u88 88),Z5639,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2235,Z7520,Z2235,Z2235⟩,Z3467⟩,⟨⟨(R u65 Z441 65),Z4932,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1390 91),Z6134,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u49 Z2490 49),Z3816⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5120 u106 106),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1555 29),Z6518,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u60 Z2648 60),(R Z4154 u102 102)⟩⟩,⟨⟨⟨Z88,(R Z4601 u102 102),Z88,Z88⟩,⟨Z999,Z5433,Z999,Z999⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R (R Z7403 u16 16) u80 80) u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u60 Z3067 60)⟩,⟨⟨Z264,(R Z4808 u8 8),Z264,Z264⟩,⟨(R Z1199 u88 88),Z5779,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2255 44),(R Z7743 u104 104),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3550⟩,⟨⟨Z496,Z4974,Z496,Z496⟩,⟨Z1427,(R Z6230 u64 64),Z1427,Z1427⟩,(R u113 Z2518 113),Z3884⟩,⟨⟨(R Z718 u80 80),(R Z5174 u106 106),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6594,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u113 Z2714 113),Z4235⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4735 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,(R Z5490 u106 106),Z1025,Z1025⟩,⟨(R u103 Z2023 103),(R (R Z7441 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z3310⟩,⟨⟨(R Z298 u102 102),(R Z4849 u8 8),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1254,Z5986,Z1254,Z1254⟩,(R u109 Z2322 109),Z3639⟩,⟨⟨Z539,(R Z5036 u106 106),Z539,Z539⟩,⟨(R Z1465 u124 124),(R (R Z6310 u16 16) u80 80),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u113 Z2553 113),(R (R Z4014 u8 8) u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5231,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1734,(R (R Z6782 u16 16) u80 80),Z1734,Z1734⟩,(R u63 Z2805 63),Z4319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4401,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,Z5323,Z927,Z927⟩,⟨Z1818,(R (R Z7068 u16 16) u80 80),Z1818,Z1818⟩,Z2871⟩,⟨⟨Z179,(R Z4762 u8 8),Z179,Z179⟩,⟨(R u24 Z1098 24),Z5577,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u44 Z2151 44),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3384⟩,⟨⟨(R u103 Z345 103),(R Z4894 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1345,Z6078,Z1345,Z1345⟩,(R u109 (R u103 Z2410 103) 109),Z3763⟩,⟨⟨(R u44 Z575 44),Z5089,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1508 29),Z6414,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2604 113),(R Z4095 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4534,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z979 91),(R Z5385 u102 102),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u44 Z1835 44),(R (R Z7298 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4790 u8 8) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1158 24),Z5712,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2239 u108 108),Z7528,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3495⟩,⟨⟨Z460,Z4942,Z460,Z460⟩,⟨(R u91 Z1396 91),Z6162,(R u91 Z1396 91),(R u91 Z1396 91)⟩,(R u49 Z2505 49),Z3823⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5139 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6538 u104 104),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,Z2666,Z4171⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4608 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1003,Z5439,Z1003,Z1003⟩,⟨Z1925,(R (R Z7408 u16 16) u80 80),Z1925,Z1925⟩,(R u126 Z3196 126)⟩,⟨⟨(R Z270 u8 8),(R (R Z4817 u8 8) u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1205 24),(R Z5802 u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,(R u60 (R u44 Z2259 44) 60),Z3589⟩,⟨⟨Z506,(R Z5003 u102 102),Z506,Z506⟩,⟨(R u60 Z1432 60),Z6250,(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u49 Z2524 49),(R Z3984 u8 8)⟩,⟨⟨Z722,(R Z5201 u106 106),Z722,Z722⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6614 u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2734,Z4258⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4740 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,Z5510,Z1035,Z1035⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z7445 u16 16) u80 80) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3319⟩,⟨⟨Z317,(R Z4854 u8 8),Z317,Z317⟩,⟨(R u93 Z1287 93),Z6006,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2329,Z3645⟩,⟨⟨(R u91 Z544 91),Z5043,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u93 Z1484 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2557 113),(R Z4031 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5261 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1754,Z1754⟩,(R u103 Z2819 103),Z4332⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4349,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z904,(R Z5292 u106 106),Z904,Z904⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6932 u16 16) u80 80),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R Z2835 u127 127)⟩,⟨⟨(R Z164 u8 8),(R Z4746 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1041 u88 88),Z5532,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2047,(R (R (R Z7453 u16 16) u80 80) u104 104),Z2047,Z2047⟩,Z3328⟩,⟨⟨Z331,(R Z4863 u8 8),Z331,Z331⟩,⟨Z1309,(R Z6026 u64 64),Z1309,Z1309⟩,(R u45 Z2336 45),Z3690⟩,⟨⟨(R u91 Z550 91),Z5060,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u93 Z1490 93),Z6358,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2577 49),Z4050⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4407,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z933,Z5341,Z933,Z933⟩,⟨Z1824,Z7085,Z1824,Z1824⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z184,(R Z4770 u8 8),Z184,Z184⟩,⟨Z1114,(R Z5610 u106 106),Z1114,Z1114⟩,⟨Z2189,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2189,Z2189⟩,Z3451⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4921,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1354,(R Z6098 u64 64),Z1354,Z1354⟩,Z2435,Z3794⟩,⟨⟨Z599,Z5098,Z599,Z599⟩,⟨(R u93 Z1531 93),Z6438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2615 113),Z4104⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z990 24),Z5403,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1848,Z7310,Z1848,Z1848⟩,(R u91 Z3045 91)⟩,⟨⟨(R u65 Z227 65),(R Z4799 u8 8),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1190,(R Z5734 u106 106),Z1190,Z1190⟩,⟨(R u60 (R u44 Z2248 44) 60),Z7537,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,Z3505⟩,⟨⟨Z475,(R Z4957 u102 102),Z475,Z475⟩,⟨(R u91 Z1409 91),Z6190,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u113 Z2511 113),Z3861⟩,⟨⟨(R Z692 u16 16),(R Z5148 u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6562,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,Z2677,Z4200⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4656 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1008 24),Z5469,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1937,(R (R Z7417 u16 16) u80 80),Z1937,Z1937⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z284,(R Z4827 u8 8),Z284,Z284⟩,⟨(R u24 Z1214 24),Z5853,(R u24 Z1214 24),(R u24 Z1214 24)⟩,(R u109 Z2313 109),Z3615⟩,⟨⟨(R Z511 u106 106),(R Z5014 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u91 Z1444 91),Z6278,(R u91 Z1444 91),(R u91 Z1444 91)⟩,(R u49 Z2530 49),(R Z3992 u8 8)⟩,⟨⟨(R Z748 u16 16),Z5216,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6658,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u126 Z2771 126),(R Z4288 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4378,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z5303,Z908,Z908⟩,⟨Z1789,(R (R Z6944 u16 16) u80 80),Z1789,Z1789⟩,(R u24 Z2847 24)⟩,⟨⟨Z172,(R Z4753 u8 8),Z172,Z172⟩,⟨(R u93 Z1076 93),(R Z5544 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2121 109),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3352⟩,⟨⟨(R u103 Z335 103),(R (R Z4871 u8 8) u102 102),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1323,(R (R Z6042 u16 16) u80 80),Z1323,Z1323⟩,(R u126 (R u109 Z2365 109) 126),Z3735⟩,⟨⟨(R u91 Z558 91),Z5068,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u93 Z1496 93),Z6382,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2587 49),Z4062⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4451,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z959,Z5347,Z959,Z959⟩,⟨Z1828,(R (R Z7188 u16 16) u80 80),Z1828,Z1828⟩,(R u113 Z2921 113)⟩,⟨⟨Z188,(R Z4778 u8 8),Z188,Z188⟩,⟨(R Z1143 u88 88),(R Z5633 u106 106),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2209,Z7512,Z2209,Z2209⟩,Z3460⟩,⟨⟨(R u1 Z408 1),Z4926,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z6118,Z1358,Z1358⟩,(R (R Z2485 u80 80) u104 104),Z3810⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5110,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6498,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u60 Z2633 60),Z4134⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4595 u102 102) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z996 24),(R Z5422 u102 102),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z7400 u16 16) u80 80),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z247,(R (R Z4804 u8 8) u102 102),Z247,Z247⟩,⟨(R Z1196 u88 88),(R Z5768 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u60 (R u44 Z2252 44) 60),(R Z7733 u104 104),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,Z3545⟩,⟨⟨Z486,Z4968,Z486,Z486⟩,⟨Z1413,Z6210,Z1413,Z1413⟩,(R u113 Z2515 113),Z3880⟩,⟨⟨Z696,(R Z5160 u102 102),Z696,Z696⟩,⟨(R (R Z1629 u16 16) u64 64),Z6582,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2682 49),(R Z4220 u102 102)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4695,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,(R Z5477 u102 102),Z1019,Z1019⟩,⟨(R u103 Z2019 103),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z295 u102 102),(R Z4832 u8 8),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R (R Z5970 u16 16) u80 80),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,(R u109 Z2318 109),Z3632⟩,⟨⟨(R Z535 u27 27),(R Z5023 u102 102),(R Z535 u27 27),(R Z535 u27 27)⟩,⟨Z1451,(R (R Z6294 u16 16) u80 80),Z1451,Z1451⟩,(R u113 Z2550 113),(R Z4007 u8 8)⟩,⟨⟨(R Z774 u80 80),(R Z5226 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6698 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2783 u102 102),Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4386 u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,(R Z5318 u102 102),Z923,Z923⟩,⟨(R u103 Z1808 103),(R (R Z7015 u64 64) u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u24 Z2859 24)⟩,⟨⟨Z176,(R Z4758 u8 8),Z176,Z176⟩,⟨Z1091,(R Z5566 u106 106),Z1091,Z1091⟩,⟨(R u44 Z2138 44),(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u44 Z2138 44),(R u44 Z2138 44)⟩,Z3373⟩,⟨⟨(R u103 Z342 103),(R (R Z4885 u8 8) u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1333,Z6062,Z1333,Z1333⟩,(R u63 (R u45 Z2394 45) 63),Z3758⟩,⟨⟨(R u44 Z569 44),Z5083,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1503 29),(R Z6398 u64 64),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2591 49),Z4070⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4526 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,Z5376,Z968,Z968⟩,⟨(R u44 Z1832 44),(R (R Z7200 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,Z2946⟩,⟨⟨Z192,(R Z4785 u8 8),Z192,Z192⟩,⟨Z1148,Z5643,Z1148,Z1148⟩,⟨(R Z2236 u108 108),Z7522,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3488⟩,⟨⟨(R u65 Z447 65),Z4933,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1391 91),(R Z6138 u104 104),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u49 Z2491 49),Z3817⟩,⟨⟨Z618,Z5121,Z618,Z618⟩,⟨(R u29 Z1556 29),Z6522,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2651,(R Z4156 u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4602 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1000 24),(R Z5434 u102 102),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1871,(R (R Z7405 u16 16) u80 80),Z1871,Z1871⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨Z265,(R Z4809 u8 8),Z265,Z265⟩,⟨Z1200,(R (R Z5796 u102 102) u106 106),Z1200,Z1200⟩,(R u60 (R u44 Z2256 44) 60),Z3553⟩,⟨⟨Z497,Z4980,Z497,Z497⟩,⟨(R u60 Z1428 60),(R (R Z6234 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u113 Z2519 113),Z3885⟩,⟨⟨(R Z719 u80 80),Z5178,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1654 u88 88),(R Z6598 u64 64),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u113 Z2719 113),Z4240⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4736 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1029,Z5494,Z1029,Z1029⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z7442 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R Z299 u102 102),(R (R Z4850 u8 8) u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1278 u27 27),Z5990,(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u109 Z2324 109),Z3641⟩,⟨⟨(R u91 Z541 91),(R Z5037 u106 106),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u29 Z1470 29),(R (R Z6314 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2554 113),(R (R Z4016 u8 8) u102 102)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5240 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1735,Z1735⟩,(R Z2810 u39 39),Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4402,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z928,Z5330,Z928,Z928⟩,⟨Z1819,(R (R Z7072 u16 16) u80 80),Z1819,Z1819⟩,Z2877⟩,⟨⟨Z180,(R Z4763 u8 8),Z180,Z180⟩,⟨(R u24 Z1106 24),(R Z5599 u102 102),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u44 Z2152 44),(R (R Z7481 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3385⟩,⟨⟨(R u103 Z346 103),Z4905,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1347,Z6082,Z1347,Z1347⟩,(R u109 Z2412 109),Z3764⟩,⟨⟨Z579,Z5092,Z579,Z579⟩,⟨(R u93 Z1527 93),(R Z6418 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2605 113),(R Z4096 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4535,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),(R Z5386 u102 102),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u44 Z1836 44),(R (R Z7305 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨(R u1 Z200 1),(R (R Z4792 u8 8) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1164,(R (R Z5718 u102 102) u106 106),Z1164,Z1164⟩,⟨(R Z2240 u108 108),(R Z7530 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3496⟩,⟨⟨Z465,Z4946,Z465,Z465⟩,⟨(R u91 Z1400 91),Z6170,(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R u113 Z2506 113),Z3824⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5141 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6546,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,Z2667,Z4174⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4649 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1004,(R Z5457 u106 106),Z1004,Z1004⟩,⟨Z1928,(R (R Z7409 u16 16) u80 80),Z1928,Z1928⟩,(R u126 (R Z3206 u125 125) 126)⟩,⟨⟨(R Z273 u8 8),(R (R Z4819 u8 8) u106 106),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R u24 Z1206 24),(R Z5807 u102 102),(R u24 Z1206 24),(R u24 Z1206 24)⟩,(R u44 Z2260 44),Z3591⟩,⟨⟨(R Z507 u106 106),(R Z5005 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u60 Z1433 60),Z6254,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u49 Z2525 49),(R Z3986 u8 8)⟩,⟨⟨Z724,Z5202,Z724,Z724⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6618 u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2757,Z4270⟩⟩,⟨⟨⟨Z141,(R Z4741 u8 8),Z141,Z141⟩,⟨(R Z1036 u88 88),(R Z5512 u102 102),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z7448 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3320⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4855 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 (R u91 Z1292 91) 93),Z6010,(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u45 Z2330 45),Z3647⟩,⟨⟨Z545,Z5047,Z545,Z545⟩,⟨(R u93 Z1485 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2558 113),(R Z4032 u8 8)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5263,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z6840 u104 104),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,Z2820,(R Z4334 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4354,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z905,(R Z5293 u106 106),Z905,Z905⟩,⟨Z1765,(R (R Z6936 u16 16) u80 80),Z1765,Z1765⟩,Z2840⟩,⟨⟨Z165,(R Z4747 u8 8),Z165,Z165⟩,⟨Z1042,(R Z5535 u106 106),Z1042,Z1042⟩,⟨(R (R Z2053 u8 8) u39 39),(R (R Z7455 u16 16) u80 80),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3337⟩,⟨⟨Z332,(R Z4864 u8 8),Z332,Z332⟩,⟨Z1310,Z6030,Z1310,Z1310⟩,(R u45 Z2338 45),Z3691⟩,⟨⟨(R u91 Z554 91),Z5062,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u93 Z1491 93),Z6362,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2578 49),Z4056⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4408,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,Z5342,Z934,Z934⟩,⟨Z1825,Z7086,Z1825,Z1825⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z185,(R Z4773 u8 8),Z185,Z185⟩,⟨Z1140,Z5612,Z1140,Z1140⟩,⟨(R u44 Z2197 44),Z7490,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3452⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4922,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1355,Z6106,Z1355,Z1355⟩,(R u44 Z2440 44),Z3795⟩,⟨⟨Z605,Z5104,Z605,Z605⟩,⟨(R u93 Z1532 93),Z6442,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2616 113),Z4106⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4572,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,Z5408,Z992,Z992⟩,⟨Z1854,Z7311,Z1854,Z1854⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨(R u65 Z232 65),(R Z4800 u8 8),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1192,Z5738,Z1192,Z1192⟩,⟨(R u44 Z2249 44),Z7553,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3506⟩,⟨⟨Z476,(R Z4959 u106 106),Z476,Z476⟩,⟨(R u91 Z1410 91),Z6194,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u113 Z2512 113),Z3866⟩,⟨⟨(R Z693 u16 16),(R Z5150 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z6566 u64 64),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R Z2678 u124 124),Z4210⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4675,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1009,(R (R Z5474 u102 102) u106 106),Z1009,Z1009⟩,⟨Z1940,(R (R Z7419 u16 16) u80 80),Z1940,Z1940⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z285,(R Z4828 u8 8),Z285,Z285⟩,⟨(R u24 Z1216 24),Z5954,(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u109 Z2314 109),Z3618⟩,⟨⟨Z512,Z5015,Z512,Z512⟩,⟨(R u91 Z1445 91),Z6282,(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u49 Z2531 49),(R Z3994 u8 8)⟩,⟨⟨(R Z771 u80 80),Z5217,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6674,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2773,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4380,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z920,Z5313,Z920,Z920⟩,⟨(R u103 Z1796 103),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u24 Z2850 24)⟩,⟨⟨Z173,(R Z4754 u8 8),Z173,Z173⟩,⟨(R u93 Z1077 93),(R (R Z5552 u102 102) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2122 109),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3353⟩,⟨⟨(R u103 Z336 103),(R (R Z4872 u8 8) u102 102),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1327,Z6046,Z1327,Z1327⟩,Z2382,Z3739⟩,⟨⟨Z560,Z5073,Z560,Z560⟩,⟨(R (R u93 Z1499 93) u125 125),Z6386,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u49 Z2588 49),Z4064⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4454,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z960 u27 27),Z5348,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u44 Z1829 44),(R (R Z7191 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u113 Z2927 113)⟩,⟨⟨Z189,(R Z4779 u8 8),Z189,Z189⟩,⟨(R Z1144 u88 88),(R Z5634 u106 106),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2230,Z7513,Z2230,Z2230⟩,Z3462⟩,⟨⟨(R u65 Z434 65),(R Z4928 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1359,Z6126,Z1359,Z1359⟩,(R (R (R Z2486 u80 80) u104 104) u108 108),Z3811⟩,⟨⟨(R Z615 u108 108),Z5111,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6502 u104 104),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u60 Z2645 60),Z4136⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4596 u102 102) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z997,Z5426,Z997,Z997⟩,⟨(R Z1867 u104 104),(R (R Z7401 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨Z255,(R (R Z4806 u8 8) u106 106),Z255,Z255⟩,⟨(R Z1197 u88 88),(R Z5770 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u44 Z2253 44),Z7735,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3546⟩,⟨⟨Z488,(R Z4972 u106 106),Z488,Z488⟩,⟨Z1425,Z6218,Z1425,Z1425⟩,(R u113 Z2516 113),Z3881⟩,⟨⟨Z714,(R Z5172 u106 106),Z714,Z714⟩,⟨Z1639,Z6586,Z1639,Z1639⟩,(R u49 Z2694 49),(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4733 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1023,(R Z5488 u106 106),Z1023,Z1023⟩,⟨(R u103 Z2021 103),(R (R Z7438 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z296 u102 102),(R Z4833 u8 8),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5974,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,(R u109 Z2319 109),Z3633⟩,⟨⟨(R Z536 u27 27),(R Z5024 u102 102),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1453,(R (R Z6298 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2551 113),(R Z4008 u8 8)⟩,⟨⟨Z776,(R Z5228 u106 106),Z776,Z776⟩,⟨Z1712,(R Z6710 u64 64),Z1712,Z1712⟩,Z2787,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4388 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,(R Z5320 u106 106),Z925,Z925⟩,⟨(R u103 Z1809 103),Z7039,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2867⟩,⟨⟨Z177,(R (R Z4759 u8 8) u102 102),Z177,Z177⟩,⟨Z1095,(R Z5567 u106 106),Z1095,Z1095⟩,⟨Z2145,(R (R Z7476 u16 16) u80 80),Z2145,Z2145⟩,Z3375⟩,⟨⟨Z343,(R Z4889 u8 8),Z343,Z343⟩,⟨Z1335,Z6066,Z1335,Z1335⟩,(R u45 Z2395 45),Z3759⟩,⟨⟨Z573,Z5084,Z573,Z573⟩,⟨(R u29 Z1505 29),Z6406,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2602 113),Z4078⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4528 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z970 91),Z5377,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u44 Z1833 44),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u60 Z2962 60)⟩,⟨⟨Z193,(R Z4786 u8 8),Z193,Z193⟩,⟨(R u24 Z1154 24),(R Z5710 u106 106),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2237 u108 108),Z7525,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3489⟩,⟨⟨Z455,Z4939,Z455,Z455⟩,⟨(R u91 Z1394 91),Z6146,(R u91 Z1394 91),(R u91 Z1394 91)⟩,(R u49 Z2492 49),Z3818⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5122,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6530 u64 64),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,Z2660,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4603 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1001 24),(R Z5436 u106 106),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7406 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z267,(R Z4815 u8 8),Z267,Z267⟩,⟨(R u24 Z1202 24),(R (R Z5797 u102 102) u106 106),(R u24 Z1202 24),(R u24 Z1202 24)⟩,(R u44 Z2257 44),Z3564⟩,⟨⟨Z499,Z4981,Z499,Z499⟩,⟨(R u60 Z1429 60),Z6238,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u113 Z2521 113),Z3886⟩,⟨⟨(R Z720 u80 80),Z5183,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1655 u80 80),(R Z6606 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u113 Z2720 113),Z4254⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4737 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1030,Z5495,Z1030,Z1030⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z3317⟩,⟨⟨Z300,(R (R Z4852 u8 8) u106 106),Z300,Z300⟩,⟨(R u93 (R u91 Z1281 91) 93),Z5994,(R u93 (R u91 Z1281 91) 93),(R u93 (R u91 Z1281 91) 93)⟩,(R u109 Z2326 109),Z3642⟩,⟨⟨Z542,(R Z5038 u106 106),Z542,Z542⟩,⟨(R u29 Z1473 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2555 113),(R Z4028 u8 8)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5242,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,(R (R Z6787 u16 16) u80 80),Z1736,Z1736⟩,(R u103 Z2816 103),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4403,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z930,(R Z5331 u102 102),Z930,Z930⟩,⟨Z1821,(R (R Z7080 u16 16) u80 80),Z1821,Z1821⟩,(R Z2887 u104 104)⟩,⟨⟨Z181,(R Z4764 u8 8),Z181,Z181⟩,⟨(R u24 Z1107 24),(R Z5601 u106 106),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2154,(R (R Z7484 u16 16) u80 80),Z2154,Z2154⟩,Z3422⟩,⟨⟨Z347,Z4911,Z347,Z347⟩,⟨Z1348,Z6086,Z1348,Z1348⟩,(R u109 (R u103 Z2419 103) 109),Z3765⟩,⟨⟨(R u44 Z580 44),(R Z5093 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1528 93),Z6426,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2612 113),Z4100⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4538,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),(R Z5397 u106 106),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1837,(R (R (R Z7306 u16 16) u64 64) u80 80),Z1837,Z1837⟩,Z2999⟩,⟨⟨(R u1 Z201 1),(R Z4793 u8 8),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1174,(R Z5720 u102 102),Z1174,Z1174⟩,⟨Z2241,Z7533,Z2241,Z2241⟩,Z3498⟩,⟨⟨Z466,Z4947,Z466,Z466⟩,⟨(R u91 Z1406 91),(R (R Z6174 u16 16) u80 80),(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u113 Z2507 113),Z3825⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5142,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z6550,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,Z2673,Z4176⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4651 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1005,Z5459,Z1005,Z1005⟩,⟨Z1931,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1931,Z1931⟩,(R u126 (R Z3207 u125 125) 126)⟩,⟨⟨Z275,(R Z4820 u8 8),Z275,Z275⟩,⟨(R u24 Z1208 24),(R Z5838 u106 106),(R u24 Z1208 24),(R u24 Z1208 24)⟩,(R u60 (R u44 Z2261 44) 60),Z3595⟩,⟨⟨(R Z508 u106 106),Z5006,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u91 Z1440 91),Z6258,(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u49 Z2526 49),(R Z3988 u8 8)⟩,⟨⟨Z741,Z5203,Z741,Z741⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6622 u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u126 Z2762 126),Z4272⟩⟩,⟨⟨⟨Z150,(R (R Z4742 u8 8) u102 102),Z150,Z150⟩,⟨(R Z1037 u88 88),(R Z5514 u106 106),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u103 Z2029 103),(R (R Z7450 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3321⟩,⟨⟨Z328,(R (R Z4859 u8 8) u102 102),Z328,Z328⟩,⟨(R u93 (R u91 Z1293 91) 93),Z6014,(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u45 Z2331 45),Z3649⟩,⟨⟨(R u91 Z546 91),Z5057,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u93 Z1486 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2574,(R Z4033 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5270 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6842,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R u103 Z2823 103),(R Z4336 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25070 ok25070)
