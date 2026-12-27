import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s38391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 127555697705016) (lf 57349)) (node (lf 972878684850651272) (lf 8264825971336519286800) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 2056371) (lf 7379508371979579588652) (lf 2056371) (lf 2056371)) (node (lf 1990887) (lf 882806692436803640) (lf 1990887) (lf 1990887))) (node (node (lf 40133315338247) (lf 3441023) (lf 7969885242734605287460) (lf 40133315338247)) (node (lf 96218610196615) (lf 702645108377616408) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 8855446067257749012544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 1130534363923857512) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603766799) (lf 783712101566103580) (lf 8781623064364780814404) (lf 25840603766799)) (node (lf 1062952877763674276) (lf 7379409283991684235292) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 62128917192777) (lf 1130485979371716622) (lf 62128917192777) (lf 62128917192777)) (node (lf 134706416615604) (lf 891787498379329544) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 86321931657349) (lf 95668450803758) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 783713200205316126) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 12349300792) (lf 5973286937) (lf 5973286937)) (node (lf 3457291) (lf 1098986071150592020) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597579) (lf 3408215) (lf 127556637229126) (lf 1597579)) (node (lf 846763051944411276) (lf 711647909585862672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559221) (lf 8855401020266358947884) (lf 12953559221) (lf 12953559221)) (node (lf 15906709733) (lf 1130512371275055172) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 878296495001272336) (lf 7969822193439333613606) (lf 84122371432581)) (node (lf 31338833174537) (lf 6641584554839210524696) (lf 31338833174537) (lf 31338833174537)) (node (lf 57730333745223) (lf 1130504670667014152) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 78074452492296) (lf 15906726061) (lf 15906726061))) (node (node (lf 96217938911371) (lf 1080953531236483100) (lf 9076843028238220197958) (lf 96217938911371)) (node (lf 855780147877691534) (lf 7379472334386467536924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1531272257321074708) (lf 1071941932995690510) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 16577773782) (lf 8781695088973470040072) (lf 16577773782) (lf 16577773782))) (node (node (lf 47832447000599) (lf 864790095440904244) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407855654) (lf 7379562407478526738462) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056413) (lf 1999003) (lf 2056413) (lf 2056413)) (node (lf 3440925) (lf 108861718052886) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 16376332376) (lf 10000343173)) (node (lf 999903581552459918) (lf 7084324422609508073488) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 516127) (lf 8265105211006091182126) (lf 516127) (lf 516127)) (node (lf 7449927751) (lf 138001997496390) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 1080943082922860560) (lf 7305793459875714990136) (lf 1138699)) (node (lf 101716168335497) (lf 7084333434206809341976) (lf 101716168335497) (lf 101716168335497)) (node (lf 128106595147973) (lf 1130538755527983112) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911023) (lf 107761266884616) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361882121) (lf 900806791725080606) (lf 140753998102608) (lf 44531361882121)) (node (lf 3020234769) (lf 864776894657511452) (lf 3020234769) (lf 3020234769)) (node (lf 122610110881991) (lf 85222083919892) (lf 122610110881991) (lf 122610110881991)) (node (lf 25502253116) (lf 82472901722126) (lf 25502253116) (lf 25502253116))) (node (node (lf 963853893275631750) (lf 123151745310774) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825639465) (lf 783718697763455016) (lf 3825639465) (lf 3825639465)) (node (lf 6376054815) (lf 1130522264732368932) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 7231952421693516349462) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3408249) (lf 7305658340891777351716) (lf 2617368583)) (node (lf 95119098552453) (lf 864770297587744784) (lf 95119098552453) (lf 95119098552453)) (node (lf 581699) (lf 8855446060660679245876) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 127553751547984) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049483) (lf 864774695835664408) (lf 891820483728162884) (lf 95118293049483)) (node (lf 11611234443) (lf 7379562404179991855128) (lf 11611234443) (lf 11611234443)) (node (lf 14832672909) (lf 1130511268005314572) (lf 14832672909) (lf 14832672909)) (node (lf 141303419363561) (lf 7305658325498614562824) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 1080971124227833896) (lf 14161207443) (lf 14161207443)) (node (lf 16308936883) (lf 6641584558137745408030) (lf 16308936883) (lf 16308936883)) (node (lf 6510288983) (lf 1130512368188047382) (lf 6510288983) (lf 6510288983)) (node (lf 3195139) (lf 7969732108252646506510) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560971784) (lf 1008916274136809539) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 499739) (lf 8265006128515753967656) (lf 499739) (lf 499739)) (node (lf 1153045214564942040) (lf 1130512369261789222) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522875) (lf 135250937036836) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293515) (lf 17181376568) (lf 77978150488493595035746308)) (node (lf 221203) (lf 6346382602065745772560) (lf 221203) (lf 221203)) (node (lf 9224227824150015983770) (lf 864785690750533676) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925315) (lf 101165472284728) (lf 1925315) (lf 1925315))) (node (node (lf 79790579942186610048679940) (lf 684626312694005776) (lf 9076689887159191650340) (lf 79790579942186610048679940)) (node (lf 1035923583082487970) (lf 8264843990133075312664) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 13490512007) (lf 8855446079352376918102) (lf 13490512007) (lf 13490512007)) (node (lf 7449960523) (lf 138005085782124) (lf 7449960523) (lf 7449960523))) (node (node (lf 9961376916589078724614) (lf 85766403702812) (lf 972886377069412422) (lf 9961376916589078724614)) (node (lf 1433647) (lf 6346436651858344083484) (lf 1433647) (lf 1433647)) (node (lf 1513262256791027728) (lf 1130493675953225742) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 974963) (lf 1098987169856929800) (lf 974963) (lf 974963))) (node (node (lf 6641530511650192507012) (lf 864786790463569966) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 8855220868584682405918) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622395033) (lf 13288824902) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211535) (lf 9076689878363098628116) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3391835) (lf 135253218738246) (lf 1089541)) (node (lf 8117414155484147122316) (lf 8855148803294062952464) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 7896017207143898185774) (lf 12685058205) (lf 12685058205)) (node (lf 16443613413) (lf 1044942876092203076) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370117) (lf 89619861782544) (lf 8560172046994641551398) (lf 110511187370117)) (node (lf 2751766537) (lf 7895963151853741735960) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 1130512367248523272) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676909) (lf 666607517010395144) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671480967) (lf 774708756708950046) (lf 1071975465952673872) (lf 10671480967)) (node (lf 1071961176664227982) (lf 6641611578635998052380) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48934106587207) (lf 1107970730014720014) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986683961) (lf 1153056753664835592) (lf 7986683961) (lf 7986683961))) (node (node (lf 47832447049751) (lf 1008905279020490804) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 7896107270340352737310) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 16846340214) (lf 1826971) (lf 1826971)) (node (lf 3408159) (lf 135249997512726) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 16376463464) (lf 11074117765)) (node (lf 352291) (lf 6641611572038928285712) (lf 352291) (lf 352291)) (node (lf 105565935485086) (lf 900818886352879668) (lf 105565935485086) (lf 105565935485086)) (node (lf 6912794663) (lf 1130531063107223622) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 878287699444989976) (lf 8560181064089500958776) (lf 11476770955)) (node (lf 128105521160357) (lf 8855220865286147522584) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595147913) (lf 698139315498287116) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856946257) (lf 127552476479496) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724123619464) (lf 1080950779504255006) (lf 140753864687704) (lf 79724123619464)) (node (lf 7583670289) (lf 1080949679992520732) (lf 7583670289) (lf 7583670289)) (node (lf 135804250415255) (lf 1071941933398343700) (lf 135804250415255) (lf 135804250415255)) (node (lf 210014640521278) (lf 108861181181966) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 13745439023113) (lf 900825483422728227) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 8264925063722461151272) (lf 3825541145) (lf 3825541145)) (node (lf 15101321375) (lf 1071946881670430756) (lf 15101321375) (lf 15101321375)) (node (lf 3244337) (lf 1153049058022850582) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4765048839) (lf 3187075) (lf 9076545771971115532324) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 1080943082922754064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 1080969471201902646) (lf 1630403) (lf 1630403)) (node (lf 7047028777) (lf 138004682096720) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743109) (lf 1008895936929988632) (lf 1098987173883461700) (lf 95117487743109)) (node (lf 8633859947400709554314) (lf 7896107267041817853976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14765555852) (lf 137998105182220) (lf 14765555852) (lf 14765555852)) (node (lf 140753663541480) (lf 1098969577670623240) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 29139004465171) (lf 94568939175980) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 7895963155152276619294) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 1044920335768289302) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 9076536752677232869390) (lf 3293443) (lf 3293443))) (node (node (lf 101715094462601) (lf 1008923970718318659) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 8855337967672552390696) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 140752589668568) (lf 1130522264866586662) (lf 140752589668568) (lf 140752589668568)) (node (lf 3440961) (lf 108862791794726) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3342673) (lf 127556503011396) (lf 1335429)) (node (lf 1269907) (lf 7084252365015470014480) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 1080958476085542956) (lf 4362575901) (lf 4362575901)) (node (lf 8929278100447367282850) (lf 1044936279022436408) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209030) (lf 878287698908119056) (lf 9076770951952484466724) (lf 79791760605869320014209030)) (node (lf 1384489) (lf 6420178589958019465240) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 698139315229851656) (lf 1646665) (lf 1646665)) (node (lf 1126030764565946538) (lf 1130538762373087342) (lf 1126030764565946538) (lf 1126030764565946538))) (node (node (lf 96216999387275) (lf 900809546141335580) (lf 134153706799174) (lf 96216999387275)) (node (lf 7449468943) (lf 7379454319987958022172) (lf 7449468943) (lf 7449468943)) (node (lf 1728595) (lf 891797947900542990) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1062924286098538504) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 1008901980485435427) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638441930791) (lf 7896017198347805163550) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008925627905540248) (lf 14496784472) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3162391) (lf 1098997066267033620) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 15838576720) (lf 4630585349)) (node (lf 10551960982613777399830) (lf 7084306408210998558736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 963865983540707374) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 1130534361507938372) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261177481) (lf 900827137522073616) (lf 1107976775717748774) (lf 110512261177481)) (node (lf 57727112224777) (lf 774702702415675416) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 1044920334828765192) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 6124994647185017716744) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 810737553727979550) (lf 1071984262045827152) (lf 1187857)) (node (lf 7583686701) (lf 8264925057125391384604) (lf 7583686701) (lf 7583686701)) (node (lf 65426781003799) (lf 10403086356) (lf 65426781003799) (lf 65426781003799)) (node (lf 206716105588792) (lf 90169349013516) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 87421443301511) (lf 105557613084726) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558569) (lf 8855446048566051340318) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843421) (lf 1130494776941264932) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 7231862349700968775702) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 135255768875116) (lf 13221798021)) (node (lf 1400995) (lf 7895990169053459496976) (lf 1400995) (lf 1400995)) (node (lf 141300197728441) (lf 7379562419573154644020) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 134153707413574) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957888523) (lf 774708756306296856) (lf 134152767275064) (lf 24740957888523)) (node (lf 1044936279962468516) (lf 7896017195049270280216) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906121) (lf 16845471756) (lf 128107668906121) (lf 128107668906121)) (node (lf 7584211025) (lf 17180983304) (lf 7584211025) (lf 7584211025))) (node (node (lf 9731948680) (lf 783718705078321192) (lf 1108019664321953896) (lf 9731948680)) (node (lf 7583834129) (lf 8855301932278463594524) (lf 7583834129) (lf 7583834129)) (node (lf 135804116066455) (lf 738675561106538518) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248944352) (lf 130851414065166) (lf 17248944352) (lf 17248944352))) (node (node (lf 48929945346057) (lf 1008911880586788928) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115288604825) (lf 8264952085320225423400) (lf 106115288604825) (lf 106115288604825)) (node (lf 1843297) (lf 1107975678689460260) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 101166076067876) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355786375) (lf 3416479) (lf 8560118002699601379364) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 8265042144118633463824) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369576645) (lf 1008923970718318646) (lf 15369576645) (lf 15369576645)) (node (lf 128108608430249) (lf 1044953871208480856) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11611021453) (lf 1080971123154092056) (lf 1044942872669454404) (lf 11611021453)) (node (lf 3020201997) (lf 8855401009271242670104) (lf 3020201997) (lf 3020201997)) (node (lf 14966907023) (lf 1130533258238197772) (lf 14966907023) (lf 14966907023)) (node (lf 16443662515) (lf 7969822176946659196936) (lf 16443662515) (lf 16443662515))) (node (node (lf 3556974613) (lf 900814494413422636) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740197) (lf 6641602572536254922782) (lf 101716973740197) (lf 101716973740197)) (node (lf 794713) (lf 134150821691414) (lf 794713) (lf 794713)) (node (lf 3514795) (lf 101165002326036) (lf 3514795) (lf 3514795))) (node (node (lf 119307280490633) (lf 5829855753602429288464) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 6641611587432091074604) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 1071947981182058534) (lf 843843) (lf 843843)) (node (lf 3178821) (lf 130853024677926) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 135253084520516) (lf 1335431)) (node (lf 1279038238836817932) (lf 6198817656675055681552) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 499765) (lf 8855301941074556616748) (lf 499765) (lf 499765)) (node (lf 7047258149) (lf 138005085356088) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 756694357259911184) (lf 1108019659758551076) (lf 110510650499207)) (node (lf 57727112241189) (lf 7379409281792660979736) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 1130493675550572552) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 140754334695542) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956871) (lf 963856087936163868) (lf 1098997069622476870) (lf 9731956871)) (node (lf 131403384971431) (lf 6420241642551826022428) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 1130522263255973902) (lf 16309182611) (lf 16309182611)) (node (lf 135805928259798) (lf 140746615816200) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830433718291) (lf 1080959579020197934) (lf 47830433718291) (lf 47830433718291)) (node (lf 30239992635415) (lf 900806791724974110) (lf 30239992635415) (lf 30239992635415)) (node (lf 680011) (lf 15838961772) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 1153056754470141972) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2097232) (lf 2483200005)) (node (lf 105014031999119) (lf 8855193839290336739344) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 7896071250339426730030) (lf 4228309023) (lf 4228309023)) (node (lf 7986815079) (lf 1130538759554515012) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454313395251101828) (lf 1008885487811190800) (lf 1099005863568146470) (lf 7379454313395251101828)) (node (lf 57728185999369) (lf 8264916047727113371672) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 1130534357481406472) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194343) (lf 8559964864919107715080) (lf 16175194343) (lf 16175194343))) (node (node (lf 1140973577) (lf 864780749256523806) (lf 1071986461069115472) (lf 1140973577)) (node (lf 4362461201) (lf 7379508363183486566428) (lf 4362461201) (lf 4362461201)) (node (lf 103367511432038939215151126) (lf 882790749048438804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056427) (lf 738667310071709708) (lf 2056427) (lf 2056427))) (node (node (lf 118208171532423) (lf 117658683621430) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 7379472340983537303592) (lf 3825655833) (lf 3825655833)) (node (lf 6510338135) (lf 1130511269615927332) (lf 6510338135) (lf 6510338135)) (node (lf 3326245) (lf 8781388851895389683734) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3408241) (lf 2097396) (lf 1543577607)) (node (lf 88253503491431971867082756) (lf 7084360451406527102992) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922748) (lf 8265042163909842763828) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577781959) (lf 140750777180230) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652990688889487364) (lf 810737553325326360) (lf 1099005864776106040) (lf 9887652990688889487364)) (node (lf 1044936279962452104) (lf 900803493190090776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1044953874296258696) (lf 1130494775330652172) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584161873) (lf 8560027915313891016712) (lf 7584161873) (lf 7584161873))) (node (node (lf 82814444134824463330082835) (lf 864783498371137576) (lf 1108019664724607086) (lf 82814444134824463330082835)) (node (lf 11216124835160998084624) (lf 8855401011470265925660) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 9076770979996205891734) (lf 1130504671606538262) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303352131776) (lf 6125057700878335901710) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48932092846101) (lf 1080969471201927232) (lf 48932092846101) (lf 48932092846101)) (node (lf 105565532782744) (lf 1008898681950617640) (lf 105565532782744) (lf 105565532782744)) (node (lf 193520556818512) (lf 1130504672680280102) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424567) (lf 118758262374436) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3539325) (lf 7969876235535350530084) (lf 11208417415)) (node (lf 88859811120685952419553314) (lf 6198808653873847435288) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1026930679425286276) (lf 8265042170506912530496) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789159081) (lf 138005085618264) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11611119757) (lf 756694358065217564) (lf 1107993268392165444) (lf 11611119757)) (node (lf 130303739125925) (lf 6420178592157042720796) (lf 130303739125925) (lf 130303739125925)) (node (lf 14899789966) (lf 138005084995596) (lf 14899789966) (lf 14899789966)) (node (lf 9224480056519836713138) (lf 7969876220142187741192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3556941829) (lf 1008900885470511148) (lf 3556941829) (lf 3556941829)) (node (lf 134702591025317) (lf 7895981169550786134046) (lf 134702591025317) (lf 134702591025317)) (node (lf 729113) (lf 11007123492) (lf 729113) (lf 729113)) (node (lf 3211529) (lf 16375775252) (lf 3211529) (lf 3211529))) (node (node (lf 972861642219094152) (lf 684626311821590544) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564827) (lf 8264925065921484406828) (lf 1564827) (lf 1564827)) (node (lf 1990885) (lf 1107976778201088038) (lf 1990885) (lf 1990885)) (node (lf 3342661) (lf 107764488110136) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 130854232637496) (lf 90117)) (node (lf 1269787) (lf 8855121781696298680336) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 7896017206044386557996) (lf 1400987) (lf 1400987)) (node (lf 1892547) (lf 1130511270958104632) (lf 1892547) (lf 1892547))) (node (node (lf 22541666230281) (lf 3506559) (lf 8560181053094384680996) (lf 22541666230281)) (node (lf 127005338443943) (lf 7084252369413516525592) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 8265105225299742343240) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992019110232232) (lf 138005085749352) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 25840603750411) (lf 878297595318222876) (lf 1153040265016705092) (lf 25840603750411)) (node (lf 1062944631225090188) (lf 7895918118056491204636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 10403037198) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706416615604) (lf 7969885227341442498568) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516339658901) (lf 95662008352814) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 7084333437505344225310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 16845832248) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 891794095449096212) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335443) (lf 3424599) (lf 129755660517446) (lf 1335443)) (node (lf 990878240020267148) (lf 7084261372214724771856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559213) (lf 8855446056262632734764) (lf 12953559213) (lf 12953559213)) (node (lf 16443580645) (lf 107762542051396) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454789) (lf 783715955024183312) (lf 8560118003799113007142) (lf 92918464454789)) (node (lf 57728185999399) (lf 756688303906160664) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964745) (lf 882790748243132424) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 7969633025762309292040) (lf 16175177957) (lf 16175177957))) (node (node (lf 10671480971) (lf 1080949679992627228) (lf 1108019662040252486) (lf 10671480971)) (node (lf 1071961176664260774) (lf 7895981168451274506268) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 186922882973716) (lf 1130534357884059662) (lf 186922882973716) (lf 186922882973716)) (node (lf 135805928259798) (lf 1099005861554880520) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 30238650327059) (lf 900818892459933748) (lf 30238650327059) (lf 30238650327059)) (node (lf 93696104730989123407855638) (lf 7896071241543333707806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810587) (lf 2056436) (lf 1810587) (lf 1810587)) (node (lf 3490077) (lf 10066984982) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 135254426697816) (lf 11074084997)) (node (lf 8191210140077751713934) (lf 7379472327789397770256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 8855401021365870575662) (lf 12953575599) (lf 12953575599)) (node (lf 7449927719) (lf 972886381565771846) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 1080971122617221136) (lf 7969876246530466807864) (lf 1006739467)) (node (lf 128105521160359) (lf 7379481339386699038744) (lf 128105521160359) (lf 128105521160359)) (node (lf 110514274869385) (lf 140747891343368) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080995317913796782) (lf 108860778528776) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957261) (lf 963857187447791646) (lf 8707908156658962727000) (lf 5435957261)) (node (lf 7583670313) (lf 900805692213346332) (lf 7583670313) (lf 7583670313)) (node (lf 122610110881943) (lf 972862741596012564) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986864191) (lf 90169483231246) (lf 7986864191) (lf 7986864191))) (node (node (lf 963857191877664902) (lf 123158389325878) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3825639449) (lf 7084333443002902364200) (lf 3825639449) (lf 3825639449)) (node (lf 778271) (lf 1044925283906158628) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 1107967979624726550) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 7969741127546529169444) (lf 4764852231)) (node (lf 99517145063557) (lf 900799095143579664) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 900825483422728246) (lf 614467) (lf 614467)) (node (lf 7584161865) (lf 138004279394384) (lf 7584161865) (lf 7584161865))) (node (node (lf 10537246859) (lf 900809545872900120) (lf 7969885260326791331908) (lf 10537246859)) (node (lf 15772000427) (lf 7896071238244798824472) (lf 15772000427) (lf 15772000427)) (node (lf 15906414733) (lf 891797947766325260) (lf 15906414733) (lf 15906414733)) (node (lf 141303419347177) (lf 747672310303211528) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161436819) (lf 783720904101576748) (lf 14161436819) (lf 14161436819)) (node (lf 16308920467) (lf 756691602441043998) (lf 16308920467) (lf 16308920467)) (node (lf 5973401673) (lf 85222218137622) (lf 5973401673) (lf 5973401673)) (node (lf 3219847) (lf 8560027918612425900046) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 8855301938875533361192) (lf 516147) (lf 516147)) (node (lf 123709958095064) (lf 91269867634726) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 17181212708) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 108864805060676) (lf 1106053)) (node (lf 221195) (lf 6420169578360718196752) (lf 221195) (lf 221195)) (node (lf 1548349) (lf 900814488306368556) (lf 1548349) (lf 1548349)) (node (lf 1925283) (lf 138001057972280) (lf 1925283) (lf 1925283))) (node (node (lf 79791760533807327459983364) (lf 878285499884830736) (lf 8560262117887677497380) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 8855139800492854706200) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 698134917183275016) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 134156391768174) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961448974183116652550) (lf 107212853133340) (lf 1044943972181082182) (lf 9961448974183116652550)) (node (lf 3154468903) (lf 6420223628153316507676) (lf 3154468903) (lf 3154468903)) (node (lf 1513271052884049936) (lf 747682759824424974) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 974951) (lf 9076689871766028861448) (lf 974951) (lf 974951))) (node (node (lf 702645114753925252) (lf 878307492130979886) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772796967) (lf 810734797969588254) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687688) (lf 16845946950) (lf 123159866687688) (lf 123159866687688)) (node (lf 3244303) (lf 1044916484390387732) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3440987) (lf 17181491270) (lf 872488965)) (node (lf 1302559) (lf 6346436645261274316816) (lf 1302559) (lf 1302559)) (node (lf 12684992669) (lf 8264952088618760306734) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 1130531062973005892) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111941) (lf 864780748316999696) (lf 8560181054193896308774) (lf 110512261111941)) (node (lf 7046766629) (lf 8264898033328603856920) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 85221278613512) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080994218402152620) (lf 8559955857719852957704) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 11745222791) (lf 878296495940796446) (lf 1108004263508508752) (lf 11745222791)) (node (lf 3154485289) (lf 783712100693688348) (lf 3154485289) (lf 3154485289)) (node (lf 65426915254343) (lf 1130538755930636302) (lf 65426915254343) (lf 65426915254343)) (node (lf 7047159865) (lf 78074720927756) (lf 7047159865) (lf 7047159865))) (node (node (lf 84023517546404981246148614) (lf 1008913530995081268) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953558581) (lf 8265042151815214858270) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056403) (lf 2097307) (lf 2056403) (lf 2056403)) (node (lf 3440927) (lf 17181098006) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 135255500439656) (lf 13221601413)) (node (lf 417827) (lf 783705503623921680) (lf 417827) (lf 417827)) (node (lf 1581121) (lf 963869282075590708) (lf 1581121) (lf 1581121)) (node (lf 16040927463) (lf 1130533262130511942) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 734173610880778264) (lf 1098987173078155320) (lf 11476787339)) (node (lf 128104447385737) (lf 810731499434704920) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 1130484879725854732) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584211053) (lf 129751499767816) (lf 7584211053) (lf 7584211053))) (node (node (lf 79724123619464) (lf 1080971123556745246) (lf 1153056759033544792) (lf 79724123619464)) (node (lf 4362412049) (lf 7379562406379015110684) (lf 4362412049) (lf 4362412049)) (node (lf 135804116164807) (lf 138005085061140) (lf 135804116164807) (lf 135804116164807)) (node (lf 210014103650366) (lf 9530114062) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 31337759301653) (lf 900825489529700416) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703145) (lf 8855220874082240544808) (lf 106115288703145) (lf 106115288703145)) (node (lf 1827031) (lf 1130534359360454692) (lf 1827031) (lf 1827031)) (node (lf 3277107) (lf 1153052356557783062) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9597689991) (lf 3219847) (lf 1153012775078117412) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 8265006115321614434320) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 963880277192015926) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 16846323792) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940485) (lf 1008889885857701912) (lf 9076689904751377694788) (lf 9731940485)) (node (lf 1417261) (lf 8265042148516679974936) (lf 1417261) (lf 1417261)) (node (lf 15839297676) (lf 972862741059141644) (lf 15839297676) (lf 15839297676)) (node (lf 140753663525096) (lf 7231952413996934955016) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1946329107) (lf 864785697394393132) (lf 1946329107) (lf 1946329107)) (node (lf 11363464596172608782372) (lf 8264898036627138740254) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48934106505241) (lf 1130531059885998102) (lf 48934106505241) (lf 48934106505241)) (node (lf 3350935) (lf 1098979473678073870) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 1008923977362178134) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 8265105207707556298792) (lf 1564861) (lf 1564861)) (node (lf 140752589652184) (lf 1044926383417786406) (lf 140752589652184) (lf 140752589652184)) (node (lf 3506497) (lf 11140726822) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 129755526299716) (lf 1597573)) (node (lf 1269899) (lf 7379400270195359711248) (lf 1269899) (lf 1269899)) (node (lf 532541) (lf 7379562415175108132908) (lf 532541) (lf 532541)) (node (lf 1876069) (lf 1130531062167699512) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869320014209028) (lf 734173610343907344) (lf 8707908128071660404772) (lf 79791760605869320014209028)) (node (lf 2751782949) (lf 6641539518842936737816) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453701) (lf 10402988040) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 140753461534830) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 900805692213452828) (lf 1107994367903793222) (lf 9731956875)) (node (lf 61026049810471) (lf 7895963154052764991516) (lf 61026049810471) (lf 61026049810471)) (node (lf 712787) (lf 85221681266702) (lf 712787) (lf 712787)) (node (lf 7986896983) (lf 1071931485487497224) (lf 7986896983) (lf 7986896983))) (node (node (lf 810733705035423876) (lf 1008901984982138926) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 31339772698647) (lf 8264952079822667284510) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866572952) (lf 16846094424) (lf 123159866572952) (lf 123159866572952)) (node (lf 3211543) (lf 1099005862360186900) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 15972810832) (lf 1409392645)) (node (lf 10551960982613777399822) (lf 7379454313390888255504) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 1008901980485500974) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 134153573195844) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 963849490866397200) (lf 8560262118987189125158) (lf 110512261243017)) (node (lf 3825541129) (lf 7084324427007554584600) (lf 3825541129) (lf 3825541129)) (node (lf 57730333810761) (lf 1130531058946473992) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960495) (lf 7231799291609604079624) (lf 7449960495) (lf 7449960495))) (node (node (lf 9346855575561) (lf 878300893987373086) (lf 134155988697168) (lf 9346855575561)) (node (lf 4362461225) (lf 8855220867485170778140) (lf 4362461225) (lf 4362461225)) (node (lf 65426780905495) (lf 738675560972320788) (lf 65426780905495) (lf 65426780905495)) (node (lf 1693418338057388088) (lf 9395896332) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 118208171548823) (lf 109962102112310) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 6420241649148895789096) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304989) (lf 828752501791981604) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 7305649325995941199894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 135255903092846) (lf 7231862348606289805445)) (node (lf 1466531) (lf 8264925050528321617936) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 7896071253637961613364) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577847527) (lf 138005085470790) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957921293) (lf 878296495538143256) (lf 1107986671322398776) (lf 24740957921293)) (node (lf 1044928033423917192) (lf 8264952076524132401176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1044953874296258756) (lf 738675560435449868) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 62129722695761) (lf 6125057697579801018376) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9731932296) (lf 878297596123529256) (lf 140753864818792) (lf 9731932296)) (node (lf 11216124835161132335144) (lf 7896107269240841109532) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 9076798002144061571270) (lf 1130493676490096662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248944320) (lf 16375726094) (lf 17248944320) (lf 17248944320))) (node (node (lf 48932092846103) (lf 1008911876090257472) (lf 48932092846103) (lf 48932092846103)) (node (lf 105565532881064) (lf 864783491727278120) (lf 105565532881064) (lf 105565532881064)) (node (lf 1585320401457315920) (lf 1130538757407031332) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522869) (lf 107763145932836) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10134610055) (lf 3441021) (lf 1098979475154468900) (lf 10134610055)) (node (lf 1368103) (lf 8855337954478412857360) (lf 1368103) (lf 1368103)) (node (lf 13490495621) (lf 1080981565829988406) (lf 13490495621) (lf 13490495621)) (node (lf 132506789388489) (lf 1130533263338471512) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 95118293049477) (lf 734173611149213724) (lf 1062957271447371844) (lf 95118293049477)) (node (lf 7315234853) (lf 8855446045267516456984) (lf 7315234853) (lf 7315234853)) (node (lf 16040648847) (lf 1071941932861472780) (lf 16040648847) (lf 16040648847)) (node (lf 16577880275) (lf 8560117987306438590472) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 900814488306475052) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740181) (lf 774706000950558750) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510288921) (lf 138005085077526) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 9932767252) (lf 3547567) (lf 3547567))) (node (node (lf 119309428007061) (lf 6198790635077291409424) (lf 119309428007061) (lf 119309428007061)) (node (lf 2056381) (lf 783720896786710572) (lf 2056381) (lf 2056381)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195205) (lf 16375922726) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 17181474884) (lf 1597575)) (node (lf 1279055281468424212) (lf 6346391609265000529936) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 4094009373) (lf 8265042159511796252716) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 1130538758749208632) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325703) (lf 878294295977984016) (lf 140753864261668) (lf 92919001325703)) (node (lf 3825541159) (lf 7895918115857467949080) (lf 3825541159) (lf 3825541159)) (node (lf 48933703852103) (lf 747682759421771784) (lf 48933703852103) (lf 48933703852103)) (node (lf 13429734148749317144620) (lf 76974940848136) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 96217938927759) (lf 963877533110681628) (lf 1153040265150922822) (lf 96217938927759)) (node (lf 131403384971407) (lf 6641602571436743295004) (lf 131403384971407) (lf 131403384971407)) (node (lf 1089988771729391762) (lf 1044920335231418382) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577872102) (lf 8560262102494514708488) (lf 16577872102) (lf 16577872102))) (node (node (lf 17044108140551) (lf 1080971124630487086) (lf 17044108140551) (lf 17044108140551)) (node (lf 65424633258023) (lf 963857187447685150) (lf 65424633258023) (lf 65424633258023)) (node (lf 1558297153620230170) (lf 16846258284) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3490073) (lf 90170020102166) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3195235) (lf 127557845188696) (lf 4630683653)) (node (lf 855771350710796430) (lf 6420241635954756255760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 516151) (lf 8265006131814288850990) (lf 516151) (lf 516151)) (node (lf 7047274567) (lf 140750642962500) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 1008913528579162128) (lf 1108019659892768806) (lf 7379454317793297612932)) (node (lf 101716168335525) (lf 8855211858086892765208) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877828) (lf 134150821576712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192058031) (lf 90169080578056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44531361898505) (lf 864777994370547742) (lf 134156257165392) (lf 44531361898505)) (node (lf 7583834159) (lf 7896017197248293535772) (lf 7583834159) (lf 7583834159)) (node (lf 103367511432038389123694614) (lf 1130511268542185492) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3113068) (lf 1098968478427414540) (lf 3113068) (lf 3113068))) (node (node (lf 711652314142883974) (lf 117653516083254) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737953542185) (lf 7895981175048344272936) (lf 35737953542185) (lf 35737953542185)) (node (lf 794719) (lf 891802896575283236) (lf 794719) (lf 794719)) (node (lf 3162407) (lf 9076536757075279380502) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 17181884534) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 7379508356586416799760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441922744) (lf 8855337974269622157364) (lf 140750441922744) (lf 140750441922744)) (node (lf 16577781927) (lf 140754334302278) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 89620398653464) (lf 1099008063799394360) (lf 86321394720907)) (node (lf 1400875) (lf 963853888912801816) (lf 1400875) (lf 1400875)) (node (lf 1044953874296242312) (lf 828747552983023628) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 13577312605488510992464) (lf 1098968478158979080) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10134659219) (lf 900812295390167080) (lf 1153056760509939822) (lf 10134659219)) (node (lf 3691421747) (lf 8855446047466539712540) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061472918) (lf 882790749182656534) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303352131776) (lf 6789140487533087719438) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48932092846089) (lf 963880277192015939) (lf 48932092846089) (lf 48932092846089)) (node (lf 864792845361676440) (lf 1080956277062287400) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556769360) (lf 882796796832153638) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359035) (lf 127554355527716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3359103) (lf 8560172045895129923620) (lf 13355901063)) (node (lf 88859811084653856798556166) (lf 6346382606463792283672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 1130538760896692312) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6346382602072256233604) (lf 774708756574732316) (lf 140750642348100) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 6641539521041959993372) (lf 130303739125901) (lf 130303739125901)) (node (lf 15973531790) (lf 1107970729880502284) (lf 15973531790) (lf 15973531790)) (node (lf 16443654372) (lf 8707745983091911983112) (lf 16443654372) (lf 16443654372))) (node (node (lf 86321931657363) (lf 1080958479508570156) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702591025301) (lf 8264916051025648255006) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288969) (lf 16845668388) (lf 6510288969) (lf 6510288969)) (node (lf 3227913) (lf 135249863294996) (lf 3227913) (lf 3227913))) (node (node (lf 972878684850667668) (lf 7084234350616960499728) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 2056383) (lf 8855220876281263800364) (lf 2056383) (lf 2056383)) (node (lf 1876163) (lf 1130538757541249062) (lf 1876163) (lf 1876163)) (node (lf 3162439) (lf 108863999754296) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3408201) (lf 16376070200) (lf 90119)) (node (lf 237595) (lf 5829873768000938803216) (lf 237595) (lf 237595)) (node (lf 2056363) (lf 8264952087519248678956) (lf 2056363) (lf 2056363)) (node (lf 1892515) (lf 891813891691561016) (lf 1892515) (lf 1892515))) (node (node (lf 40133852274697) (lf 3539327) (lf 8707755005684329529380) (lf 40133852274697)) (node (lf 127005338427527) (lf 7379400274593406222360) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430052551) (lf 8855401035659521736776) (lf 14430052551) (lf 14430052551)) (node (lf 1080992018976014504) (lf 1130538761970434152) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 25840603750407) (lf 810737553593761820) (lf 8707908145663846449220) (lf 25840603750407)) (node (lf 1062952877763674252) (lf 8264852999531353325596) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843385361) (lf 16845488142) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443539636) (lf 8560181037701221892104) (lf 16443539636) (lf 16443539636))) (node (node (lf 99516071190661) (lf 107214061092910) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002839869819446395028) (lf 7895990176750040891422) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 13154607172) (lf 123709622509721) (lf 123709622509721)) (node (lf 3244301) (lf 8560181044298291658772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3490135) (lf 130855172161606) (lf 1597587)) (node (lf 990895282651873428) (lf 7379409277394614468624) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559197) (lf 810743594062610478) (lf 12953559197) (lf 12953559197)) (node (lf 15638241477) (lf 138001863278660) (lf 15638241477) (lf 15638241477))) (node (node (lf 110510650499205) (lf 878297594512916496) (lf 9076626837863919976486) (lf 110510650499205)) (node (lf 57727112241161) (lf 7084306412609045069848) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 1130511267736879112) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507057823917) (lf 81372987424776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 1044953867785797712) (lf 11745222795)) (node (lf 1071952929991475342) (lf 8264916049926136627228) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 186922882859028) (lf 134150821625870) (lf 186922882859028) (lf 186922882859028)) (node (lf 7986815065) (lf 9076842994153359736840) (lf 7986815065) (lf 7986815065))) (node (node (lf 47830836371475) (lf 900818886352986164) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104703966975552176150) (lf 8265006123018195828766) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827027) (lf 16509747227) (lf 1827027) (lf 1827027)) (node (lf 3522845) (lf 118757322850326) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 17181638744) (lf 13221568645)) (node (lf 303139) (lf 8264916043329066860560) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 8855446057362144362542) (lf 12953575583) (lf 12953575583)) (node (lf 7986798663) (lf 1130522267014070342) (lf 7986798663) (lf 7986798663))) (node (node (lf 80396297311661228071944203) (lf 734172511369134104) (lf 1098986073566511160) (lf 80396297311661228071944203)) (node (lf 128104447402121) (lf 7895990173451506008088) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906183) (lf 140754333794312) (lf 128107668906183) (lf 128107668906183)) (node (lf 1974385) (lf 9127460872) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 963877533244899358) (lf 1099005866923589720) (lf 5435957257)) (node (lf 4362444817) (lf 963856087936057372) (lf 4362444817) (lf 4362444817)) (node (lf 135804250415303) (lf 1044920335634071572) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014640652382) (lf 91268994875406) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 963857191810515078) (lf 131952334995510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543145) (lf 7379481348182792060968) (lf 4362543145) (lf 4362543145)) (node (lf 15101321431) (lf 1130531060825522212) (lf 15101321431) (lf 15101321431)) (node (lf 3178801) (lf 140747555340310) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617434119) (lf 3449251) (lf 8560036937906308562980) (lf 2617434119)) (node (lf 99517413499013) (lf 963849490866290704) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 963875879145439286) (lf 680003) (lf 680003)) (node (lf 7584161833) (lf 138004547862608) (lf 7584161833) (lf 7584161833))) (node (node (lf 11610988683) (lf 900803493190197272) (lf 8560181070686570725444) (lf 11610988683)) (node (lf 11745452171) (lf 8265006119719660945432) (lf 11745452171) (lf 11745452171)) (node (lf 15906611341) (lf 1130512367516958732) (lf 15906611341) (lf 15906611341)) (node (lf 132507124990184) (lf 7969741112153366380552) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7748434236364146507923) (lf 878297596391964716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089970077883973778) (lf 7084306415907579953182) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729175) (lf 972862741730230294) (lf 729175) (lf 729175)) (node (lf 3227907) (lf 8781388847497343172622) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 1080973872671359048) (lf 101715094462613) (lf 101715094462613)) (node (lf 516123) (lf 7896107275837910876200) (lf 516123) (lf 516123)) (node (lf 1153045214564942040) (lf 137999850012710) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3375425) (lf 101166210285606) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 13153992772) (lf 1138821)) (node (lf 1286299) (lf 6641530507245635469328) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 963864884029079596) (lf 4362575925) (lf 4362575925)) (node (lf 1990851) (lf 972878684984377400) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605864921497911300) (lf 734172510832263184) (lf 8781623046772594769956) (lf 79791760605864921497911300)) (node (lf 1035920284480454790) (lf 6198817661073102192664) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430036103) (lf 1130480481410842632) (lf 14430036103) (lf 14430036103)) (node (lf 15906726059) (lf 138005085798510) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448981879765196806) (lf 864780749122306076) (lf 1062958370958999622) (lf 9961448981879765196806)) (node (lf 3154436111) (lf 756690502929416220) (lf 3154436111) (lf 3154436111)) (node (lf 1513271053890756624) (lf 1130504671069667342) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 974935) (lf 972852292208951304) (lf 974935) (lf 974935))) (node (node (lf 810733705035423890) (lf 900815593925050414) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 31339772796951) (lf 7084360459103108497438) (lf 31339772796951) (lf 31339772796951)) (node (lf 123159866687640) (lf 1269840) (lf 123159866687640) (lf 123159866687640)) (node (lf 3293455) (lf 134150351355924) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409359877) (lf 3318163) (lf 14496235600) (lf 1409359877)) (node (lf 10551816850382935736334) (lf 6420223621556246741008) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564735) (lf 864786790262161454) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 1130533261996294212) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001391241) (lf 864770297789153296) (lf 972868784883367974) (lf 92919001391241)) (node (lf 31338833158153) (lf 6420241640352802766872) (lf 31338833158153) (lf 31338833158153)) (node (lf 57730333745221) (lf 137997836746760) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 1098959682065825800) (lf 1957999) (lf 1957999))) (node (node (lf 11745353871) (lf 783715955963707422) (lf 140751984590928) (lf 11745353871)) (node (lf 4362461229) (lf 7084333436405832597532) (lf 4362461229) (lf 4362461229)) (node (lf 48934106488855) (lf 140747891392526) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716105719896) (lf 7969633027961332547596) (lf 206716105719896) (lf 206716105719896))) (node (node (lf 87421443301523) (lf 1080962877555081268) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813337) (lf 8265105202209998159902) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728667) (lf 2097403) (lf 1728667) (lf 1728667)) (node (lf 3490079) (lf 6125057705276382412822) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 17181769832) (lf 11074183301)) (node (lf 1351843) (lf 7084333429808762830864) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 1008905279020384308) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 1071965573368102982) (lf 16577798375) (lf 16577798375))) (node (node (lf 765696608578928779) (lf 711652308504789016) (lf 972878680488017976) (lf 765696608578928779)) (node (lf 128105521160329) (lf 7084360455804573614104) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 698140415009931276) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856913489) (lf 16375676936) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79724123619464) (lf 774711505823563816) (lf 8781713156148537688168) (lf 79724123619464)) (node (lf 7583834153) (lf 7896071240443822080028) (lf 7583834153) (lf 7583834153)) (node (lf 118211661586583) (lf 10403102742) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720439936224313406) (lf 118756785979406) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 48929945346069) (lf 900825483422752832) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115288703129) (lf 7084360464600666636328) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967038111) (lf 134151425712164) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 1153056754604359702) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134560903) (lf 3375485) (lf 7305739405685070168100) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 8855301925681393827856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1613893) (lf 1008916274136809526) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 135250333057104) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293082253) (lf 1008913529116033048) (lf 1153030369411907652) (lf 95118293082253)) (node (lf 3020251173) (lf 8855337958876459368472) (lf 3020251173) (lf 3020251173)) (node (lf 15839494284) (lf 1044920335097200652) (lf 15839494284) (lf 15839494284)) (node (lf 16577896691) (lf 7305739390291907379208) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 864785690951942188) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464596172608782356) (lf 8855193846986918133790) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 5973401625) (lf 1071941933532561430) (lf 5973401625) (lf 5973401625)) (node (lf 3416479) (lf 82473304375316) (lf 3416479) (lf 3416479))) (node (node (lf 119309428007063) (lf 1080981571400237142) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 8855401018067335692328) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 1130531060959739942) (lf 843877) (lf 843877)) (node (lf 3522881) (lf 118758396592166) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 130855037943876) (lf 1138823)) (node (lf 1286173) (lf 8264843985735028801552) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 7896071249239915102252) (lf 4094074925) (lf 4094074925)) (node (lf 7315726437) (lf 1130533261190987832) (lf 7315726437) (lf 7315726437))) (node (node (lf 84122371432583) (lf 711647910458277904) (lf 1099005863433928740) (lf 84122371432583)) (node (lf 31338833174565) (lf 711652307632373784) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964805) (lf 16845438984) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742765) (lf 138005220065398) (lf 7315742765) (lf 7315742765))) (node (node (lf 87420906365063) (lf 900827138327379996) (lf 140750776565830) (lf 87420906365063)) (node (lf 61026049777679) (lf 8264898035527627112476) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309215443) (lf 137998239399950) (lf 16309215443) (lf 16309215443)) (node (lf 7986798679) (lf 134149546049544) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 1008901980485607470) (lf 1237015) (lf 1237015)) (node (lf 65424767508519) (lf 8855247890182446678046) (lf 65424767508519) (lf 65424767508519)) (node (lf 778323) (lf 15570526312) (lf 778323) (lf 778323)) (node (lf 3277079) (lf 9076843000750429503508) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 1998928) (lf 2483134469)) (node (lf 10551960982613777367054) (lf 7895963147455695224848) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 532543) (lf 1080959575597170734) (lf 532543) (lf 532543)) (node (lf 1892455) (lf 138005085454404) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 963877532305375248) (lf 1098997067474993190) (lf 6198790635083801870468)) (node (lf 7046897705) (lf 7379472332187444281368) (lf 7046897705) (lf 7046897705)) (node (lf 48933703852041) (lf 1130533257969762312) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503521126143666995246) (lf 7305586267904576503816) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1140973581) (lf 89620801306654) (lf 1108013059601662032) (lf 1140973581)) (node (lf 3154452497) (lf 810733698457960476) (lf 3154452497) (lf 3154452497)) (node (lf 103367511432038939215151174) (lf 747682760227078164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206715166064696) (lf 16375709708) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 118207768879239) (lf 109964249595958) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 6641602578033813061672) (lf 4362543159) (lf 4362543159)) (node (lf 1810589) (lf 1130504672546062372) (lf 1810589) (lf 1810589)) (node (lf 3227941) (lf 7969732112650693017622) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3309935) (lf 17181818990) (lf 1105927)) (node (lf 1351717) (lf 8855220860888101011472) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 8265006135112823734324) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911047) (lf 1107994370387132486) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 783715955561054232) (lf 140749837041720) (lf 80999653353768227677749252)) (node (lf 8560118005452542083208) (lf 8855247886883911794712) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 972888033719779464) (lf 1130493675819008012) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584194665) (lf 6789140484234552836104) (lf 7584194665) (lf 7584194665))) (node (node (lf 1543675923) (lf 810740302842593320) (lf 1153056760107286632) (lf 1543675923)) (node (lf 11216124825265393434640) (lf 8265042150715703230492) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8191327264458147414166) (lf 747682760361295894) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17248813248) (lf 135249460641806) (lf 17248813248) (lf 17248813248))) (node (node (lf 31337759285257) (lf 1008913531800387648) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565532881048) (lf 900812289283113000) (lf 105565532881048) (lf 105565532881048)) (node (lf 1585320401457315920) (lf 140748495478820) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359031) (lf 108862657576996) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3473789) (lf 9076626836764408348708) (lf 11208351879)) (node (lf 30239724216359) (lf 8855446040869469945872) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907571875973) (lf 1080987063388209206) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789388457) (lf 1071975468972752984) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10537246853) (lf 711654507528044572) (lf 1071964470836330564) (lf 10537246853)) (node (lf 7315234829) (lf 6198817663272125448220) (lf 7315234829) (lf 7315234829)) (node (lf 16040845455) (lf 1130534357749841932) (lf 16040845455) (lf 16040845455)) (node (lf 16577880243) (lf 7305793433487435923464) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946329093) (lf 900827139401121836) (lf 1946329093) (lf 1946329093)) (node (lf 103916265447589) (lf 7084324430306089467934) (lf 103916265447589) (lf 103916265447589)) (node (lf 729161) (lf 1107970730551590934) (lf 729161) (lf 729161)) (node (lf 3383707) (lf 118757188632596) (lf 3383707) (lf 3383707))) (node (node (lf 119309428007049) (lf 6420151563962208682000) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564851) (lf 7084333445201925619756) (lf 1564851) (lf 1564851)) (node (lf 1892581) (lf 134151559929894) (lf 1892581) (lf 1892581)) (node (lf 3227973) (lf 135251071254566) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 13288210502) (lf 1204363)) (node (lf 1279055281468424204) (lf 6420178585559972954128) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499757) (lf 8855337969871575646252) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 140749837656120) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 774708755769425936) (lf 1153056755543883812) (lf 110511187370119)) (node (lf 2751782921) (lf 8264852997332330070040) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874311) (lf 1130494775062216712) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177963) (lf 7969624018563054534664) (lf 16175177963) (lf 16175177963))) (node (node (lf 10671497359) (lf 1008895937198424092) (lf 8707908146763358076998) (lf 10671497359)) (node (lf 131403384938639) (lf 774704901438930972) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973254165) (lf 1130531059349127182) (lf 5973254165) (lf 5973254165)) (node (lf 16577872086) (lf 8707836055084459556872) (lf 16577872086) (lf 16577872086))) (node (node (lf 30238650343447) (lf 98966985687092) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424633258007) (lf 1008893184392478750) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 15973179502) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 91269531746326) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 129756868477016) (lf 4630814725)) (node (lf 999886538786652302) (lf 6641602564839673528336) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 8855301942174068244526) (lf 4228243487) (lf 4228243487)) (node (lf 7047274535) (lf 140754334285892) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 1080943082922598416) (lf 140753864278054) (lf 7379454317793767399558)) (node (lf 92919941079177) (lf 6641611576436974796824) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135164195684672269221896) (lf 138005084962824) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16175194287) (lf 91268592222216) (lf 16175194287) (lf 16175194287))) (node (node (lf 5435957263) (lf 900806791724818462) (lf 140753326932048) (lf 5435957263)) (node (lf 7583686673) (lf 8264952078723155656732) (lf 7583686673) (lf 7583686673)) (node (lf 119311441748167) (lf 891797948303196180) (lf 119311441748167) (lf 119311441748167)) (node (lf 25502253116) (lf 1098979473543856140) (lf 25502253116) (lf 25502253116))) (node (node (lf 7895918115861830975622) (lf 117660831105078) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953542169) (lf 8264916056523206393896) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 1130512369127571492) (lf 6510338079) (lf 6510338079)) (node (lf 3211559) (lf 7305658333195195957270) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 6789149506826970382372) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 8264952072126085890064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140750441906360) (lf 8265105214304626065460) (lf 140750441906360) (lf 140750441906360)) (node (lf 15503777959) (lf 118757658394704) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 83567380447256) (lf 1108019661100728376) (lf 95117487743115)) (node (lf 3154485291) (lf 1008889885857595416) (lf 3154485291) (lf 3154485291)) (node (lf 1486246156182241290) (lf 1130504670935449612) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 132507192107241) (lf 6789149491433807593480) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 1008913530189774888) (lf 140753999134838) (lf 14161191059)) (node (lf 92487031301390908245950482) (lf 6346436652957855711262) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 1130511268676403222) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162371) (lf 7231862345302922264590) (lf 3162371) (lf 3162371))) (node (node (lf 10330428896601853558792) (lf 963880284506996808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516157) (lf 7379562412976084877352) (lf 516157) (lf 516157)) (node (lf 141302345490649) (lf 1130511269750145062) (lf 141302345490649) (lf 141302345490649)) (node (lf 3391803) (lf 130852890460196) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3383707) (lf 1098986072224333860) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 6420169582758764707864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027664485213765386246) (lf 8265105220901695832128) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1080992019110461608) (lf 1130533264412213352) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 878296495806578716) (lf 8560262135479863541828) (lf 1171471)) (node (lf 130303739076749) (lf 711654506655629340) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728398) (lf 1130538755796418572) (lf 15973728398) (lf 15973728398)) (node (lf 134706416615604) (lf 1098986070345285640) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 99516071190675) (lf 1080958476085649452) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322458773) (lf 8855211861385427648542) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287234073) (lf 11141341222) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 17181081620) (lf 3293449) (lf 3293449))) (node (node (lf 7969822186296669536392) (lf 7379382255796850196496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1466539) (lf 810742494550982700) (lf 1466539) (lf 1466539)) (node (lf 1876131) (lf 140748629696550) (lf 1876131) (lf 1876131)) (node (lf 3211591) (lf 12348686392) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3457353) (lf 135252279214136) (lf 155659)) (node (lf 253979) (lf 6198808649475800924176) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 8855247897879028072492) (lf 2056347) (lf 2056347)) (node (lf 1990891) (lf 1130512370469748792) (lf 1990891) (lf 1990891))) (node (node (lf 40134926016521) (lf 734170311808974864) (lf 1098987171735978020) (lf 40134926016521)) (node (lf 783718705347707014) (lf 7895909108658213191704) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 15503794375) (lf 8855446071655795523656) (lf 15503794375) (lf 15503794375)) (node (lf 7449976939) (lf 1130534364192292972) (lf 7449976939) (lf 7449976939))) (node (node (lf 81604190059559036492267526) (lf 89620667088924) (lf 9076843027138708570180) (lf 81604190059559036492267526)) (node (lf 1062952877763625100) (lf 8855148809891132719132) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 62128917192721) (lf 738675560569667598) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 8707754990291166740488) (lf 2023543) (lf 2023543))) (node (node (lf 99516339626117) (lf 864786796906020910) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 8264925058224903012382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441666201) (lf 16845930564) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162383) (lf 1098987170662236180) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 16376184902) (lf 7158066364012550996100)) (node (lf 990895282651873420) (lf 8264852992934283558928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 7084360467899201519662) (lf 12685058221) (lf 12685058221)) (node (lf 15638241445) (lf 972885282054144068) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325701) (lf 810737552788455440) (lf 7969876236634862157862) (lf 92919001325701)) (node (lf 3825541157) (lf 7379454317788934766616) (lf 3825541157) (lf 3825541157)) (node (lf 48933703852101) (lf 891797947497889800) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175177901) (lf 7305577260705321746440) (lf 16175177901) (lf 16175177901))) (node (node (lf 96217938911367) (lf 756694358199435294) (lf 1062968266563715152) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 8855211860285916020764) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 138005085011982) (lf 1761367) (lf 1761367)) (node (lf 7986815033) (lf 1108019657879502856) (lf 7986815033) (lf 7986815033))) (node (node (lf 47830836371463) (lf 1008905283517022260) (lf 47830836371463) (lf 47830836371463)) (node (lf 93696104730989123407757334) (lf 8855301933377975222302) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056415) (lf 16510050422) (lf 2056415) (lf 2056415)) (node (lf 3359007) (lf 16375791638) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 130857453863016) (lf 10000375941)) (node (lf 319523) (lf 8855211853688846254096) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 864790088797044788) (lf 12819226783) (lf 12819226783)) (node (lf 7986798631) (lf 1044943975603830854) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 702645109250031640) (lf 891813886658396216) (lf 9597722763)) (node (lf 101716168319113) (lf 8264925054926368129048) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502125705) (lf 698136016963354636) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856946281) (lf 118756383326216) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724190736521) (lf 1008893184392585246) (lf 9076843038133824847960) (lf 79724190736521)) (node (lf 7583834157) (lf 1008892084880850972) (lf 7583834157) (lf 7583834157)) (node (lf 119311441649815) (lf 1130533258775068692) (lf 119311441649815) (lf 119311441649815)) (node (lf 210014640652350) (lf 101164599672846) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1253401) (lf 131954482479158) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 7895990182247599030312) (lf 4362543129) (lf 4362543129)) (node (lf 1843423) (lf 1130533259848810532) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 9076770944255903072278) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764917767) (lf 3539321) (lf 1098969579549671460) (lf 4764917767)) (node (lf 125906229502117) (lf 1008885487811084304) (lf 125906229502117) (lf 125906229502117)) (node (lf 1614019) (lf 1008911876090232886) (lf 1614019) (lf 1614019)) (node (lf 62129453998121) (lf 130852286480464) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720901) (lf 1008889885857439768) (lf 8707755023276515573828) (lf 86321394720901)) (node (lf 15772016811) (lf 8855301930079440338968) (lf 15772016811) (lf 15772016811)) (node (lf 15839494340) (lf 85221547048972) (lf 15839494340) (lf 15839494340)) (node (lf 140753663541484) (lf 8560036922513145774088) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1220629) (lf 810742501865848876) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 7379454321087469649950) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1130522263792844822) (lf 6510288983) (lf 6510288983)) (node (lf 3260675) (lf 1098968478561632270) (lf 3260675) (lf 3260675))) (node (node (lf 119307280507029) (lf 1080973874818842696) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 8265042157312772997160) (lf 417835) (lf 417835)) (node (lf 140752589668572) (lf 972868789379727398) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408193) (lf 107763280150566) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 118760409858116) (lf 1204357)) (node (lf 1302683) (lf 702640710331105296) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 1008900880973873196) (lf 4362575917) (lf 4362575917)) (node (lf 1990819) (lf 1130522266074546232) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869319544422404) (lf 702640711203520528) (lf 1098997067340775460) (lf 79791760605869319544422404)) (node (lf 1035923583015338118) (lf 6346391613663047041048) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 698136016694919176) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1108016360619688046) (lf 16040943787) (lf 16040943787))) (node (node (lf 87420906365067) (lf 864776894858919964) (lf 1071965570347958342) (lf 87420906365067)) (node (lf 7449468967) (lf 7084306414808068325404) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078722576) (lf 882790748645785614) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 974903) (lf 1044909887320621064) (lf 974903) (lf 974903))) (node (node (lf 810731505810817156) (lf 963877534318641198) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508531) (lf 7379508364282998194206) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311374549144) (lf 2056272) (lf 119311374549144) (lf 119311374549144)) (node (lf 3490067) (lf 1107966880113098772) (lf 3490067) (lf 3490067)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 15570108496) (lf 2483101701)) (node (lf 10551960965571011592206) (lf 756683905859649552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 900815587817996334) (lf 4362592311) (lf 4362592311)) (node (lf 16443547845) (lf 1071964473856475204) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187435657) (lf 900799095143686160) (lf 1044926379995037734) (lf 110511187435657)) (node (lf 57728185999397) (lf 6641602569237720039448) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933166948361) (lf 1130522262853320712) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211051) (lf 82472499068936) (lf 7584211051) (lf 7584211051))) (node (node (lf 6420178585566483398790) (lf 878297595452440606) (lf 1062977062656868432) (lf 6420178585566483398790)) (node (lf 3154485265) (lf 7895990175650529263644) (lf 3154485265) (lf 3154485265)) (node (lf 65426915254295) (lf 698140415546802196) (lf 65426915254295) (lf 65426915254295)) (node (lf 206716105719864) (lf 6051207673089068548108) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 118207768879251) (lf 105564055535670) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 8855401012569777553438) (lf 3825655861) (lf 3825655861)) (node (lf 1126021967398977690) (lf 747687708499165220) (lf 1126021967398977690) (lf 1126021967398977690)) (node (lf 3522847) (lf 6789140491931134230550) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3211631) (lf 16376496236) (lf 13221666949)) (node (lf 1368227) (lf 7379481334988652527632) (lf 1368227) (lf 1368227)) (node (lf 141300197744825) (lf 1080962874132054068) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 756694357796782104) (lf 1044936275599687736) (lf 1155085)) (node (lf 828755251310133384) (lf 7379508360984463310872) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 10403020812) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211049) (lf 135249057988616) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731948684) (lf 878296496611885096) (lf 1153051262549065832) (lf 9731948684)) (node (lf 7583637521) (lf 8265006121918684200988) (lf 7583637521) (lf 7583637521)) (node (lf 135804653068439) (lf 16845553686) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303419248833) (lf 127552879132686) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 31337759301641) (lf 963875879145463872) (lf 31337759301641) (lf 31337759301641)) (node (lf 101716973658265) (lf 7379508369780556333096) (lf 101716973658265) (lf 101716973658265)) (node (lf 1826975) (lf 138005085192228) (lf 1826975) (lf 1826975)) (node (lf 3391797) (lf 91270471270436) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208302727) (lf 3391869) (lf 7969822192339821985828) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 7896107262643771342864) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11953940559313576148996) (lf 1080973869248479286) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132506789404841) (lf 138005219033168) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10537279629) (lf 1080953530968047640) (lf 972885277557784644) (lf 10537279629)) (node (lf 3020251149) (lf 8265105198911463276568) (lf 3020251149) (lf 3020251149)) (node (lf 129757137633420) (lf 1130531059214909452) (lf 129757137633420) (lf 129757137633420)) (node (lf 16443662547) (lf 828737103596027912) (lf 16443662547) (lf 16443662547))) (node (node (lf 1946361877) (lf 878307491996762156) (lf 1946361877) (lf 1946361877)) (node (lf 11363464596172608667668) (lf 6420241643651337650206) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 6510288969) (lf 1130534358420930582) (lf 6510288969) (lf 6510288969)) (node (lf 3449251) (lf 90169885884436) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 5756068777307456864272) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 8855446054063609479208) (lf 1548459) (lf 1548459)) (node (lf 876645) (lf 1130533259983028262) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 16376168516) (lf 1204359)) (node (lf 10478020865789331144716) (lf 8855139796094808195088) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094074909) (lf 8265006130714777223212) (lf 4094074909) (lf 4094074909)) (node (lf 7047258181) (lf 1130534360702631992) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454791) (lf 878288798419763216) (lf 9076843009546522525732) (lf 92918464454791)) (node (lf 22542605918217) (lf 7084261376612771282968) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 738675560167014408) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194605) (lf 17181925620) (lf 7584194605) (lf 7584194605))) (node (node (lf 96216999387271) (lf 963856087935901724) (lf 8560262136579375169606) (lf 96216999387271)) (node (lf 96218744414351) (lf 8855193845887406506012) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 972862741193359374) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1107960283043332104) (lf 7986667575) (lf 7986667575))) (node (node (lf 17044108140563) (lf 1008913530592428078) (lf 17044108140563) (lf 17044108140563)) (node (lf 65424767508503) (lf 864777994169139230) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 16846225512) (lf 778267) (lf 778267)) (node (lf 3408153) (lf 140753864130580) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 16509747280) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 8264898028930557345808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 7379562416274619760686) (lf 4228309039) (lf 4228309039)) (node (lf 7449944167) (lf 1107993270875504708) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 1008895936393117712) (lf 9076770953051996094502) (lf 7379382255801213173892)) (node (lf 7046766601) (lf 7895981166252251250712) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874249) (lf 1071941932593037320) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194347) (lf 675614716265152520) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898509) (lf 86865915330590) (lf 140753058463824) (lf 44531361898509)) (node (lf 7583686697) (lf 7084360458003596869660) (lf 7583686697) (lf 7583686697)) (node (lf 103366625961301253300994070) (lf 828747553519894548) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056435) (lf 135249326424076) (lf 2056435) (lf 2056435))) (node (node (lf 118208171532435) (lf 117653515976739) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655849) (lf 7084324435803647606824) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 8560027923010472411158) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3342703) (lf 16510779510) (lf 1006706695)) (node (lf 29140078370853) (lf 810727101388193808) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 8855301945472603127860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 1130538759688732742) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887580933094851559428) (lf 810731499300347928) (lf 8560262128882793775160) (lf 9887580933094851559428)) (node (lf 1044936279962468488) (lf 864774695634255896) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1044945627757707400) (lf 747682759690207244) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194641) (lf 7969732104954111623176) (lf 7584194641) (lf 7584194641))) (node (node (lf 3422740499) (lf 92369915920424) (lf 1099009166800699500) (lf 3422740499)) (node (lf 11216124835161132302352) (lf 8265105201110486532124) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 9076798002144061571222) (lf 1130494776001740822) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303352131776) (lf 17181032462) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 48929945329673) (lf 1080969474624847936) (lf 48929945329673) (lf 48929945329673)) (node (lf 101716906541208) (lf 963862685005824040) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556818520) (lf 140754334023716) (lf 193520556818520) (lf 193520556818520)) (node (lf 3408183) (lf 11006509092) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355835527) (lf 3506557) (lf 7305793448880598712356) (lf 13355835527)) (node (lf 88858040197222780681601030) (lf 5829873772398985314328) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369543813) (lf 7896107289032050409536) (lf 15369543813) (lf 15369543813)) (node (lf 128108474212521) (lf 1130534362850115672) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11610988677) (lf 878288799225069596) (lf 134153572581444) (lf 11610988677)) (node (lf 95119232770189) (lf 6346391615862070296604) (lf 95119232770189) (lf 95119232770189)) (node (lf 15973728454) (lf 134150821609484) (lf 15973728454) (lf 15973728454)) (node (lf 16309182643) (lf 882780299124572168) (lf 16309182643) (lf 16309182643))) (node (node (lf 3557007381) (lf 963877534184423468) (lf 3557007381) (lf 3557007381)) (node (lf 101716973625493) (lf 7379472335485979164702) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973286937) (lf 1130538756467507222) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 127553281785876) (lf 3178761) (lf 3178761))) (node (node (lf 828746454143238280) (lf 6641512492847125954576) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 7895990184446622285868) (lf 1564843) (lf 1564843)) (node (lf 1925349) (lf 138005085208614) (lf 1925349) (lf 1925349)) (node (lf 3293509) (lf 17181229094) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 118760544075846) (lf 1335435)) (node (lf 121506572181645) (lf 6641539514444890226704) (lf 121506572181645) (lf 121506572181645)) (node (lf 499741) (lf 8265105209906579554348) (lf 499741) (lf 499741)) (node (lf 6778560549) (lf 891820488761327684) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261111943) (lf 774698305241579536) (lf 7231952430489609371686) (lf 110512261111943)) (node (lf 7046766631) (lf 8855148807692109463576) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453641) (lf 828747552714588168) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507057873069) (lf 9076428662987640897544) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11745239183) (lf 1008892084880957468) (lf 1099005865715630150) (lf 11745239183)) (node (lf 131404458745999) (lf 7084324429206577840156) (lf 131404458745999) (lf 131404458745999)) (node (lf 186922882973764) (lf 1130533258372415502) (lf 186922882973764) (lf 186922882973764)) (node (lf 135805928259798) (lf 8707908112678497615880) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 47830836387863) (lf 864790088797028387) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424633159703) (lf 1080950779504148510) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 16846274670) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 101165136543766) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 130856380121176) (lf 9463472261)) (node (lf 999903581552459926) (lf 774698304369164304) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516143) (lf 7896107279136445759534) (lf 516143) (lf 516143)) (node (lf 7986864231) (lf 108862053679174) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454317793767399556) (lf 1080953530431176720) (lf 1153056755678101542) (lf 7379454317793767399556)) (node (lf 128104447402149) (lf 783709901670432792) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125765) (lf 1107970729612066824) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040943791) (lf 101164197019656) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140957193) (lf 900809546275553310) (lf 134156391399504) (lf 1140957193)) (node (lf 4362444841) (lf 8855247889082935050268) (lf 4362444841) (lf 4362444841)) (node (lf 119311441748119) (lf 1130512368053829652) (lf 119311441748119) (lf 119311441748119)) (node (lf 3113020) (lf 6051198666989325418510) (lf 3113020) (lf 3113020))) (node (node (lf 963857191877664914) (lf 123151745204259) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4362543157) (lf 6641611585233067819048) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 972867689868099620) (lf 778327) (lf 778327)) (node (lf 3227943) (lf 9076545764274534137878) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3375481) (lf 7231871364596804927524) (lf 1543626759)) (node (lf 99517413531813) (lf 8855247882485865283600) (lf 99517413531813) (lf 99517413531813)) (node (lf 565315) (lf 8855401024664405458996) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 138003205521488) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731940491) (lf 864780748853870616) (lf 140753864425528) (lf 9731940491)) (node (lf 11745468587) (lf 1080947480969265176) (lf 11745468587) (lf 11745468587)) (node (lf 15906611397) (lf 882790748511567884) (lf 15906611397) (lf 15906611397)) (node (lf 141303419363565) (lf 7231871349203642138632) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 6420223629252828135454) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 891797948437413910) (lf 1777753) (lf 1777753)) (node (lf 3187075) (lf 7305649321597894688782) (lf 3187075) (lf 3187075))) (node (node (lf 10330573028832560988180) (lf 1008916274136809507) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 499763) (lf 7896071247040891846696) (lf 499763) (lf 499763)) (node (lf 141302345474265) (lf 891803996086911014) (lf 141302345474265) (lf 141302345474265)) (node (lf 3506491) (lf 16375906340) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1122313) (lf 3408255) (lf 9076680879959936892964) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 6641530511643681980440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736542807803314182) (lf 8855401031261475225664) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8855486620552901755048) (lf 1071984265065775208) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 17043571204107) (lf 783715955829489692) (lf 8707836088069808390212) (lf 17043571204107)) (node (lf 846771849111306380) (lf 7084261378811794538524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130856783495310) (lf 698140415144149006) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443654324) (lf 9076680864566774104072) (lf 16443654324) (lf 16443654324))) (node (node (lf 99516339626131) (lf 810743601377476654) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 6641611579735509680158) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288921) (lf 16845684774) (lf 6510288921) (lf 6510288921)) (node (lf 3326217) (lf 1098979474080727060) (lf 3326217) (lf 3326217))) (node (node (lf 972878684850667656) (lf 7895891089861657165840) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466523) (lf 7084360466799689891884) (lf 1466523) (lf 1466523)) (node (lf 1925351) (lf 140754334040102) (lf 1925351) (lf 1925351)) (node (lf 3227975) (lf 118759604551736) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p38391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x188c340522b848a48aa962c24725894b460e081bf001e047405b52cf8f7e1e2e42e878aa59b151c24752cb801e002c0dd52c9801606f2963c247054209ec940808ea58b18f4032827c8f2b214c3ca4389859a134405e438587120fb41c252c38b9612142a951e580fa47927ffc5c70bcd070e209841d17fd06fe0e18017037d3db6126804904d11c161e483c5159907660ec8f751ffe072c7d241d983b23dc40e98f6c83b307640e68f9e8dff1c142fc86fea58300740719188a57f18cc13852bd8d161b0a95dc0c701f509061f883eb0b92090295cc123004d4ade35684f6a56b183c01352b38bea17de2fb86c2a563169c27c52af841e489c11f48498fc62122956c75f10854aae37691bca553031c09752a78b9616ba390c6ed0e011c7638e86010e41466e107919b0b5d0a3e127865b051d4a962d89230a3eb110c8fa52a38b3a13da2f5c5c709ed08fe2e7823e8bd317ac2ce85e8a54316cc91847e1910a0fa43f787e0a53f0e8c44087d990ca1f628f7c44723dd089e1068226a53b110c361529b8b92178a94cc25105c2009a935c05d24d54a5e8b683d103114a561ca827ca527110c2295291823205423fdc7770ebf1d7c3fd847ea51f0064308528d8c9211fe230847ea51711840348480a44307ac910528987e2100c17f5287809e062a942c24f0cae1842855d0ab1e0a01a477350ab80b60174855528384fa4a068bf8776a4ff058429f851aa467127c919527d899e19ea93dc5c709f149e603592289d3f050c0a28e9ea4ef02343d9c7b324eb21ac3bc47c990ba1f22939c66b04f649c68bf8842a4df21a43e2526782863cd2919d23324ce0232936d24f101549ae230847f011a49a63fd926790d21dda43dc87b10fa204a932c4b7093a32a2931c2df0641352e70c83691a95498603584f8a4bf147c92ec873102f219440b525b88ce133492cc04508f148f630887370de616ba919c461048e1eec3fd827d0e221202917c6290dbe48f426f84e30d5649643a992330bba1c1437d922d07f2100c91752598dbe1d4292bc64b0cf948be211922f23651bc637886faa4ab0ee41e38c6290df1cec3b6c86f0eda20c42eb525388221132431c8730e621dbe3b78862a4a3117c237524f90d21fea926d24d1fde0a4c7ed524d85560a7c7e7524b8b4613a2002c00501b149261ca8bd484b7091412d524780da02da922c06b248701c427c52418c9619ea91ed23d0dbe18a435587510bba177c920821104260fe420184e901ee1bec300860d0c1e1b0c013812b064201f427c52418dbe1d442ef85dd0c5248fe37d922d8e6e48b291ec6df0ea216c4919523b9b4e36443928d94a473117c30b84a908dd48de3c287b4a46b18a437d52338ea248c62e385e2a45f0de417f522d8dde16ba915c3690c3200e412e522985be032c0974f2b9e56050c09a8f4a9e573cac09e8f32a44f056c0c55225840e10e40ce82308e8b1c343a25223906a20dc3f5445d841e08fa0c9c56f0ba506360c6800f0325116e12680430c620de4163826e817f11741f5845a817b02fc00580bca44301b405e47638ef21d8600487630ec1487e2ec921d8e96486e8b7882e8f3321943cc5219849e0b0c14652178c32096a90ac545091d484e328828ca423032c18b812ea41f196490350a1a1421c9485250b78e561c9c85b520d809e063a905c15b0381348e233824d00a2009a426c869109934866918d210b5d1fde41687f6a41321ac3d952078dda1c7a902c15b009a0df40c747b98a8a1c7a3b5c76b0f71033610980cca3ef195432e83228f5f098401347738f5e17643b988388f4f47dc3d352038d5a0c9a900c65b051947fe127828ea3fb057c0dd51fb82b606ea3d1c5b30f4547e60968326a3ef21f441751f585be0c9a8f9c4f3203947c68f085d8a3df173c107812d0481476e10691daa3db093c32e828e8f0b21743c251d9841a4762425c85d109547ae37686faa3d316c427447d38ee61f4a8f3c86b0fe5479632e828c903f21f440f51e38f3e20c28f0d1771061477e40f887d10d9209641b8824a3bb1dbc41151db8b6a47662128226a3af1fdc41687b6a3ab108c8d351658b6a45928e9c7f310d6211261bc435087e30da8e8c4190e7d473e34586aaa39b1f444328872a39721ec43e87cca3930b7c19151c78c9a19ea8e2c70f20ad1a162fa871a8d071a0c2fa8684a3874014820872b209147063b88876a37f033c34991a6a37b194c38d51bb883646428dcd16f10d946de43f91b5a2ee46c28d9c42308a546c620b873ea35f0f4422951ad879a45aa8d5c0f5044d46a612882530811469e16f83048eeb1dd43ea83a2a30b10bc8c251a5a31a11328d1c7e70f3f21c43cf51a184be467e21382fea33b049c120519b82c208fa3e7c8710f9d466623585aea32f15948cac5130a45464e2898538a3231a5c3a0518f85be109c204421b840a086a8c6d1770fcd462e21481830449462611382230852063a8c3c431085e30ba8c2c35b0745460e3178478a3031ec48bfc8690f751fb63b987eca2fb110c3a9517b82b6009a8bcc20f048145de438886ea2eb1f948b9c87d0f4d45c644187ad906e1eb28b7c87d10f545b61e5916b8842114a8b4c4270601459e43d887d0fc9459610680f90f4710ac11347718ee21e8a112c20d0449458e10284110435458610385bd086608c28afc0b30401) (ReplayFast.packedGroup 6 0x9ea97cc6e10d054bc615a829b20c94b7e2e384fca5a3195c14552c7a58e42042499078a58f129c24d9076a30b418c1519184a50711fc3ff87df24e7143c2e88590a4671b64841522f845606fa8c2cf612116418c8488061230a024a90bc5cf22f1461631e80610f8220048c29081093a11fa8d5c4b30936420a8cec65d091d4626327848ea30b4d2c3939090a16f191c91950a180d24de243ec65b0e3521c603992d090d7016c963486985424a0a432c20d2311217631e927290b718549a8446f88be11ba429c64125f1210603492f0907f1a2c917483da16e428241bc05726b120d602d92fa905b01a498e482b88c24b7a414c069266d209e12292168e8b16fc3a2422d840e08b2119c2070465206e2da91aa84b3091412c425d848a097210ec2050439085e10282168433081410c480f8756461211bc207046d08c61038230845f081c117427f848e09fa13bc24704ed1206230848084f7091c13d4279848e09e23f7c4472339120e23084828f4b1fbc3d24159906e0562404c83710691f8e41b881a8f3720dc3cd477f8fc61dfa26ec82d09b91da64168768900320b4400478d905a1e32062c85b0189201e42d88068fa321943e8478190e21e023b3c8710ecd1e3e43e878e8fab21f43ea435d90a60d723efc85d101d1e0e43587828ebb21a43ae45f3908217ca3eec83f0be51f2e41e85f28b3720ac2cd478f904e166a3c0c8290b35137640484dc87d31f7c1f447678fba0fa21aec7cb06b905663c78158818b1e0406240098ece00223b2c76500111d763ae80088ed31da400452e58c524b929cbc6070d554c6e031931aa72b16cc94d438983ea0e22980c06926014b5623492d4a57f093495f527f88d649fa946c069251948ae157922aa367110c8d9521180ea48423d1c20d0f45059610881648df31cdc37c42e984a20ba2145c24f05150a261278288844308341104223841a088a114c20d045109c6126827084df0934137426b849a09aa136c24d04d90a1e12782868d231ce4348448f88d2123a1b2c25306c9146e235851a84d30934134423d841e08f2121c20f048508ee107823aa727107c39f534b8cb24d2a90cc079243147b603e91eca723018c0348f58a71f1c3c507538d804e180c14545ef835a009a183c5ef0d690c0e18183ef060d4e2e317855aa7131af43725387803a03ea939c29f24e54e1608f814ea707131c234854525a94e062ce84f8a6ff0b04037828d849e195c146537d86ce063a9bdc06f058248023e1c7e30f854d4615a9350a64f0a8c993446f806e11ba9bcc2470c76118414f830f04f61f0c3f18803264212029bbc6530e3149ce123830f0d9e49ca938d2710cd54dd602284cd25b14dce31d92aca43f16ec90f5371a5d219aa9b7c24f0cb60a229b6c5cf09ed4b062da92c0a403093c900481590e220529adc46126b54dae32d9206a6d305742d7427d848e09f2993c2470c7a4c9a97cc24726360c5497c47fb8c761fea9b3c13301194d9631491eaa6c718ec23f53618bde19aa9afc02d03ae023a9aec125004d4d6e2968480a5cf091c97348238a6a166c411886510554d6631e92faa6af185c31b86cf0cd54d5609f808ca61f1bb4317930e90931dfc424866aa6a721243bf53518daa19aa9a2c1ef26894d3e9408088a59b01ec966534d89e216ba9a5c46900f615442474007800e042a3c3c8690f0d214642e8850a6931eec1aa53438c9201a4123830f26850d5e1238356a68f07c49a2c04101754d0e343827b10af1ad43e187e310ad4bf631292fc88f3119c0258478a6830304085533f8a92163a3edc87d0fb60fa2985c64f26154bee123829d25f517862e385e0a67b03e40c552f18a5a4bc299dc5ed08fd4ce63bf87e3100611f6230847ca5e31184150864925e24cde1c99300a66b07c4999c041016d4bd603492f52601479612791e4a663078c05d5213849e484a979c06925e54cbe034809325eb4bd43e1532d8c9a481a995c46708f14bc69788480a61b11fc937c10b0f161ffa3f9c7f310d601a4986435784f60d5c3ddd26f0f754966324806924b14ca632882c5099e4c4a3c8c8690f214c9e1c9827ca5e74bcc9788092a5ef4bdc0474093848e024a34dc6870d354c961bd818ca6471bd438d53218a4e1c7211fc23f25514b363278469098a4b3298fc6030c0a009a98ec461073e4b7c98092f1a5e22002985c62526154856234864d098a485298dc64108fd4c662f6926a907721ac41d85f2a62f093c14653158c9e1304989c6250d014c46001810aa61f0dec380530d8ffa4a3294ac24700b6024e3239294812302440008092a617130433d530983ca482a97ec46725f94c1e324926aa60b047c0a8530389e6054293ad2750fe54bf602792fca603091c324827ca433194490c52ff88ce189497ec4cb08f14a0e12381cf07264a0c04852fb861a09ea97cc80125e209ea97bc77f25eb1f8c401928ca5e71184322852b0901496692c87c2a5e320b43e052ef8ebe1fc2976c653237a4bae30386c28a87150c29fc53f0b5d4ba69278842a5cf0c3c13d52e58d56181c37d52598fc6200c23f455b88d2130c92c45598ab216942ad52e38b2612142c652e18c5e496a8c1c46723054b161cf92c49e7300bc0158f38a5bf19142998480a5bb211c96dc08f0efb20b43be52d983d64b5e03680baa5ab1964038848ea5a7)) (q (ReplayFast.packedGroup 6 0xa3605e81d3817600fc0a741999fae164409b828d02120664037919d05823f547eb813d15d24a0c7e881d31fb12ba609e8ae90a5a4a0c7ec4037806e48e25d4c6ed26ed0666037919d033202ec022803f1e5d06667db806f233a3ecc31d806308fe1ffc3ef82c11e7e04f436c927282133d0c7e78109026e16441468f9b251a200c3e1864900c606649dd8ba883332ba40cc81a9061a09fa084c10927a23f525d4cfd3175206746354fd38342067c5cc4fada2fe09f2084cf430b220a340848c85026e3eb492690749f5b04241468291275d06669dd8a9882130a3409b85911fae01c49dc8fad017a02ec0988029008a00fc02093bb1f36017c7ee8fd3175225040cc810901863cc27e9c05f1fb63f3c0cb819f1e623f4c12389db01864e9a7eec05f11ca3f3c7988fdd27c6030c18a878902154d865538be5033e2d9a83acaa717ca06845ea4fad9fae164414680712772123c31a82911f5a41d47e7805f1fb63f747e9861710b941d683a93b69f730c3413d4fad9f6e3eb47dc8061062a1b3413d87bf22fe214442193610d691d963b2810a851b04dc2c7828ca5e3189492d52d58c7a192484152cf827a4b3a83ac071091e3ebe2fa925a987f1934340428d9fae4e840389189276904de7a1828d03ea4b5483a8137007e16449d58faf015a025461f8fd11f9e0a6c9d74faf83ea4bc47ea8faf1fa23f3c14d93a89f5f07d47d78fd4a7573f540318fd71fb618ec09e86d9274b11fc3ff93518fbe142a98ec425044946ae222823a851b0a347a14c3f8ca20a2c8d584fa851b164483a92d5187e02b49d5828ca4670a6c7e84faf80c63ebc98e8fac851b0a347a14f3f9f6a3ebc3958fb6851b3cfc2c8907525aa01bc61f80ad051a13ea79fc137007e4f6c0f792331e7e3d8428e93511eb948ce96a9075026e16447eb8c3f015a4e949194c85990a3eb29d2cfcf190a4e94845829f27614e96296924d17c948ce9d29232990b01847d98fb7053e4e6a61fcfd709f649ec9dd93e1277a04049ef8c3f19061af42838c84a7b74b5483a859127b94ef69ef8ba8a7530e4c97a52d580e24b548c493bd03ea4ea47e853c586be05929dec07123124ede96a93b6a3571af434150759fae46ac83a539f8dc219ea978c2c500de02e28d5d1ab25e213e42e3858aa3574bc409b803f1fae4f348d552f1826e00fc9de4fb1a5e241c414f905c927b16d411141379fae4f6c7d881370b2207d483a893d273d4e9e9e29238a73f4e04274493d80e24b548c4919d27d23f447ed93eb1f9d0426084893d0ec941d683a92ef9faa124c7e9507580e246247e984a91fb51d963c587649f633f5c83a93db273e4f9a797cf2f1f6e3ecc7d8863b00c600dc9779238a0eb4f6c83a8fd7026e4e7c0a793a68feb1f7c3fa5075a7b64b5483a53eb87260a8c5ea80ad14c54fa67db8faf0e4e3eea83ad3e903de41d29f4cfd91ede14747e9539fa58e01c48c4939f20f212a484553e79fae04dc9e88591029e4f829f2c5c904794f8e03082471ede3cc47cd815500661d860618760a7c329bc9efcfd51fb214b47cd53dba7a64f6a9eecfcf1fa24f741c98f9aa7bb4f741518fdaa7bb4bd47ea53db808a4e0499593d98c5613b29ebcfdb0e563f429ead06f21160a8c83153d3808a4ef603893bca7a301c48c453cf808a4f36312932aa79736ec6de85aea7930edc1e08b8aa777173c11e533ba67649422c8c59127754ece31086dd0cfd461603681c08b234f2403691852312164401f93b31fad4f26036918523121644022800f1fae4b1c0f581c0a78b1d743f85185a30a4eee0368591001e07029d2d083053e41828c2d3a51fae16440078045007e46149d9c1eb01424e9c09bcf43026e3cc29d3ca6f24f629c42b08fd8a74b1644007806d03824d2c0f481eb20eb4e9c83a518580da4e7c9d2934b233a07040f481eb20de461484551d3a3a64f0a9d2d3b3210612a483b539f8966129c83d5233a1063d7c83092330c7a4f1c8bf88430cd64f0c30a907709c642122c8d39f00da4eec03693a523124e7c7eb8291058a0b3482e8f5b20da01849cd849b20de07ac27c85c70b214efe2b3857f15d13d8e9e28f631ebe3d6436c93bf25194f169e2850f101645fc92793c921064a3483253c9a78e41849c89362a78f0184186863d04f54f1691986d920ca192491792cea787185c33553b98caa123a9d2d3a527714ef624785f526554ee69cf806d27724ef49dd53c18c761b6423f93bfa4da143a9decfd723560a447e882c1275d4eee05d81e91fa14ee69a593b79fb63f643928fe0a76b3f6c2598fd8a59f0184186827b259e043283ad06f20ea1c9483853b3893a124c83d539f80da4e7c96c93a723124eae27d864b275619fc3708fe2a757188c7ef539f80da0a449cf93ab058a46249d753b1a7223d849cd9062a75f3d0c7ea8fcf275b018c9cd52fba5f64a329d5d39f00da3f5c9d381eb016e04c49d592839e863f6c7ea80630c761b6494153aba6964ea67ed87271fc1424e36c86d721254e9e7ec872b1fb54e7e9cf93a583d6163a9d1c5a509f14e7e1d4806d1fae4e7c8c493a19fb2126c7ea539f85a246748d5539d81b6009a9cdd28d0c920c3497d53998e9e02fa9bcc5c922f14d662d98429044d4d46995862f1ecd4cde2d98222a35746ac840849d21154c769468649061a0a6c97dc8030f86) (q (ReplayFast.packedGroup 6 0x1d47b45415805e04fc93b93fca82704fc04854118c7a186436c866aa81f01240a94f6580ea3d92a06c04904d9502e1b48258a8131fcc92853e3809a4f8a7eec61f1fb9501e2e69178a80b0afc137540380f24c5aa00c04d0c620df413753ff897e4caa9fec61927214fee3f3844ca7f318ec252802f0c322122347c68f05d14fde30c86370d9e48cc9c853678056015c9b353f5857647929f9c547097e4672424c84901194fc63198051265515062a0853d0b5d3cbe31b8f2ea7df013c8c153ed806249aa9f5c4c12655484e15f9212a5cf190c97353e98fbe1dea9f3c2f101b14f8e164862727c30ddc13753df8c4619ea9eec61f24a14f6e320802b028249aa9ebc62527ab132c34053bd87262f529dbc08d276b4a0413d53b18c9e4ebe2628680a757194434053a780f2484a9d2c65d05154e8636c849d0cd54e7e0f59246a73701ac0a381eb016d4e4601a82f104b54dfe01d937d86d209729b8c4d100860b2c96c535b8a4e120a99dc065072609f2996c63104dd41f683e8844a64f109c8d352d58c9e1a02967c0f109d54ab60d78164a50701b40f480baa4e701bc909526f8c4e09b2936c44322d948ce90488450cd548be312855aa42f16443d8520f95d219aa903c061061a18f41ab51d38d8a19ea850c64b273d4246319826ea11b065c3ae4a6f94de27f40cf8a24a113108c22983f70609421e319826ca10b010c13450838b9613f2840d209075e097283fc5cb0aa541f6904825ca0f301c426480b8a0ef173c22e507587262f5a837c18320db10a4834c5b50449418601e861920bf19ac42291e724a13f7601e937d04b93ece31e8fb29e873d0c8f64fd58c7a0a9413d4fd38c9201a418792fa9fa31a9c3724fb7a54613a27dac63b093a4e927b4c31d0cae47fa7b2c31d25a13d0e09681be8d1b474c01b42fb80ce4d6a084c1091e85032617d868d01913d662eb878110612ea6285880d1016479c927933a93ff018c98d831124dd04360b280268213043403781091fae27fc7ac82c12426018c2488fdb17523f640fa813d1fa64f027acc9ff08f604340848fd11eca13447ec87291eb13d967e88fdb0e4e3f849b58fde9ec716a427c4f6186221ad2642c47b09f527fe0868109190a3d844ff8f6326fe13ea7b1d06d0e4e42249b590869ebb1a3c064c0c905d132166428f5d1fa93d867b0908309a242027b0c4c70992422a4ffc9ff02112ea65d48fda9ebf3d9c01b4f5d821213247ed4c85821a19845d4d3d70e4a4dec7f04853888a116209bc57f0ace2bc2086cf431f9e3f5c09e8853026e04242488ba900c64a3440187c30c920c3413f87ff0f1604347cd839f20bd2ea6084849110a64eb414f8fda821b48bc08648539f9e04247ee810910a63da24ffc4c71fb1214e7eb81090922157c7af84d3249a3edc7ed422b888a485a09bcfcf1fae04f40848491026e07d411584c91faa3d747ec428d8c96188436e867c845704dc0f4810904563d84642422b826e07d47ec8fd7027a0424057822b1eca3d7c83d829f1ec504de084822b092204dc26884c9246627fa09bc06109223ec49cd8fb100c23f5c09e80af09223d8c5d48853026e11b426392d520da420c1468fb8826f04dc7da4f5d9fae15c47ae505f9fc24cb47ef4fdd89923f527e9c5d10b1932160318491251a200c3e18fd903ea32147ed4f699fb2131c7ea4137a1164f548378393026d3d9e3fa850a97532ea42638fdc97534204261907890a712440f581e92116418c9ea906f0c7a0184393908f21222ea48468853062a1b34840827b098645fc83f90789ecb04242af846d09a63f6c3928fe1241e3f7a7b1c56514693d8623d8fdb0e4a3d667ac84fa9ebf042426190830e4a3d8c8444f5da51a49b42844f5b87de089a7accfe117523f7a79fc44308ad32167e893271f3508ae0848491052208ac26884c90ce20b34642905d20c61ca48338f3f20d132164ff8f5b1ec21ca47b392071ed127fe03089ff273642024ffd3ad20da1ca48438f3f20f908ae7ed81090522124411589ff1eb201946428f5f105a1c747b44c858922131c2618f611eba1c9430b8f691ece21745d48f6493ff3f5c084822b016602c4148849100be32147e99061027a1b6431d847f0ffe493c3ef88430a1e4f0c82f84cd276214b42bf89fe9fa7042414884911fae18f47e993c70db21f048bf880110864a349e190811fbb133483b4fd389221c9483e93c70f8220049468f63a10e3cfe5d484fa990b124426384c320ea0a4431e8fd30c7a0a4479f422b82120a442488fd71fba08ac7ac8f5f0c7a1b649c88c851ec213347ae92ad278532163928f691ece2ea48508f6484573f5c0848fdd016602c41488491190a08ac830813d0db2018c31d847f1ec6493c42193c320be13349d8857f0ace27fa83fc843278508ae7eb80b30c7a0a440df822b259d41f6030939b21113f761488491098e130c83a8fdd1ec21c947b4920f1ecd41d6831872520d2483c8334fdd8c7a3edc7e9cfb320f13ede31e8f3f8e4a3cfc7d9c6170db219ac421917f278d3cfe83f920f20f93cbe23f86cd26e12ba64218591a49e4a32146c7c122fe2004421928d20ee4f0c39386d3211242149b29086833316c427341378e4e424431e827d22fe423c42186ed27864ddc366908c82133d0c084806f026e0664162828c8333042403781370332) (ReplayFast.packedGroup 6 0x4f0c67b8cf30c7218f43458cfb19ae1bb494255418422084c67195410c7601746918cdf006254f6a9e93c2aaaf00acaab554199a6338c9fcc05d27f14dae046805d1b114d962d484f693ff030c09a89fea64b13cc0a6530d80c64c328fdc2ab27f932ee2a2936a80a7547c201821107e2084c0298cbb1916328c3158d2305fe325c15593f7196e1a2c66186df0d553736108820f2826071c0e8954099770adca8f821104261c9465d8d2323f64d9467b8dcd282a4fdc02d80571d1637d47b48d24a3f70adc67d8dd1282a4fdc02e80571d1e39542798d28997f0244a09814519cd32ee71993651c6d014ea8f872500a632ec9b28cbe80a71cac029877923ce00c46b8c61724a1079602e848080a70adc018846d0a3a36040f2813f282602340e3805300b608346fa93251a69014e0f2813f011a0174a0981d1038e0844109824f23f60aec6b88d3d00a655d26b8c20d041e35c20f2c20d199233dc1bd818d038e07940478059199947ee106820f027e504c04681c703a20174abc8d71a3f606341bd8d70aaf3479469e557784220834026818aaaeb11a401355738d164a12ab8c211041a062aab7c211041e151c0de556d84ca0bfa95ac2110426183495a556b89224caaab3c05d055a559aab4c2a12acf076c047531f8422084c98f55658b52558e325864f09ed5586310955f8dba19eaaaec7c11002120aaadc62509964eaaaacc7b30111555e15b951aaaab01640e48088aaa7030c09a80d89ecf3d9c9285551896e13cc723554fa4a249d4046554da4121f1aaa5d54b00a2011464b554b9946010c6db5549828a04fc6735547a596356aaa2ce2f0956399a002c0050111550e108820f038e0724aa0c1bb1aa154fe0278d32aa7b4d4c046553b8b7a53e2a9cc311026a0d52a9bc651051554d6187864300b60d543dd827aaa6712dc7114d219a420c441868df09a4316a42d185ad1a160c3c69055319bb60c34687552f88d213e2a94c211042654a23afc4910ebd54b6058867909ad54ae940808caa5309b412685fb004d549e219844caa4b54842679523aa460a4c1548c9aaa4736bc14e8c96aa435484155829f1b5d54866e182931bd5547e2d184ecaa3b02c4169551b8c7649aaa8cc211042625944b18026aa2f067c11755158d3a1a8c3085513a34a1d02a88c251049e0c82a87c47309b554360db81b9004d542e2c98558a9cb0df4a72550988ce139aa83c5bb293a486c2eb55058c0217d438055038b9a06cc11e55018b9a06cc22e54ffa9e6478c2eb54fda9e6478c2ec54fb81ea08a2a7cc2330f4f1e9c2eb54f7a2de45cc22094c504661ab407e84fea9eb172c27f54f38836034c10e54f181fa053aa77c09702a153b62a084f8a9d7060c1c254e98b3a52aa8e6d1cd06dd539e0568152a9cb18c413843298b96123427f432586520fdc19254c38852530aa71c3bf076a3122a70c5852541537e3138270a9bb1d24a2483bf0e61536e38694a890432084a6cd1772725535e2d9918aa9ab03bc11154d38e9e17a2a68c6ad04e6110c19154cf8a2e0592a66c443235d532e24684f888af10841e68456a99301d414354c7a3ca13ea3eec7dd10e5531622085c30e95530e0c18220a98318b413654bf888646b2975c60125d51f86387835b0fc21d22a5ec6f30a3547ee03c91faa977218c9c954b98e6251243a442378e9a45c411b54b781fa480aa5ac079050d09ae316826aa96716cc7ff54b18d621d1aa57c5710ba552b607791daa9571af408f84fca953144c2b28538a1bf1bfc86f47dd902e148a3b4c7690fb91a7e352869f0c21529e0508152a8ff16fca3f54a58e1a528e21a8748a94321e49c9549f904a14e2a4ec5bb287d51f621580ed044205ec0c08095015a4a64a3e487b8a261594386852310f61d22a1bc5c108821c34a1b9392a93716c42f1549781d2525aa4cc6b10e95525e06e8026a92b044c06654938ea617a2a48c4e9103b18ac99547d38fa62072a47c35b28f552362e1943ea86b1cc4a1a873ea91703c40a947a38b661e8c112804701c205ec013547b883251eaa44c6570511521e387874928921cbaa42d16f0e95520e35e8322a9031e9440e48678fda219aa3fc70d0e9151f60768221060a0bfc0c0862d04dd51ee1b687d128f321cc39f54778d261d02a3ac423288951ce0b38224a8e31c3c635546f8b3e48c2a36c585246151ae03a8026a8bf16cca2f546990ee20242e95467a87e21fc8bb873aa8cb0ee4387943f0af2512aa31c6a701e20c12a30c37b0dfd517e3a78ffea877111ca1d545d8ace176aa2dc4410e9251668b88232a8af05b410d545590fe514e8bb91d0a8a31ab461a80fd23e9513e1fb8300a89b46e439f544b8e6251263b78880a88f205c28f544588861162a21c5b32639510638b8748a87f10ec3878748a87b0d6c3ed421782ee085aa1dc11b26f150e61e880bea86f46e43a454358ede21ca0eed42f03b920964128882a86721cc3b78734a86303b4113542f8f3e1e5aa16c04d04d13b862d991d89d6b16cc1134eb19f7a3ad403480671d613ad67de8ee100ca3ad27dec05900b601747de542b80b6128c324808f24d21202a14c61f27214f4626493d0a84f015c09c8088a84b07549bf87b3012145ee039917aa847051404854218c9209eaa0fd391027e49daa0ec5ed04f5506e3be8090a83309c407c818ca82f)))) (q (q (ReplayFast.packedGroup 6 0xbacaa4805303fa322c183805d00b601646ef8dbb1abe0afca949219009a381469e82b303aa0242183c2f10056552402981fd19160234045829d05660c1c6ef8dbb1c0a48649f18d5f039234f2183c34305660a74178954900a607f4645951f0422084c285880b249e11fc320924b1a4636bc6e483071b65322e6768cb11cc2391caa482110b46084c64595811b85322e02e849f00560aa4600d319283d07f602981fd1b292136255958f1e7107f6a8f8fad03f90c1e161828c846b08d471384ab1cb908d625784b51c4507f62d181fd09d1080e2e1945a83fb547c3108213042211a4183824f004e100c1f885a907fe348c260804f05fe13f442695491916327c65394e506fe080c9a581fd046a30041788fd71b7e37346e4877b19231b449a8420387e20ffc1bf919d0b5216b42ab8195040647b2600c20d1642300455a816d1a86076c69b423587e20ffc1bf8cd31992336c0ea8369159d080e10780fd0406083408f8a251426290c52d8a63082e0d6c22085c3192208d2653c2c323c930fe61f8556993f084c1088469049e009c02784c11a46197464f82c327a9327e10780fd0cba080c1f8820d07fe0dfc8ff811f144a284c5218a5b14c6105c1ad84410b8608cc648c7a90ece0bb41778cd29917547c18383f10806084c1088d2305fe2134aa484c1233a149c234824f004e013c014865d1916339c6698cc9096a0aa46759215259a33ec666805902aa0724aaa877719ee1e4496981ab05860e5c66d4c8b8b5213f4109821108d2093c013804f1a4600a41f883ff19163f5c6a082f1192248641bf8e0906d228f408f91ec99230aa46b195550ef24824a05931505863822645c4b523da1304109821108d2093c013804f1a46188432e811f1922372417891d3191532462608213042211a41278027009e348c310865d0da2322c1788dd50dc619ea645c621148e1b8c6458a2b05524f546df4c8b87e20fe41ff82c306fe115451f8a3d14820eac70e484d84260844234824f004e013c691846d191632ac65b954b0da20bc498a8c9107e20ffc1618c9f06fe0da460386e319850c1e1088213194e322c6558c9b028635b4aa08cb7061e190c368924b1a46325c01a82f106aa1f1c3e29209109a0c1c12d5541ab2a492a7d6c5a3264a13a26b6c2110b46084c6b64ca78422168c1098ca71adb5604a914ca78b4613a46538d6d19ae016caa482110426348caca8f6919e639d6046928125cd329e6b68cd719ce55246538211042612ac25a8cdf19d6348caca92fd259a3da46798cc9199a07249a74d6daa92329c1088213005656349258d231ada378c6d784b505e2379c97e92cd1a6a3554aaa87791bea482412c83670dfd35b6aa4958d194e492caca802b00b6550473384b51cea564c90a92cd01123a3c6b687770c8e0e7c7d65595994e4c94a8f55939cea4bf49668d49039235b2aa0c403042616a41fc820f0d5a0c8caa084fcab23378c2558ddaa69f016c9a792e6ab1b168cac684e8ab1f475c9ee558daa92329c327951f080608441f882131a46130417f93252b1a016cac7558d8426084469186212b1a563e6f18df11b5e1b441788c1d0dc637f2ac6c02b011a1dec3ef877722fe4b9c33d86c50a16399a992c6dd2615329e029840304220fc41098ced196239846f5813f053a563473f8ca71c52348c17f8dc305a60bc49928a2a994f563473f805b053a04fc01584ab011a1de43bb91e722fe49442f68835194d563602d829d027e00ac10882130da20c3c97387bf0f821f243be8355011a0bc42558dc31a4638a2ac5c14914595626108820d009a0ddc0f981889c230acc708558799ae37c46ef89ff1a1555fe015803119bd4ff632893fcaaf30fc41fc8452aaeb16a427f4a5594aa54e4520833114d954e6196833b148d295651d8a55068e2932a99c64124d5539615482b31b654ff6161867ca46f48dc06c5181a3024b9a846d18104f53da6017802b19a53ce61549428994f13cc68d4c8f809a539244fc3210d85014e7b480530422084c6518d23113e322c64b8cab05e200d415593fd093a1ed4653878509e6554c647489f87e2100c109821100a6328c69182ff1ed2124410784b9056e12dc25295491cba339c79c8fd71c7e091417893fd09e64ee43d887b7029a344c2a3877d113e286c06180571ac64234a134f6980a608441098f691a46328e65184b12a65328e65584a919453da60298213041e3da46458cb7192e32ac36782f105564ff40a187b50f9254e41aa8c8f061255060a9812e9ed3084410984b9056e12c425b84a52a92388c72e8ce71e72399c7eb8e3f08ce1b3c17893fd0f6a1edc3e4877d06aa0c3c6f1824f27e6009c6b1804f2aaa350265fce7526ae389a029cc93056e014ca8f95491ed233ac67386d92a8255d4669802f197e4d443bd4f698b46084c10895811ed1555eab78d5a9ed3324caa480532aae3da46bc95792afd561618e8dae9ed30adc2d485a30b5a4f2ca0a93f700b6015c7268ddf1ed23442ac1c2110b46084cac0cd2309d155fe15b941527ee015c73a84f31a2d55f6068875caaf70de437f5579856e4ff4a0a93f70f6e015c02c877d2826071cab78d6d09e633fa65fccbf011a071c02c9578aaeb0adcaa084690422084c126862d1a46009c66f8029009a3324aba8cbf2aaa071cabcd56f199955d63be884726ae) (q (ReplayFast.packedGroup 6 0x49bc31086a70cf930fe0248c3e860f0c1c14895230ca2326c3c68cc299370c1ca918291055219446ea878d8c421e32003c0070355325e64d8c97196135b61838c9299a735e41588d949937326c6f582971b85326e15282b11b5d325e64d8299192d322e6e68e60987f18b417e826c860f334c6be806f187e0a440298c8b060d334e61f829b1b0130fe1488cd303ea560461f9201247607d42d481e90b5a48042ab93d11ad930fe66981e903ea0a442d485ad1b66516c31084c9187e4f426d9cdb328b5560e0a38052ab030a44035806f00e2516c2d4958099a70a442d48cd32b1e01ac037807100da355414f9582ab1f334c108820f03763532645c2fd1915560e6b49581851a13fa6e6cdcd1c8d334e6699525801600fc0294fad8422084c7d64cd3ab1a334aa90c06b1ec5334e6699583032a0a442d485ad017602d402981472a4a548426484d10aaa55c4ac082930211549610885a90426093c0684cd3ab060a44ac680bb19a6093ca92558d8b524912ac1c2910b5218b413682fd248a014aac0cde71bb6147469a556580564d9c0619551820e1ddaaa6c2c92761552e14e830d039e0e4ca13928104ed1fce3f993dcaa930844109824f00fa009aaa0c61f007a49de93b825aa11b423412d553f841a168c10980fb0096139a600c2b9039e02423aec297011917c610882131801041e123878722fe09ec13b81070be2068c3ae553d8b8608caa98c49f2aa154be30a82a50cd5547e651953d1c45539673392e71bc54e9620f87409acb01f49d2456b8ad6067c6b253c1893a4f02a2dcd95053e35f2a14c29d056e37aa9eac6df1b554d262d484fca6330c3451653078b8652348b89224a57b47ecaa68354a56f4d4c42d527d893e4f6a920c30f26924b9a420c4a3108148ce0e8852d2855474e0298ccf026a04fc681806b1925381601e861f1c0a50a270ed1d31c3a125c2568e42a3a7387c71484a11c4d387670e8e469f5b17ec2fe80269c3b12547384e05a3ae49426e8d1fb0c3248ca69bc49d0952387a068d52f004d014e2d1805301a2093c70e4d2d88d213da645c0432a511e36371867c860f35e41538d8081a3014ca8f840307e20fe4109820f2b060bfc0688c8b060e0c8c9b2812f0f1a0a44a9086212aca1324340478d82621e346e88cce8f1b3814a8c430781a2547c0298d8d2b060fc420182ff060e34dc3c64c8b81a20c1c1f884032b060bfc6c680532a3e322c69b87f699171e343fbcd7d061e36723c6c5a90b4616b42798ce32796391c17891fb0db21edc3fb80371c3e396466986df12f5034620195831b1a014ca8f83f90642322c0688d210f1a36ec01a82f11e7247ec3da87b70f0a1fdc69680372a6134b6aa98045263e4af436f8d2c9e73346c1868dea9b7736bc1868d068f1b16a436e924b261613e2068cd8d1916050c1fc840306420c1c1f8958305fe547c10685a91e72258c47f82f101a236ec6d78d0700c2492c27e810b0f1a1f049928daf2a424f1c6e14f3980a6168c70eccd309d1381651d80a31765334e108821308ce01140134c8b860e014c10885a30426338c2348c8b004e01142744c8b9b1a0fe4201832119ae331c09e830d029e228a183cc8b08f60fc4201958305fe3634029951f0b46334c9b28d37060e13a26e6c4931c510c1ea9081430422084c02280271b9a38146bc82f1060e02c444e4e0592e237461788d789b9b124440e4d37aa3e014c31095650dba49f49254cd388f616a466b8cd3249634dc67684cf193e13da69bc293093a32de57494109917168c23384e8980309340218026929f100c1fc8213041e04bc2798322860f0844109894d129e009a0fec47b26c9014e1838cab03fa38fc02e8cb72a92339c0298c8b0b5213dc27c8dcd1a7a378c7b28d37052230047eb4dcd83fa014c645951f0922327a6a8cddb1a7b0a749834cb78422084c7b48d232afd0c1e10885a304260c1c65b9581192d34de15f8f6499bf047c0a64cb783fa16a427b83f10806095417f951f00a607f464586210d161b743554c9f8c4232da183d51f00a607f46458621060e124424f8c9f1c9a32de36e9240993f16a495b4307aa92547c02981fd191618841088213060e338c02e8cb705220a741548cd719a6348c64f957f19be1b145d44cb780ba08441098cb719a6348cabf8cdf19d702343bc91e72632494265bc05d2a3e1884017808d0ef21ddc3bd91e7249e1f7c9ee8cdf1a8633cc36e8cb7251a335a183c5a309d20c1c675846707e2100c12a82ff2a9208441098d37004e054c44e4d3787e2100c12a82ff055200acaa481fd041a013c2398b211a6e34f40b7817701221ecc12c4d37855200ac02e8c0099d70c1c015954900a607f4645951f080608441f885a90b4616b4109958305fe4f2c02e8d3705220acca9194e519d6093c90c9201100635442ae8dd10efe14cc04589772a86009ca9f924a9a6f017401595490c424f6c0468dc90eee1b749278d369b670a442d48d6d851a13da64fc6510cf90c1e02981fd19160bc41838777249e327cac18cea9a871b442854ceb8b52168c2d693cb1b66017467582c3243248046a8882b1ba1327e1838777249e0bc4a8f805303fa322c31082b3193e4f6cac18dc90dba34de9258cb719d74a346d74cb788ce192c1088213049e009c239867a993f0bc410885a3042656046dd430785e2) (ReplayFast.packedGroup 6 0x12440148307046a4624293864f242a4b3471b8d5b00b255540aa87771c661e4496981ab05860e5c700410780fe3664083876b09c6328c6ca48bd838e0724aab4837849a0124013476b9b2a041c6cc88bd0ed600c4663476b917a1dac0838cbb106e34442348cb0906f041c3b588bd197611a441b8cb1aa92012c71148378ed622f465d8837060e08441098cb11a463f5c7338de30c32333a658cddb197e016c6878139011a34846584837860e015403e8836997722f43b583071976339c02a883780ee20dc6f14ce7997622f43b58ce71a23378c02d830709e620de68981392a5620da673ccbb0c2e11b445e876b060e32fc6908ce700ae32c4676c139011932c63bb877d22fe211c7ea8cb099cf342c7338ccf80b6217265fc07f129e399c09886370d9e378c02d951e997722f43b581071976339c1838d99197e333c4224ce789e6336e09c8d1299770c1c3b58107117a366465d8779199f479c66d4cbb88d2552402380490c2e34bc0468cbb09e632fe9ab8e669977015c68948bd8ed6041c1838ccf117a012c023804919ce051436c8ced09e6344430b8d2f26ae4f0c6a486391d1e4d5c28e8e8b197632fa697c00b041e211442392090efa02340488059038e34d49658d2e9a6b33ecaa14d11841e36dc69c86191c5e18dc33588470efa0244aaa81c72a8d33b636c804b028a012423483071b3234446db8d0f0c32015c046877d108e19ac31c86371c6638dc6768e2e9a2305141839239041e1fe43bf808d0122015c02c81c7259633fa67dc17104b933b634586ed0c524a12673c145020e22f4023800b199e1dac1838ce7011a024402d8059038e34d46aa956f03ae379a673c107117a012402580110ed60c1c3be884719ce33b43be884708d20c1c6cc8ddb19621b643458655278637d431c86291bf21bb43084ced860e1df4423941099cf36dc6d786170db218f433548bd999e1dac2348107060e366410882132a92138c0a28ce719da02343bc877723ce45fc91c8db71bb6093441b802700ee22f2676c2110426015402d8027049a36ba673c107199e05143b584692a920c1c6738d9909c60c1c3bc877d23ce211c91c94111bb5339e0468cd780b635f2667c76b08d2041c03f8d99005200c4017802d2a92138c6db8d390c5a30fc17e827106ee0b5a3b5c1071b324d943b58ccd8062138c6c2476b860e36641068213199e335c666813101f6336c17582fd0ff21dac7eb4ccd99ae333471f4cdb9ae2331a66bc307028a335c3bc936a99af479c66b92391b09335e2718d98999f3664183800b009601240758ccf23ce35c470f8cc71b6e051436c93f8999f333c3fe93631b11333e109820f00ba016c02b8ddf1a220c74097476b8ed6209a666c3072a35331e2718e22917b138c6874107860e014c0838cc700ea22f46a28ccd19ae377c6f893db1bc533361838053198e01d445e81071a8a333c039805523a618f4673957f005600b46718ccd19f633244348cdb261e33da673c05300aa474c183808d0eee45fc7ea830f060e18f48e9926b1c99333e029805523a633b46f58e7f005639d245ec053198e01d408391d31b6622f47238ced1bd600ac69e48bd820e331c6d9805300aa002c8e98307117a1f043be808d012200ac01681c72ae2332245ec307020e331c6d9805300aa474c45e863b24d611fc01587ff19ce1f7c36c850a917b0c1c0838cc71ad236cc45e8d9900a601cc03a8ddf1abe4b1472a86531ada396245ec05300e601d402a8309022e22f47238ddf199e3f5245ec05300aa474c23088bd19da37ac0158649276d22f6029805523a601fc1068dcd199e3f5466b8d55282a1b640158daf147222f450b8a73011a0b5c26c87770ef656243e48d3506aa0554abe4ccf80a601548e987c10efa333c0464dcd99ce378c015952b1fa936cea988e61094a38fa67dcced199a335c67d84a5105935a66b48ccf8056333a6b4d1d300a6041c66380751b321b7c72c8db31ad234f46f54db38c7612948e9830724d5360632488349adb1a2c36f86c29a8b35142528d69893e39826a2ce47096e38fa68dcd0726363722663cf63020f474c029807f060e366420183f900fa01dc190810725120b4c0a69349145a4f545158331147132c66f58df126ae376a083c07f00a601f465882d700ee01ec02a800b23a6331c0838d1b096e344a083c49100fe0c1c6cc8107103a328a083cced1ad237ac79c8e610056030c25a81071ce21ddcac495551a89331e03b807b00fa01541838cc719da35a468d8deb1e725592663c0770b52331c27e4d299a26358c6738de31ada00ac061830d2aa1331e00c8d990d1618b400d86550c2201dc03d807d00aa0c1c6c08d0b19fe331c015808d0eee45fc9628d290dda34926c0c07d060e35b43bb917f278e35f26b6d367199d334e8f887409963014c03b807d23a601fc1838cb11e72334c03b8489029a28ca669c4b71987378c1868d1299630fe40298077080601f419091d300fe562a183cd9905220c1c6b6942919a630fc029807d05220c1c6b68cd3187e014ca1480751ada16a427f868b060e0a441ff85ad285232c415b82a91c8e346c6e1805d027218b461f805319da006c005802b01864a14137826d06f20bac37c936f0612042c3c487832aa532c615b8e10860f16a4ab183069937178c3a84307860e0a4461f80530016))) (q (ReplayFast.packedGroup 6 0x51c27e8c9f1b29238e02995250cc233dc0a38d851b1a083c4ad80ad095224fc4d988e31a0f06746a6495b87f2100c190895b12a212a46614cf7816e02e40fa82d099d7020433d4ca380aa324c6518d992a4a548402984e319d6338c02983071b3216a427b84f9023e1af466b8cc899d7083c2d4821309f2560c0974ce39a6e38fc24b8e229947328c6ca4cdb8b52560c68984f699af083410982fd01f5333670f8ddb275a343a664c20d042603ec17582110b52168c2d6820f1992009c666861719624f2c7eb863b27421b6442188c3106a4aa42c8958509ed33362d4820f1c3e388c6db863b0db2186433588c3108621a42c892a91bb60c7427b4cc9841e093c7b192a9061232fc30c8cb1198f387c6538dda997f16a42d185ad279636bc653c069194d32c601e8cbe9947015465184d11925328e6cc8c9f26c921a6711813d1a1d20d67eb813d1a0d1fce02a8c92846b00f430f825a820f16a403584fe8103083410986a701f501566cc810700aa124464f9365020e36642d4808100a601dc66384fc83fb01dc4a7408180aa3664271846901025524083840304220fe410981fd00ee13ccac882352a8a009c191830f242a26043878da683fb01542488d99020e193c310955f2691015602a81fd1b1101563f98081060e3664234954909c60154434894f0262335c6c284692a92084c1088027049a328c018808d0eee45fc97384f3106921a623480812a9221a402d80571a1521a61fc846901025524201832119b6084c1088055004e093495a87f31b32138c1838cb110d2343c6ed8db7061a00bc4c6808d090a1ddc8bf93771f72191c71b4869849a36642718469010255241838031011a1de43bb91e722fe328c9ee92511b76507202ac7f3020e3664271846901025524183805500f601dc66d8cc71a4232c461f82fd059221a4018808d0ef21ddc8f3917f24a233242f68d1104f637f2434cd5b1bb638bc700864310d1332601892510bda09ec6fa4cc78c9e188436e84890cf532c666d88351962388ca7280312a5520d66e488351c5d32c63688ca325ce4d443df4ca39b5e376c41ac02f19611fce0fe8081060e014c8e987f300aa006c71f954900f601dc69447f3a496014c00d91d301023664083807f08060fe441a87f32a9201dc190814d149e4c9469047f380a601548e981fd020e0c1c6cc8ce3193e00ac046877b0fbe1fca41ad24b00a601548e981fd020e0c1c6cc84c119c600ac046877b0fbe1fcc3258ca31cb11fce6a18e4c83fb0204108820d03fa00ac01687f31ed233240c8837d19ed1fce6cc8ccd03fb07f441a847b1b32041c31083070b521a2c36e86ab09c60bac17e80f119d613e46898d1b028a378c3f98cc69a370174aa08d509a27084c107831d00ea04ba66dc14519b533ae02e8fd71b6e05146754cf380364a3a41ac47b1b32041c0298cf30d161b74325883499e7017418391d3011a1ddc927917f1b32041c3108d131a5e194493585ed0c8233cca0f8d1b057e19f43718e929a5f11ecac38d212841344e02e91d3011a1ddc8bf805300ea36749738d7c99cf0a0419048358b5220d43614cbfa4a2475c12d4ca38b5235b441ac12b09f11fde65f81d525b61eda040c08126ca041c3fb8651010236642d48ca3063a13e23fbc7f70102002c0298049009600a41838ddb1b5e377c02e849919ce378a3fbc05b010200a46cc8107060e1fdc9b2864b19460c2441a8ca71caa38fc3238145276d329e32492fa906b366404081070fee4d9432580110c42004c345861100521bb441a81451b1920d669e8e508fef002c029804b0fee12642558e3e8fef387c24f8e228103002c029804b020e366420183f90c9e02041398835242a4b34262956106461fdc6c684ab1b091fde13987f71b4e35341cf8c2e906b016c3278049008e012c01480110016004c6cc8621060e08d441a8ca71a663504673c145196302343bc91e727b9329e025823500b600a41838ca70ef21ddc8f3917f25ce494402483071b3217b430f827b1b920c246514ca7811a4d7c0a28e5c99471a2c624c6dd0d8522f607b86aa906b08d402d83071b3234e47118e27117a05149af934f0eee38bc719917f0d1618443768e370c8e20d42798d0e810335f404081070016014c02480470096033c6cc8c49194e05146514ca79b32041c0058053019e011c02480811afa312402583071962329c67381d701221de49048d130a3a3802689c00b00a6012c02480291a2614746db4d13860e366465f940b05d638cc71d8d118dc64b92673ce271b7e3834667c61f284932fe30f937e997732ec4fb816f141932ee0bb817113dd32c60058053008e34c2651ce231a82147472e4c498c9e002c31083f10b520ffc90a92cd098a558465184fd06fe03f48f6811f196205146a08fd71cda358c7048369072e3122658c20f041a284c5128a5b0b86110420b82330ed71ea43cf821c8103041c00580530092011c025876b01025644083800b00a60124023804b005236643108307095608d46a08fd7259a328c30f8d631c1255543d9937e810312ac6cc8621060e378c6a08081010a12ac24891890a4e08d47eb9215259a187c7368d6302aa328c704937f072e1ec43c881aa99470b0c9d8476b8016014c023804b1a72376c45e876b028a388a45ec1d7117a389a3b5c00b00a6012c0238d39020e) (q (ReplayFast.packedGroup 6 0x4d9637d8382a6bf05fc0c38026a6a31bec1c24e278cf2389a56ec3c7076a2b729a7c3b517b14d2631886faa67b0f141e38aaaa64b543422e531f86720d44622530f808e4cf297dcaef03522a7296dc121004d4b4e0be8026a58311748cd81c0a57f2b74638819f17394ad61c08383009a09b23cdc79b0fd54a3e60783b315714a261af8026a4e3109c8c791a906c21842925d4f324771e94a505215883a53cc8e08740a40f05fc013520186960d145de51d786463f5419345a38b4654fc27651d3886610bc5ce519d86720d145fc5193809249ba843c04925753d8e2188f629fbb01d49004fd580ea4c5a7dccc3b1f670cd45f04f69a4524aa48d04f63885e30ca79cc0c723413cbe1b084089d27119c23484d29d1f0404119422d835208b238fc5f90bea1c7a745c84b0f6939562138e549cff0d2c19c8bc88de71bcc3084e758df64162738c06f050d399e3f38e5da2ee256a174c0cb05d139661a88345184539561808e5186e21022726c42706720d447238c4504be387a723c34b06a22fba721c7ed089938fe21580f906090fb612f83ed06fd38ee0d485c1046138de213825f07da0e1a719d1bb238253ca717c6b70d721842714c4290449389e0598e2384be0b6270fc2df0601387624285589c231414a044e0d808e5062704c43b290d3806666947c9bfb124c9b941e5892e07926fcc29d269d37c602d954a9bd704f49e04de78c7a54ba6f1c4132a25377e02d95689bb7128cab34dd5855650526e6c5bb28cd372624e8f2e9b870a7c9034dbf8c764e826ddc2bf274d1a36254868c9b6f12a47d94db3801a4b026d7c43f2931293e2dc8a4e99c70ce4a9c4c8b99c6322a426c02f109936762e095169b2300b4aaa4d89882e515a6c2c039281535f615593f69adb0ac49fc4d69806a4f72105c57b277d08260308fb882b308240ac40c5841603121aec24b06b9137623184dc9a2f170c68b4d0b8876342a6b1c41f0439357e2d884ec9ab700f49ee4d558ca635b26a8c0692841352621594309a8b013c9ff4d438c4e50126a0c07b27e534e614f93c69057019c4154d37888a4de269ac6cb0c820c4434386b49037083440d47ef841e1fba121c5cf048509c631682709a670144843407d80fa4672698c051257d34a6220917322de34a2697c4452a0134a62e18d1704621c1c0ca85569a43170c436917322de08cc68dc3112989345e22087489a2705bc687c41f0435342e2df94409a07170c8b9916f19ff08c41cb87488487111c096824299d719642a5848e99b716ec2eb4cd7a7b213a23d1c42b0f45333607694c2999316e42eb439ba2de1d2c3a3859707361f6a663c3eb0601330e2e0819f046132fe2de85d9243e20bc356917323ea03f41194cb18b92328e3a785e6993f173c537c11d22f129462eb921b0e91293e2b0919287db0ff41f6825f060126ce1918327018e51aa4adc4130e7d21a643484fc929f013c40e493f8b6a089a452d3f109d5226e3b9823290d34aa403b84f684e3012417e8270906f137c2d743a78c5255ca0f2c0310c7615e40478777249e15940f243a5874e0f8c1d2483580b63f523f9d2091fb917c631293ea8ad701b40ad81e303810c1e1088213106d041e2a2871c810349c413d405580aa020464940d187a20b3a040c08101a201acac140d19b3217c4068810700e23d8a083d525042216a42d1821300a6138c2f1810708d2552401384fd1b1a36141fc8403064212a42538e711a2e379c36e830d132614044cc41079b0a364424a8d8881a30204a9285f1060e08442d48213020e15ac0688d0307f2093ca88898d061a35f22b5d525042216a410980b101a20fe4127951112a235f41868d02820f100c2d483f90b5a083c038809900de01b404b8095064215545e29361149d0206a9283071b3208441068213020e12442b5805301f6335c27182eb0102093c0138469127e336c16287f311350206a928213041a15ac02980fb05d636642718cd7020e1244183820f01024aa44a78309197e238c66340818ad6014ca928d9919ae041c24884e30426083407d82eb060e100c10883f906421fcc0408dbb114622940134081860e041c2488d992a4a15ac0298cd709c6084c10680fb05d61fcc040821112b6238c23484c91c52388c01386d9117d1fce43488e3106915ae08384912a4a17c41838d990b5216b4038806f013e0274035806d0aaa15ac8e98cd709c6256c084456b87f2100c190820f145a27cc50c8a35033e293a083c3070be21fcc02991d307f201bc201806b064215ac08380710b5216b40368555041e3ce44d98a4f1466026c5374a4f9aaa0c3467f49b3998612742598e428ad701c42d485ad00da15541078a4f145a294450e809b0ad627d2083c7f300a6366464f8071020d1fcea9285f11b3216a42d68cd709c61fcc98f807100de01ac03685550212256c70e864b2ae9256e109820d01f60bac18388e319991fce6cc95250426083407d86a909c6335c3f9958d256a02e405b893f08d2552416883cf0dfa368249fcd990426083407d82eb19ae02042f883071c3a33246e18e2911c7187c65847f3aa4a3664109820d01f61aa467545f19b32328c23487f32a4a01c426395491f5a4c7c02985f111c6020433d8cf691c70c1c3f98ca300e2131c23495252a92084c10880270be2014c6cc84e3263e123c2a388e30b52) (ReplayFast.packedGroup 6 0x319c1078c3b13a22754213870f061636b482d8b4f0e3a55a46a685cd08121174170950c8617107c21b8ff706160c3c1cd8f4f90da4e4a757c1dd0ea935361fe835f26dd0be617c840883bb3ce41e583cd03ba53ec6a68eaf1e9e2f246198ac7170e06747ce82931f353abe0368f4f179252645634d4da9f6109c1e583cd06e255047a78bc918662b1c5c38083033a35346a78eaf081201ac17b8f2aaa8301b47a78bc9158e55040418c92a9f7109c1e583cd026253ecab2956f05fe48a4795556f826251f4ab3cf4f179230cc5638b87010606747575565884e0f341e594fb026209941b880b51e9e30cc5638b871a0e5502a7dc13123fa4b2c0dd80b504223d3c5e48ac72a8252660418ebd05263aea0eec1dd132f173c4aec45d00e645e20eec20f1e720f2c4ae8427079a04c44cb81dd2aca55a4a7d91a908124a640bf822129320b84ab48131084e55944ae95672a1a2f245638c410b1a020c2b68ec6aad3109c0c380f30441559e170950d0b1a0cd45558bd917d61c442b6871d2085559605a947d008208820eed0771e720f2c1e683a9032a55945e48ac71662020c0b781dcaacb3ce41e583cd07520cd45558bd9162a107cab1c70f26fd5586436916f1a1555065e48ac70106325420482f71d36050c76254fb992a05146c749979e720f2c21383cd0262094c1fe835f06e20bfc4cb9499841e08fc11d499792ba07042e69179018e52624aec997066a2572a4cc0f7004d51f601f80b4a86b328415a8cb2a8633594a4494c91e9e55029fdc06d0375400e33786109f6748a495483049e9f0cd45ec93c71e932dac7a3c70f04053d0624295529e73391c801825f1f66109c2298c3b1e720b6432891ff00ea01e411d8ba502023a8675081451e953ce6213845318ce400c12f8fb3187627444ea813100de3d1c5728f39174a3da4080819d1e8251f40dd4f39a0ee3d2412f842728fa46142e68f3922f13d2612f8427008200fc9fd4f39aa1a4a6479c4f479f6601bca7d9003058a47b4213845318ce30ec09880a7016631e4a188ba51ed204047a48f551e9e3d1c1cb84a11e8207ac7a65003884e114c7dc4fb3884e114c633842708a630ec7d9825f05a20b3c098949915ca0ee47f2833d061a0c3c6408f4720061b7433c806b286a557e01f80b6a933109c2298c3b1f66097c16882cf13aa04c4053809b28622e947b481011e8a3d1c19e830f072632047a88f410dba51f4a4c543193a22754a184fb3884e114c7d955578df60e1aaaac6ad22de1d1aaa9c5cb09ed5506a7a9540aa9301acaa480b4aaa3193438d554b80d602e4aa4c00d025d551ea898b86aa8b4b2c03680b4aa87146c2d75541986631045c3953f8b82110468581a9282954e6a9c82a305423b22a9ccfef05723af2a98c43f28fd077620f81dd0435544e13a9512a863173c22e943122f1539621e94e4aa5f0ee4572552b807e0bfaa92c2df025a0c82a90c7070e9952de16f8321239203f435694b72a791e5e40a8796aa3f1114229551b80de4c5aa8bc287299201e411d5513876e3f92938c73724e145c68b88daea6df4684070936eaa230b6416894fb80de0a3a723c44b1c8d53963588e8f296f45c4a62534f8f5a220ca464e479ec60b7c9a78e4701f246828fcc44723f152c607982fea94306741d15499a5320c029fdd1a107fa0dfa7b1c3e715ba3d8c733c4131cce11329a7c3e707b24d3a726d4891c994fe62e19224a76352248f694c929e94cf607c931f8b6a13b2900d3a30aa939368f694c909f5391e1a89201263e391c7268b5b05be4684349841327f148069d882df084e0f9c20984350d4e0c0412f9201267a4feaa43c42f076611329d8c33907ce3d8c5638c330766104c9d8547d86be056c1bf54778b2e1d22a35cb7b1d1e2fe28fcc6bd23f1519e95c9178a83b1ab4a0e54578e1e52c2189c3130e8d5106a0b84f6a86b097c1815431835a4ae2a14c6a706050b9e1738690a84b121426a5421a62a13aaa0fc18506fd0f9e83783e6a83b03f427e43e787ce0ea42098435089a1f9c1e7941d2403104c1a59201264e2c52a0ec3cf1cfd4f1e5e4810116d539660f6845c87cf0f9c72c906f278d390e7218884a833121427d53dda7ba303aa0ad17104614f1e21a83e708260d1460793c716f650543ce879f1a064feaa0ac345282a2c929e3d3c7280b173c35e9404a82b358c0a18c0f076a3ff2a02c12d09f94f66129928887cf4f641f393c705be104ca0243e7a78e0d2c9ec83e6a8235314a5b953c87cf0b7c21383e704be33fe353830087cf10d42098b1517b20f9c993844d10fe1ea46858beb28162dac2e18cfea81706cc1215409a2ee51daa02c3511c8e39345ad91a10d264fe606791c18e8247046b15327a2ee1e7c6b18741019e1a4c99353f78b3a13b29f9c73905c610229eed48d16f53a3e2e18e8ea7b7340c72153d98306109c9e545ef836217ba9e3d06f1ec60ce49e38c32a7ab01ac05c534f8eaa4d3c80453cb81f208829e3c413076a4ec69d8844ca7832fe4a798b30a57304a495c53bf84be0b429d8c7e722ee4e4c59843e7a9b21f9a189c3e706260e829d3c43d04654d76095935ca74308441af918ea5b7107c91d821a824f049c96d537f8af250d29bbc18729f54dce7a394c91fc94d3e1e2934ea6df03cc013536b8df60e02145c07905154d9ea7991c112b5))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c10d509180a24242ad1c6230df9567e43b87711b11470620f91c0a65b012499655998092011c1bf52718e1e49c27b1cf630fc9564e33c82d8a8971c3ca2555878016062aa9ec021002603eaa0fc263283d54be2e184410461340e2208d0293ab1104a9e41dd93aa47bc0ee4add95ba564a8c7d58900860dfa1f3c4911ab50c2e0c18edd2985077618581dd2b460f9c18581dd20de463a9eec5790aea2baa947d05510d90f9e18581dd2b460c2c1f381dd231f561cacc8345260e2e921f3c3e7251d0c2e8c781dd079a0f2c1854add95ba54ba947d28f169d491e9659246a51f07749ee518fa31e567c9478b9d174a2a741d995a0ab272b74633528fab3e0774ad1918f2b3e0774947841d068a564aad1cc0f068a319a947c439182e4a3c55c841322eb11348ba93f8ab431d54804559f93aa56762109292a31f41bc0ee918f235a27540ee8443231f0f9c60b8c67174a2d3c8c794f2ab371af427e52018b96480276fc12d1dbd566657283451571565e0d0819d1759565635680fd0649531ea63832486170c2c1a09586ab27319ca068ae4ab23390c3a5558f85ca0332ac6c251049e0c8aac5c51703755166a6284410b865162ac4c37f2ada09b2ac3cab916f64c1c607428385060c9235fc6bf0d8218422ffc5ff0d55560e8b795832b0b1ab4a6255838872081c8b9916f2a7a0e7407e87db05b60c9a993d32700f20c821cec43b0b86345c1ce82309e5f1cdc7975431808e01241c25327a64e0c9a8cecec91d7a0a6475d49d583ba46744ea468f81961a3a8ced431079646729bbc5b508524ddaac0c79f29e555fe37686850df555f6572856d18f955d63879006aae3209429a55678a2e16ba947d28f182d519e2e7919928cd54e63d5879903bd481e214820d0b6a41bc40d8db3240d547e1c1956d247d481e9038e28a81b1c3cab34eddaada50341bf49d59dba54e44ea87550852547a4ead53913aa1d52ab7c0fd27831ab484149d5aade3b7421481dd08a610b49e0832f13a955be8378edcaadb0dfc3188382aa73077405f919da33a54e461d556787724dfaab2c3810c5a4ad2aa3c41d0e7d550616882d900de47faa9cc339065e305aa92c8830f5a330a7b1d16f1a2d3b7676e8b3103ba0cbc5924edd9ec63b72a8bc0730375020e1e4808303c10c4e21b916f0faa0c4c3ed54fb8ca247faa75c04b25753b760ee8edd27bb492c60b4edd88423b74a8f93dc9dbb077476e54b7a552002c95d54b1888a45e2a4cc16f25b551ae2e784fca2d711148b554578cb21c6a29cc7110a2615940d485388ec71d8c04753dd83ba10fc19793c1a8d61eb444193dca6e711148d64edda4764f02769cedd1da60abc7735001aa7240049b982a51d7d33fea9c8cff1d7d50c6a18832f066a2ef2a18cbc906822fe2a17c595102a148a8d1d1a308995056a1781e0a78f06c49dd53a188224dbe0b7821aa69f04047a353278d824c5c190518f8f3a41568b7948c9f731c3c3984e7f9cfe3ee27cec43728ad0be6213837105f13ce621382652961391e21382652a550e6e32b86c283bb07741cd8e470886111c5d28c67291a3ce443f4f4981c2033276fc6bd064933fe15b829d2145112614d8ede8737391c1cd8c3b08920cf46404449884e0774224825f07ee33fa224cf490736077422494c9050e01e49dd4f9ba5724eea7a4ce47073630ec3aa8c670e1e416c7fb830f20aa46f4376905887370774222839b079a0f2c185833513ab30cc5c39307158d0e6e14281dd13aa47b422283f7084e04c47a4825f060202fc37186df05b20e6c27d4f4983ba2754222943093ab07741fb8427050a275412f830105a21b8c05f49d593aa30cc19a8bd89b571a9c37349d583ba11144ea469f8d3e1a4430849d593aa4f1c1db813d1ff927567a48f472a8d0e6e0358f68850b1d4405f41dd83ba4c9c4ea86bd050a391c99389d50d5a2e94633839b19020a3c0ce8ae5079e0d3c5f049d5850a391c5d28c670876077416f832701fa4d3ca9e439b850a391c0ee8c6707361af40ee8e47050a319c9938ba50b86110416f832701fa4d3c119439b850a391c9938ba50b8611041cd89d503ba0b7c21387571b563e7419386ad0cae1afc14794c51f36067443f85f904ce2b945558301169e0e9ca754f9d974a03f411987a91e732aac8b28b4e8737391c14281dd073654940ee439b9a9a2e92147c4410b865054a624285884e1164142828f1e72093c0ee82df084e55a41cd86030cae4dbc4d982ff06ee08821cdc28f27420772142d327051e0f2c1e68f3903ba0b7c09894990cae0a1432891f5073603f41858f9d0106324c8c74f9d9f3a2a72a4cc42703ba0a3c22c93a187960b7c75791d6a6df05fc9d085a11c514c9e8f781dca31f3254764918f05560dc475d439b884e51f41cd52718e1a31c27cec4412a7a1ea43d68883155652345a34f9ba4e24a1279cc42708b207748e48eaf8d7a1d426a6c441296d2aae20f9326873755b405a428fa36607767238f3903ba2aac1478ba51d5e3ee2147ce471e7207745558c670e1e1d5482d839b051d2aae1e683cb1ce20a1c03c95172acd0c2e5b58aab260e2f620eecf391c8e07741858ba51a9a3abe1e78ae5260e319a6a6ce4703ba3ee2185ce4703ba30ec19a81dd1d5e0c2c1cdce4718ce25742e6870f0e3a416a185ce4703ba2f8475781dd1c8e) (ReplayFast.packedGroup 6 0x4c240c182210eaa46b4222844325514c262e892e326115a3e21493d907060e04126935ea61310a498486e509b6137c2718226a6134ddc214848500ee174437193150ae21d54b489309211246cc22980c7088a04ba984d1e5041a01dc227968f239208fc9848e290b423954832c2f720c95a4698a91e50ae249bc832568f889e032ab46c5b509cd032e214820d00ee11a4110822706e6168420491a901964d7ab45c04920c95a26220953aaca30934b285687ad0e228c196889cad0f0d1419c8962ad0b03ac01352ad86be4ab2b41c139027a3b12b40ca1b067e5972006c00d001604baa10d4210dc959c610081ff02fa0712b31c387245a4d82b2cd02d1fda40ec7a68db7201d59560588150a5a7011c9695651849e0b3a9ead109224a129478651f1a07e3fb47ec901f05263f4a845d659078a0ed45b15071aca2598a832d655207a0bcc7ec505d8b7a47c274dc139026a3a6a086c1ef03d2043276cc071008602e276ac5712ce228623d3c5bd0f4e08c2728c04327a90dd61ba8e5095472a8c1da8aa49da734ccb1b84da852b0a5476c8ed505320ac47694ed9852a0ae41518ed29dab3b54152905c852b3b648328295055a3b4a832d0a3052e3bca76cd07120ca0a8476c5063830a05f495c4ed7a1163b5c14c82b11dc93b5e76b82a520c5422e8458f1b052e42cab3fc57f0af62a9ab3ec62f0df550c6b3094309e6759f4799813f1d8959f60a181451d3559ee3718675265613aab3cc48f0c02146ab3bc1fd269959d61af817d02c959ce0d985870aa959c62de886eacdf0d145ae56579c7629825dbc32f187128ee51d8bb6ac9b10a41069289a3524a242045643840207dc2a3858aa77f0f3c9df4ff186220c347f8543196ea2e0c1978a22976f50c4b219657176d50c65fa8bc306822932378d59928621bc431486230dc928eeb268a3aacdb1804b35c5f50df559a6126966784a64daab32c6a726792d7eb33966506720d2c5af5667943a288c1998a18accb2e0c19a8b64927f03bc49f536b8c1e17f49b5566396ca2e0c1958b74acc359845b783391435598619683451439597e2de8433113559765b28b750682288ab2dc43d2a7559665b283b7172d595e195832f146159567f68ec7201e3f64816829d0956238ab29c229004e555e2cf81649f4b082c7d2536184da555a7d2cfa5201e40ec926901f092e4d82b28d65116be0cb45ae565186660cfc5b7564f8b7a10cca7c46ed87061bb49b256459012176a51dd64514760cfc516564d868a0ce41a58bb2ac970ed44fc556d8ace15ec5f25365aada4d92b24c3b914c1591e20e8bf4ac8b0cb41998a2aac870cd41958a40ac8310749bf563f823a540a380c60d0bf61c02b07c0ad02a1495e1eb80be84d734cc1358f6d09d517de92b864b0bed528620f879f22ee358c3a080cf2c1d1f5ea50835b2c2e1f5ab1ec5cf088a29bab1dd1b90e8150b61ad9616a5f73db4a168220a57f4bec95f56118c621bf23fbc0310fed3f9604787b304b533ceb088cf30c213e7e7f2839f1f3d565eb1a9516a5f7565c97d40f381e60604110563983d21172b1bc043016958d600e8017025d1bce8cc86f30b5d33ce6798021025d58ce27984d2ac630b4416780b30cf5057e0af963084c70f3c13180a7059d58c637a8364ac5f04ac1924217882e085ab16c2871ce201e40fb562b840a081c58256238b6a0604b1154499f3a512439953258b9a4c929e5c42b279558a620b9582ac4f01e48fe5077888a41dab12c2991e1d3a3e21f8e8e901f0654407562381ea088a189d16f28ee0c4ab10c4130e81577e8b795df0b2e50fab0fc5150b5d4f1e95c93c7004d48f632c923cac3b0774b0dc6ff20b158569fc87ab0fb25852b0cc3a310d9585e16e84150ecd585638794a09c7f1a9c71f54a186b60eb4a50552588825494a3f55e7a39e1a2caf34853884a214aa33c5cf041a46a42da881b2336519aae3c4172b8d584e0b085aea00719d48015611803e006409747318e221594398560f8d260c0aa1ec4372879583637b851706c9582e1d59410ab7b110c21195bcac13459ca4655cfac12573c62a5609877e0ebc6335607826a27528bac44122e90dae1ad836aac0b167427e5591886a5642b01c5190df15806a80871cabff3b440a29038abfb1cdc1b18408874745cc8b783a2a8f705c4a3d55fb8ea251d2afcc40d2bb957dea6c87a8abeb514c3d455df86b6577aae4c4112b9157ce0b88f7cabe30ef48d18d88abdf098405382d8abdb536443f55eb849a093c16855e984c203dc18155e78bea1b0a8d7c445235d57960d0929eabc71114af0c42308b1577e3878312abbb10d434755db8fca57668b7947eabaf128c324886aabab19e437555d390fe51faae8c64f0c21573e1da8c4cab9b1bb4a82871aab9746c443b87712b5d572621a95c7a36a1f9c347c3bf08990c6e18d868ea53f10ec38b929f1a15571617f95bf8c5a56faae1c0492b83189c13755bf808609baadec2df237e21fc3d483a2ab771e9443c91d0ab7346e4a3f55b78d921d02adac69309d5567eacf91b0ab6705dc1b655b18ca23f52ad7c41702ee086aad6c17728f556ae3f39411885e11328dfc41f0f3e45dc8df43a3888250420e6c35b10fe22043e787d90ede0db41d181cd0e61560eac195a990da474271dc4391c7546fe6b191bf0e81569ea2a948cab4b)) (q (ReplayFast.packedGroup 6 0x33cc95694b71e6613ac699950ea55b1744b468d3308e2164c95650878252048c10780cb063613cc37086df0d8a1744b4a8421079a113c1e58f2f282e5aa49578593210e4ab67ee92aca55f135c233847308e24abc9ec9360ad53519c2da822506f6368ab53c435243d5a96a838b62985f30bcb2d950717315a8e2d384f6ad43172c696569faa0e2dca7eec20b2cfe3f749265697aa0e2882a1ac4b71af950862bd857f13f93b5e1338ed6a7e7541c5314ed7884e048c107824d04ca0dc41bc950d25724fcc38e96968d3b3b5c34e42f9a54654220fed43505660adc70940cb8196109c0fe969528420be409596a0a8433f4435385cf024604a4222845d1a5a13dc8b6969f01ee5082b50cfd10d4e00347d9866d00ee4a8a7b4c46b0c1a180c38d855285f3032cb4a842703fa174417c81252366110c8e4958d079a0f2c8f28fd50b264a8c3018fdd04160dcc517d35f04490be606592292d2a109c0fe85d11f663da495486930dc65324799805305fe15c45178cff079a113c17c8593207a32bab4fd1890c9e54342fe8680ad171dcc4ea568188d61834301871b0ab959ee208821cab17562c87e8499222d59be1288300acc71e7c3f3965d886a1132b29c4971e05562e25284b121c54c26a838c62985f541c61752b5acba4ad41a59680a56b59bc50c469da05a3b1c81d84b70d39421e9f8968d210e13aa956c367205a3b1c81d8d931fda12dc1ba82a50d391bc6214935f27b2594a065c1fd0ba2032c37883cf0eaa10848d794cd20de45b4a5b800d2cf61b9416b881d0ce63eda8f8c69300a9435e28b92aca16742cc58f8339163142ce1a29065865e2cb2378c0cb03fa17443aa8421079a42cc8d686f107ea110c79991f120ca53243498cff145d2d762dd85d7105e20c48b9879f21ae275410d841b16b9484632e9514a3e313b4a1092a2a1af275457a50b3879a462c0c19643254541f676b9691205a140c34e4ef19de20acc15a8f1a9de33bc415b90d69f4b1bec95a40cb819607f42e88fa50eaa10848b683f5088a110c006963520fa1bc40c5967b26ca0b5c300807523fd41f600691db0b6a4aa4336807505ad3e9606585d11f4a1d54210845307ea1114221800d2c6a5a2a7d2c0cb0ba207f42c9842926ee16d433682270dca30fc271875508a6111422188692b2e53242e584f11f491bc637892baa0cb40fc34092b50c021bea81fc6230c4e0e0214ac5bb0bb1032e2e8829501953f762e580751fba4ec42a98559025a562a81ec29d056e42ca065c0cb0b9640f427b4a2f9b9a28ba81ed69523ca112c2e881fd0b261b141abc57105d340b4763903f1fda051402d830f053a190c1ab40cb83fa082c06582e906e717442c9902d1d8e407c0a2849f20ca52644fe42e9841617442c98077091e18042fa86fb2081032eb4a81fd0416113c21085d10b26083406592a31c520ddc1b984f70b4e173c204921105d119b637193cd09cd0ba68168ec7203e127c8f840cb841a11a427880772312123c06586e50c0a17d406384e5187e4d7c9bb93d92cc507f62e881fd0cf20ba412f866c9bcf15cc2b08ae28fc7478439f469da0763b1c81e8fed1fb218546f3802f20f91a463f187ea85d307f433c86e50d26174417492a309ae13642af84e309ee3d042db858d23163ccc98483178bae536441842e983fa19e4372869300aa11a4243969508420f2cb2882d70d3a54543398f2f062e0ba2339c44323d919b616c829587961d520fec2951fa25a5414a842703fa4a8c07e86e30cda19cc7ea936d2d3e0fd41fb844f08861a441808fb319e601cc27b8f4109ce169438e84cb0df20df42b881d983fe076476396891fda0a74546569f8ba23f5421392a30922114c8d684ed09ee3d042d385a90b1a15c472a82f723e15a763878b448433175c417883122e61e7c4ea82192d33541c57e42e78aba1c1c1735289884e04a4222929925110b9e2dd8a51040610fc21d8b80852b07f42e8969905ce135c26c8d330abe1d547a0858d079a46b422194c905290b9e1739699257607f495186e309d95a6eac481f706be0712b4cc1fd25461744b4c84d923163b52b4cc2e703fa4a8c24885d10cda49bc8c58f410b1a15c47ea91f0acef25341a28958aa1f4934b4853099b9a283a832d507141d2c2e1878297194d0b9e0fe82e708e6135a173c5d103fa0044005801309221b8c336867316160b9c30887550842110c83284cb009601440298f2f062e15c48f850658ba207f45858755088613548d68ed59e821632585d36d00190a5614a8b0a9627541c5174b0b8b76175c417883122de45dc9c98b0b2a622c4a26fc5bb14a107f60fe84f12d2a0f3426f86930dc646b4222844310d23ccc8f28cff1da9137e21083cd2cd2121403b84690dca13141e6820120c659c20fed309090a121c27884690ba25a5421092e323ca07f4a8790650dc6136c31584df2a863f4413696630316057401196770e6e5452832d1e503fa108403b84690dca4c54832845307ea111422196351f665a2e0c59588a0cb15c4210844f09ce13ac2d080c725764194944554386be550aa87c5d125c65a2c371950ead1747942b885d125c61b9498a968b09d55a5eb018610ad2b17443aa5693a62a5a4c018900ead271b143719315207a403c7b3c61b1ecd5a46503949913e5550e20083612a854c2603b85d10852) (q (ReplayFast.packedGroup 6 0x1f763ee91d0a4a7105c10d4ea19d4213ea91fc43f09bd032e06596948a73170429c41e580ba07926f5c0631bd5376e0178dda9b6f0a7c6db4db3841a36ca116c4390459188e31193fca43b0494ac7521186c6580a85bc40300aa1a4c1f88304a11300bc7eb4cbf888232fa4d9d58d136540f62e594ec9f4b170ca7b487b8b7e21ea3f0c43b0fc12ea62498ba89ebb01a485b420b886a5372065c20b295a032a690c5fb0d0130b69718d208ed710ec616444988221122105c5d104161d5226dc2112bf9082e065815301e2082a1b8c83119b50d5e926945b05ee0dd464a82b71b2d082e26d83710dc2082c1e580cb02a2047ca64844b0d8a157c1ab466d88361daa26dc0cb02a2054c07e80cf2c7a336c41896890f3e5a7c838969886e3082c1e580cb02a2047ca64811901fa054c227963d0842086426d86e509e63d741b8924d0cd90dc61b88d33009254a42048ed78b42139a690c4d70b25136e61f924d2112138c26d44f1823a0542105c0cb041603c476b44db8abe136cb3f420b84161b8427882d7282e40f2617c4311a4113c610586bd0dc208640658c2f02a2047427984f51eca33fc2788fa4a00316ec90e85d69dab151c51a4c2f84161af43708219019658f40a880fd09e63d94800866da11213c62af84d92cfd082eb4a80cb084240f433686930dc6015410584f102a6114c1fa867305ae559431484e5247d0fe6234824f2421082e33686e3019640f408f80fd2c7a3b5410c84d902a6138c27b85cb04160fe4617466d8cda10842258ed50d8a114c33983568cdb032c372903d0232047c2258ed50d8a4a8c27684e7009619b433c953706ad435e1c093ef06fd3b5610c85d11da942262dd96a5088253e276aced50b2541c620d821c9f4b16ec2eb882f29ee41c276bc1530195086610c86e1207a3b5c1e78edda82e0b5a76bc5d11dae086406586df0ba23b743aa80f121113b7681e80cb022604642e88755084246b40a983f52b323b740be9669004e18342fd8fa4a0fb342c5cb503d82a2032a7eec56f0ac22772775c24f271934b6a838c088433174410c87548893468c10e431b82fa435a10cc0cb08420f34b1e815302a2031c08c8219040259c4b3496a125a5086621080cb02a60f3422983f52b32054408c83f7018e58f4a5f85d128c659a410c91ff0636172c2c38d2d09ee4b4cb21431b8b160c6c37184e305ae135cb4d846925a50c6e37284cb098a4a8c27342898512427c14e8eea85130acc2244219acd2180430192d326c9032e18d86bd0512086406586ad0abe1bbc2dd85d7105e45bc9574f698b7a175c417916f29893cbe080965a9de31d0443b8e239012336a589c43319850c6e18d82890196174497184fa8637174476b831a94a310cc929431b8ba20c6c3aa469f8b7a1104528431b86361a7c16b80cb0842114c33984fa8d3f17443aa831b0512157c065959d09f6359467f86ef16250dce08093a686370a2406585d11d3a1314841858a85d35944340428981960c6c34f96952b3a0ba437086b91c460a241b94ee58b4e13f21b9c6ef0ae23d347f6837326313b5e1e687549d3b1b8427d469d8b96155218dc69d0d3e08640658ed71dca1af47788e9d06363cb62e584f8863708040c181ff2ce201e400a8cff05ae55b418d4e9da3da0b5c37785711d393bc626c8485091259c2772c69d0d3e07fc10c80cb09f601ec84196709daf032c37084fb0c9e1a7434f81ff00f61bbc75084910cf215c47639693205916962d284fe946b01ec2474015802a002c07d431b9de20c6c51a8a07286e2862769c65d0c213a8e2de879d0f3e45cc4188233027a176234ec0cb0d3a3a8c37794209d471a7417486e1019640b43778ec7207612dc9f9469d85d21af437086df0d3e1b141b384d923da0b5c34e42e98ae20ba218dc31b1d4604fc7964ea1a106123a74ed03b1d8e40b467f84b71465370e51883c713e50ba606584fb0d3e1b14b4a844b0842114c33982e89b1b15cc4f946efad063a8234fc69f0d7a1b8406586c52d2a112c1e594890ae240b481d8f4d1fda04f46e1469d89123b4c2b8869c8ddb0ac414b90ae8d3f032c27d86c52d2a112c1e591e506ad0b8e30882e30d3d0fe6ac58ef92ca63c6a1b9d03d1e360a7c772431b826a04e474e42e78b76528a133c3f507d60e0210cc5cf019617448bc84450ea907662d78d8d028a324a065c31b084e032c27a86b70d7213cc35e86e10dbe03f43629695267a0b9c7118f6508a642241fa83f707f2111406783012c6a3ecc133807319e607640fb81ff02ce157c2dd821883b3388c213930f07061bb4a8f86ef09c2157426b858f04160762173d33d084e13d427980fd0ba20f3422783cb282e3b5cacb82e70b260dcc7ee967f2842099ca2d8f3319e60bdc79742e7884e2d742e884d9210e157c2c6851505cd3b5e1e583cd084e2d741b385d10252117494485931ed23b5c926967f20f93da60128f6903814a26091820f09b2135c843858d08ce11cc39b81b725114d8614982a91dc54abea62874b255b287421b8a2096bb0934b37431b8636032c27a86bd0dc21b7c07e96950842114ca0b83f507f2111416b8cff001a56240b392ad0ae22d72956d68d0b6a34cc1c0862f247d421e26b846708e2184218dd08701960c6c35b86b909e61af437086df0d8a5a5421083cd089e0f2ca0b85a31e5e) (ReplayFast.packedGroup 6 0x384e39b871a9c1f32a464e8291072a4bd465484931959382e39c873708d257426b7c2090cc20b5a6b5c02b005a332a6acc6330e6e1bea363d5b50c66119c39c84070b4e1684126923d0caa1c9c74886c720a1355e25f93f0998b59b470c44838056050404643978e721b0c1848ca684f312449f8427784120a442d385ab05ae09dc13c86350cde192c327855d072e359c74c43979d6233141cb840507f60c8c6f08e4f072a35621cbc40507f60c8c2418d571be60e5c2998d2b0d6231ca241c093072a1f0440084831ade35661878d2b8e1a30c2662c40507f60c8c6ec8d591c0e385c1cf85331a551c8e71e8499198909e6126820905ae189c13b87390e6e56d430882d70b4e16ac234855d0e4609e46b58e0b1982395c24c8e389c1726f41ca839f1ab135ae64e8de109323772391c4690522124433c87231ace37fc2d385ab08d2157474c8395137b1c344de4d6787e60fec4eec4530ea51c8e6ec8d591c0e20b470d42798b4e16ac234855d136a277438b8e1b1bf60e4c6bb42778e6e5542104c737041209dc13c872328ae359c2d385ab0aaa1c726b3c49127064fc46b384970e6e1c6cb358e349acf1cdc38d966b1ca5358674a87271c3134ae1878c309a1b18cc2ad4d018e4e382a41ec7271c051c8e13b82c71b061c9c6d4427984121244036872304f2151c43893b91dc909e6163820909221c8c9a5827704f21c8c1048491058e4d2cac782768e47082413b849127e215462a8849d095238822a8ce41092e389213cd58b1c1d09de1658d9684130b2c2a882770412392213bc55105963a3415e85911bd908262a882cb05223a348bf82c71c260af46f682771ad61cdc13c8d1d00c2082404986352c863a1213cc2cb057a0b1c2a8846905223a348bf8e131bda1ce420385a70b4209342798e810c860c3c13c8723072a48f474247238c623a0a13bc06510520e4c9738e4904ee562474045519d1a493c8bf82c70522154441e863d1a7234ac391806526764b9c6868e171c1e0bec2798e068e471cdc2d385ab1ab234046b38d771c8a35842aa80690e464b9c3298d6e9c8b1ce420385a70b420934234923d0c6235ca6b3cd67072a4bcc9624d2b9a7218f46958d591a0239146bb839526024b1613c8d61061e13cc6b74e45a7064a346b04d2b8c7a4cec9628e1b27064a34703483d857a35fa2a8c2bd0aa218d431e96032bf915461638e8d22fe1cdc41e966f1a7234acb2d924f052245fc97385510e6e39143918653251a393a722c5270a9212043958e448aa31cdc70b86530e46149c2a884811c0d34ae1488e8d22fe4b9c1638d2b1a1a385c27985911c0d34ae1488e8d22fe4b9c92780931a563a44279928d1cad59be41e82bd1d1a493cb37847f1bc159be15e82c71bb259bcacc5603857a11a439c8737049a580c308566f88d21ce420385a70b42093491e96038c6237da41ec737107a580cb2dc6592c8715443915603857a590a41ec2bd058e20f4b01959900d2594e3938e56ac87362c0348d7eac07381c0348dd8ab3b37940348e40907b0af4163959d2c8621c441e88712ca6580c70d565390e20e543958e7aac87567415e82c71d1a45fc6bf8d391a560e54686559d857a0b1c746917f2c86567469c8d2b0e4e3432b21c2bd05223a348bf964304f235fab21c2bd2c8637ec18784f31d21590e16388712c071c9c3928e0e90e3131c2a381eb10e13a3642182c7057a0b2c1488e8d1b2d56d639c8737049a119c3198610ab130c342798d1c9d1b1ce420385a70b42093474684692b6a18cc91e9588ab6b56d46ec8e030c7a57969e186d91c1556d623487390e6e101c2d385a1049a56d491e86110caa57943938e38abcb4d5c3938e90ab6b18b431895b50c7a37daadac85b1d113a3674695b52bfa579418496031bc2377430b8dbf1bc9580e6538e2127861b6472055e5abfa57947038e030c2e36fc70555fd8c7618f46f055e58e72216caf286530d861b149e18e2d1aaa38f2af2c7271c72395c30b8dbf1cdd56d639c8737049a119c31986110ca65622acecdd92b331c9c6fd5589ab12563e39587251c355626ac48e0f25c23862ac4d5892b171c9c73d5589a5c21c9c74a4e8d9d1a381c72793570e56388472992e11c893a36ac48e171d1a562c71892e10e5639daac5c6171b7e39a2ac4d3572b123f4c6ee55899fa637646fb872b25c237a2ac3c06f058202e2040c29f00d20202ab6c2f304b55596030829f061a0202a9bc06f00860af405c5529884a0882241c0670a66120a040c63d01013f3e8ce82b1054a3f3aa8fc57119b54cc6358921ea65b107434b8cd2a5bb0ed4a08512d82de343c8f19288a2371724222845c9fcb0bcc1548fe4a22b0de4996510380620ae431d92dd278543ee0368041266143b636892408f7743ec88a90ed094e446a1a9c069061e4b9c3dd8352a1f743ec8818493225943ee23d849b21f5543e07784eaa9f301ac05b535580560a749aa475d805e1d72a7bc05b053a0232945c649251543ee87d8495222953b62de85d92436345aa6ecaf30ade2bb2a5bc0172b0d17568f185d4a91315fc2ed5325888a4c92a2dc19d08721e9aa10c83127fb1e7c8bb8d63274a033cada53f386b657929d3c3cd0509397666d8e5d10614e36431895aa633095c7eb530fa98a486c2ed52af888251fa347c40d0d1d4a262dc85670bad)))) (q (q (ReplayFast.packedGroup 6 0x9341c18ca9194218c4662923d0caa32cc64e8cc1072a09da1c1c65f1c5656d41c186510cba34ea1c1c1450cbe07947158d3305d656d41c183971c92381c6f0864b0566016c8768e4e8707051432f83571c5656d431a8e4503ca19840fe86c7187e0e0c6728e071bc200ac9798727061e395c3298e4e870719840a28e2b2b6a18d40f28d3305d618cc2338e450e72101c2d385a1049a48f432a86d9070633f43fd8e17265e37623fdd59900b61c9c9208e908d8f07947158d3305d656d47258e151bde1954363805b24823a1a32fc47b0e7238ac23387370c66481432f46d38ba21d4232fce451c5656d432f86d3028a0d5c31a81e50ff6192c3298e7d1bda30fc14e8cfd24d51fee0a2805d1c5656d431a8e450ff637cc23f8c910ffd1fee0a283571c5656d40f28e45053a3f4c7438e81187e193467a8e9100563d72369c47b251632ca32fce450da6197c64e8cb9053e3f4a32fc66108f638acada865f06ae0794722805d056e1fec6358145011a00ac67a8c3f220533d67e98cf48ff70d5c0f28def1be630fc93e8cd88da738acada86530da61fec6fd8e0f0e4e37623fdce2b2b6a194c1ab8d2300ba39140a287fb29ed348e3308e2b0c6607940168cfd187e41446a387271d1a38523fdce450ff533f6715863303ca00ac6b58e8d07051b4e71595b50ca607948488cc10e4e328432dc37919790d5e71595b50c6a18cc72281e50b4e093434983570cb633f465986d30c2a348c65484f70cae327414f920e9a4732cc20283fb198a195464e86e519720c8c14f8d5899fb07947158d330d2610141f983051f7a33f471595b503ca424402884670b4e10042d5824d09f21b040358147018e04bc05a8d2320c617bc0b24fbd83ca38ac6998693080a0fcc18296a319fb07947158d33098603c476c465b9c5656d4318928a870733bc67e872719b90d5e1ab807f1c5656d41c183972516136471e445580b6051414e8454870738f4330835700fe38acada848709b10d5e0a283570da638ac0f282b70cb634cc349840507e60c140788a3886af0794715865b2b6a0e0c32986571c7a12fc26583571c8a39246f68e850dae0a745f6871725e9196e71583830c66119c39b824d1c5d0e0e7158e3d097e5a8a1abce2b27e207947158d330b421a4c27680e501e256d402884670b4e16ac12684bf06ae5a8c329855d2a1a01cc360812e86af38ac31987370df6161c25f84cb03ca34cc2d0869309da03e403f95b52122014472283f30b4e0fec20085ab0cb63ef4329855d244e0e0c1ab8d8b1afe4eb46824fbd8cbe15247de8d971b3e35fc30a885c8cb738acada863308ce079439c84050e6e169c1fd85ab250a196c19394b50ab935be152863d028a1b646b7532f861e4bca930c5a724c14c860fa80ba906b0c3c41a52f3853a04fc02d93b6a58b0a7c6bf529580c64d8a945c64b2d45499637096a2a40b4a14b5151039fa63a1a769c05d005a07540474e998e6e21f2746c04d27c139e61878bc49cb7396c24f84991c49396e6568493194939162488e3da7e238ae0f285a109d230fc2734e1ba4ca32b42528e4089ff169c27f4e039c9235ce71584931cc535661878bca872f18c41268633198a37b40f28d33053a0e5a5e0d3f11c6109de65c8c9d080a0fec191829f04ed18c612686271c1509de1878bc083cb079413b824d198a18c46d14d3b8cb6381cb298e4883cb07946c54cc58e721cdc2348ed28413051428541e583ca082439b8cc50df632f2662c20903ca18c465e41e583ca09dc15f8d9690b74ce404741e584ee0794ada865b10b61c9c6ac8e9490b709dc0f295b5057633120f2c4a50c7609dc15d829103ca380caf280311ae221120f2c27705760a4442d81e519c239e469d81cf1ae61c9c74a8d5d8a92386a69dc4a500ba440c3628d671d2d338639b934890b738d442d81c703aa073c69d92051ab9216e71a84a50c760174148847f100620043bf8847011e504c42d802d19c238b469d837d04e1386e39b865b0e311ee639b87b89c1f383c6fb4e1984e2054a3dcc6590f71384e40093628e4b18cc2338739080e169c2d0824d1ca639e491e87251d291c8e69c92e71cd239042798d1484ef09dc39b87231b4535c68f38d709c1f1cdc3914d6f8cd64d4ca7b4c6b8eee493c990928a8e470de4b0844558d9649021cbc2eb2b6a016c32a8e81072e33bc17e8e7d1cc61b2c0a29240872f56d432a8e8105d6016c09f92410da2398a13bcd6f1b2e360c13b820907e6169c1fd85ab049a189c70583970cde1934338872318d6154c6b3845510d626d439b83f30802079c9b24c6b9ace383c635870d1d31383e3878e98936b495456c83b515c121aea718c63075e3142391c24d0c4e382c9f88d670e46396a1cbc24d0c4e382c7078d830e721cdcada8611072e3884018886b09563902435c2910e6e1c6c6f0805b1cae4a543e0877d011a051472043979c3200c424c8e13072e0a44997886b0cf21c3c4da486b9ace37fa1cbc2911bf619244358679072e3f4c748486b8cf626d41dc886b1d320c3c3708e909c331cdc70c871b1c7138666ee864905224a543e0880100ba1c34240849f1c49383e6b78d830412093465986271c1632a470c95b51c1e329270ccc9d0c9201a4148840507f619343258cc1064632e40498395061e1f04695880126b5383e7058e0f1982) (q (ReplayFast.packedGroup 6 0x26f638789bca203079418050ff8ea2511287ec41b05ea0872878c1e5080a0fcc18050e188d2119c87050ef88ce16d407c84e8a1870f749b74cf588d2173c09684f889a7134c30485fb08ce459442bc6ab2d19134e04988571982180c2fd846908ce13542698cf513861d4481c86c72186141c44850ed8c1217ec233953d0d5613aa872c42508a5438626a86030bf611a423384d3016619f2866c6c71191430e363892493cf1b1c48148c3a186230c28189e6a187141c28088b0a14f4dbc0b79414a0ff488c22650258b1a4112811c6c711ed24ce47b91b11265406eb228876a02f426c14990bca02b08342da9198a0271c3c8284ffb85961a027f3d66304353f96ad794810a4513be23386a709dd3dde23385b501de13a24e1c9c30c0617ec30686fb1eed3ef61e580be9f4316d407782289e1b10d47864f778e3647127aec5b529a93d3624c8ec89e1b1034aed95dc9df31d64b0e4ef58e1a46dc68b4ed1a0ce0a7476d4e95879a02fa745c5cd2ce539ee05782009ceb104ca434e4f887e4002715c38703e60e02707ced1052e3fda277c5b501f213ba6f0d453106134ee90d85d290af1b1c48a47bb888a501a1bcc44324c5024e0498d3b0936215c1bc87ba9a77119c42b84692015324630e956c8f7711a423387bb21ca12cc87047bb8942126c8784093992211a42338e2b0522393c70782c50126429c69d87bb0d8a383c37086e31bc24d0c87f4e3d85e24702049c4671c9e383c24886030bf619ec72784930126449c2338e0f08d21b8c3dd40939c9e324471584671c1e0b1424990ad00d20b3473d82cb1c7a0a44301860d1cea1ec48bf80930e3644aa73dd0c30926433273ac2f30469394e2ce82249a77394c69d903a9ca7393c24b8467201d393e234901e9c8b12a48844e2b88d2407c24886030bf61a047154e3d88d2119c9638fd69c57119c7074e15892e403a707ce0f21de125c8924e0f893a124c87e4d218c0634826f0d12909264402648cc911bc1381e234846b20fd378623484671bc23be478184931e19378623484671bc2127c25590e29bc311a423390ef093244226d0d44b287d35ae9d490069ab317ec30686fa998316c46608d590bf6183491889eb0df6368a6acc5fb0c1a39d26a3c5b12a1134fe2e385ae998317ec30686fb1b41215e234885706f214b2363c4670d0e4034363868706f2330424b902e99831a1c234901c86f311a480e90391982126424886030bf61a0433d90a105221b8c8198ec520620b3416582c50c363ff47eb8feb007a01a48c083788d0f1b1c24886030bf635ac343868090af129c249901e8d0f1b1c6b58d4708d2119c6ac86c50dc21b8c34384ab0926408c76190250c360b341658ffb25de00f41798d3f06f11a1e1488d6b08d2119c80590152026127c32086871d820b147f38069061e215c9734d6b88d2119c6b5900b093a40426b5c493095240826accd3b0d8d351e23484672036124c8154d3b8922180c2fd867a9923324423484671a7534fe745869a9a7734ec77a849b1ded34ee25384951e0132462578c909a470924125876699fb11a4233952c9983119c80649eb8bbe17748cc49ab8f42205c29048bb998226ac41888ba9357119c9fe48ed8842116245dc55f19b51b1e36394d9106221844d58cc10abe526445d858719b623b245dccc10abe11a42338cdb117627ac26b86610e1a1cb2660c9ab08ce11a467e84d51177572ca4c88bb015e23b24d5c5b1198122ee45d81dd135533f623385bb2842278a67ac0b10cf9278e2b885d68d8f278c2fd860d08ce1bec96d86c7208133860b392da93c7157c6708cc10b6216ec4f14ce188ce33042d889e32842175a660c4672a1213a434980cf238132462348467096a128c8704c87a6da33ca635c61d1fc904ce25b86170062494493a8c6a811304cc0444c6b80ae04ec25b808c8ff701643fd4be780ba00bc93b4bc18c3219aa3fdc02f039e0ab4047446f80b64d5493a846e8e4b1094a224631883a4642237c61b08dd14b6318903b205a127480f4397828e07a40fa80af23ca01bc9a2937b007e15641cb852d021214ac5f282ab1eee14748249183202114ae2958fa10a5e40a2296c06f268a4fc422d87248a5714b42958fa88e4b3de4363c51d202d0e5e1cb8fd908b6410232fc61d06f1196e0788d328c6318c481784a1203918c6259849b20410e5e80f8f4d205a11ec81d8397093a4ba494a4397a076407c1cac619055636fa1c1c38317de198c5f343838cca19a4643437985e60a9c12d435789964fc20f2c1e519c239aa13bc41f234a4e920f2c2771c5618cc23387390e6e156c9028e2b0c6609dc2ad96a31c5618cc13b925b0ab60de41ab95b503ca34cc2d385ab0ca6154c1c18e731bd239ec35386d9053e1c345f643839c5656d432985a71c5618cc13b855b24b616ac2a9837906ae079469987370df6394c7448e951bee1a9c36c852b053e2fb21bcc2771c5638f42678d9684ef0d5c715863303ca197c13b8e8d07060de41cb8e2b2b6a18d472281e51c96392469f8c3f0c9619440168ce51c9e4cbc6f0437983ca38ac13b909106f2197c729824d1c5618cc66282771c1e38acada86550db207948488383056e051413b83790cbe34cc175846d00b61c9425f924117810e0e0f28e2b2122196c13bc65f1c5656d4319846703ca1ce420385a70b42) (ReplayFast.packedGroup 6 0x6c009860d09de1a1c38d91ff045a086430186090d0e18342fd8cf3003647fc66089c3063e1b1c7f889850e0315c4a8346c78036180c34391ff0c1a1c6c18f8f451ea23d54187870f13091a1e010831f0c06006c22191c9262e0084277842329990866277802108460c7c301821906a7110c16f94cd23ad0866301860d0042108c277871b0bf6006c00991ff043208b62228d2f235e46b44de826f0e02008436282eb08960c7c234912322b242ec84c829306a50866010831f08d208649518d48843333044e185bb08d21b1c10c890b11ee527444187ad045e08b40ca891b0b965a0210cc6c7063e11a427b85cb137a080c66089c309de0c7c23484f70b9626f42dd8687083e240c3a4887f22ee24cc3a082190d2602b40578d210dc91b1e07e831f08d213ea343c4ef017e0f3438090588c8303b417f44ef9982270c01084ef08d517562bf950689a734eca4e446ba19a15fca8386c71215119e1e1873485f31d44429426d9c1e3f8a049d581106100967d882a705560a4c85140218c0617ec23480250036004c30684670042024c24882f90baa52b405784d50b0e11ac67e86fb0e3209b40a880fd0c82134c77589bd063e11a485d9159224642645858f268cdb108447e8e2a8c8326f410190228bab0be4049831f0c12180c2fd84690c1a119c2ea90ed0b6a109411290e103e2135c33e94cd0c81175618f846708d21754a9e8fb68bab024c17c8cc11386119c2da84252d1a462c11285fb0c1a1c0c23484670ae2416482086e303e2135a17cccc113860be44698093063e11a47a0936d09f625dc49580fd0ad25a22269c11b2caa0c7c301811b2356500c19242f9863e11a42338fb7019e0be404984911982270c18f8469004a006c0098467004213dc27d85b70cda04c4a568147023e134c26a8ec5201a40742af80310baa34f467e8eeb1fd519b618f84692546119c273869309f64db404982f91982270c00d8013004203ec0978425088619b467a855f083a3bc2336c31f08d24db40498f4111e1134e234831f09f603f47a0802500364db40de92a308ce139c0678491026252b40a3850b09ae202c92784d30d0e27b44a589250cda3672343c49108d21b8c8118fab205620ac10144d38d0e232217cc2f9219a0be47bb834911150be60498cc113860c7c23484d30a0e0be47bb8f4126da22d4a92889685f31b1417c809321da033c18f846908ce1fe448a84d48ff333044e1831f08d2157c9b684fb01fa153c838968911ed153e3cf837089a71b146a384d3202a153c87644d38d8a18242fd84670b3a134a320cc8709f5153e09886c505f2024c248831f0bf611a40098467201a407481986410a9e3f5c136829101624fb4762454f8262356c01e87f10ff2493c3bf931b1e96051c762805d06860232235c6090bf6119c23584d38d56139a235c31f08d24a8a17cc46709a613aa049c31f08d20be42a78693198211ac02a80931a8e13948cc85cb0b1524560a384fa8a9f0c7c23484671f6d11ae66089c31a8e119c4ba85bb083a1b1c48a968d202a1a4c3a08877101211a423585d70abe3f74703854f0d3935ce2bf85d69a8f0c7c23496a299eb3a4c3718458991707946e749eb83ca0bcc7eb498b880a44024b7d3611fad2596154829305563b9a448c6c711210c7e18f89459982270a481c43f0876261247ec3f52359230ea2795e0863f16ec18f86ad243e176445dc3dd0fc522c617988e28e8b185c01e82ab20bd0c7e23387452d1a0c7a450c0fd28b10c7e18f86ad0d8e15c435e8e4f12051d163a28687063e1a9c34986ad11623ddc45d88830f5a21fc8bb831f0e82107449588a11d1e1af44b248bb8b760c7c35694c50e9610fc35e892e916323f447b841d10af58eca624745863e1a4c35386870e8a1b7c42988b110ae1d02458c31f0d261a9c34387450dbe214c436916f063e1ab42dd874b086a10fc35e898a90af104c20e896e8e8b0c7c35688fd0b76107435e8741120621b421f948489a718242fd86aa863f1ab4304860308d21b0c1848cf50e8a0c7c26982eb10ae270c2e385b11a8e13e4349831d116201548cc48579296110490f44d3863e180c30486c319ea1d144a584d30abe1ab4234885709f2171c98789c28bab249420d85d4863f18243018469063e215c27c85c713861d143618cf512961104269855f0d5a400242bc6030c121b0c2fd8467023e215c876431f8c0618243618cf50e8a252c45d831f063a353245dd0ef124a11a4233938109f213a42e380f1138622ec46147458c0618243618cf50bf611a43a285c71a8e13e418f831d0d5643bc6a690229163079423484671bca56747128e411fae1924149803d0c3e42323a2c7450c0618243618cf509a6157c35689c30a0e251498788b0928b176c417916f298a408a458d0ef069224aa3a2c6030c121b0c26986ad0e8917562ea821c8e8b33d42af86030bf611a423389450e8a225ca6285c31102220c8ee88090bae270c2e385b10b0a162445a867b11621c342898c8b0cc614d46b991988e8b33d4234811f09f2172c2e389c30abe1d124a2ccf50abe11a44f5811f09f2172c2e389c30e8b3da44a28745243633224f5c897298a220c3d6889708d227ac2e584f91aeb03f44ea49eb9116225c30180250036183438c88b5037a1c340cf8d751f9a35dc4f5875091e3252c478952513d9))) (q (ReplayFast.packedGroup 6 0x32646de814507f1209e0f289151c360aac5dc82d3123621144219209249e209c000802f26c632a248dc2ab1236399472086d50c762f0248dc2ab0db20e545e0870b1d32395a48ace631cfa32cc72481450c3a0aa4481c49f17cd227e32387390c561aac36f96a28e47191c0f287390e4618ac27186ab0d8a1b7c44f8fd71b8a32646de8cd51b960adc93e489f85e233bc6748c8d19ca1e360a28d6c8e47079432e878d028a1c8c6e38e7d1c961b646b647238f1a05140f282f30dae37146de83f980ba3ed21acc10d048a36b40f283f906b21e343918dc505e639f23c6c1e519320bcc65a47239b5a091408683f906b2366c32e84b7056e1b640f2861505e61c8c1698db117d2559437284f31a111c8e0f2824f198a18bc6e7465d93d639921acc47b03ca0d643918fd7195a0aac017865d104d1c8e1ac83f90c8e325436c84b7028a307452193030dc90d661fc81e51b8a398c73e8cb30dae18740a282a9005e096c3da87c90fbe0d6422596950a191abe2d084ec88ab079435784551b8d1abe17982f119e119763d8917f0cba37941278cc50c5e39aa32ec05b0e450fe632381e50e721cdc31584e30d561b1436f83f905a619743578fd7195a33a47348de5027e0c3c44546af880a0fec191878d053e1aba3c6c1e5193a36c46f9943519b11abe0f2863d0f1a1abc64c8dcb19aa12dc187802b25e51abe30c82f10d5e32323c6cbb9176612dc1878cb88cbb07946e28e63196633bc7408ded12ca051417895348c8f079420283f305fe138c4c543a78dbe579a086c2451b2e3b5c0868737246a39aa086ced71b5a168436c8d8709520e9c3c686df13ca13a43e1840507f6191c08692b1064219741609316821b004c01f84010b56051c063810d016d191e32395e68f8701c4930478d9b3e23f431b84a90db21d121d3c0131b5a091476b8d8709521b6439b878d113e1f0c65c83a719791f0e0f287c31931227e76b8d87113e23f60f28d7a913f05146d682450f1a12a436c8739113e29cc47e839b063a054247ec24f0b4e13dc66286291b45227e36c84a90dbe367c3e1c6370e891e360f282d31afe12a430b86d903ca10141fd829f17d21b7c1918bc5061e372c65c803d1add1abe25b802f1add191e01f87390b4e0fec361865509f203c40358613816e58e495445f385820c82122c0131b5a1ce439b85a1048a093c32882c30c221e34309445585ea3352122cdad0e7210141fd8915048a193c27986e1113d091632785a1048a4c543c684e6803710141fd832303ca0fcc1808925003611542f98e5f095632ba2f9c4af094e32b222ac45519160bcc48d8e791bdd11565dc891b1915006e0f2840507e60c046e5801b197239dc7348903096a2ee2122c24503ca10141f985a707f6168416688fd06460c0422a8cb91cee39a47438903096a1b5c4b8892f183911560f286470be637046f48caf08aa39ca323c1e51fae379473282f3061e1b2c32345f383ca1b442f98c9d193232d418782f30c8f2fec4b1892e8be70a440f284b5028a17cc6f78dc7061e190c02d93b50eb917ce2d085f31c16184e31284e68be707944b8898d05e60c3c6d84245880a0fec3dc892b06464b344998d7f0be609146d445f3a59a353a122c2451b3e191c0328291073e09f43e1830f1306260470587090c2619d42f986af186924ce0f28dcb1fae36c46e98d53061e1b441cf8981186a24be33a8e0a9257193c98a878d1dad24960f28e251bba38b46528db91c6211561798454922b36b448a890a92370a4c1548c9c922b499416682911b161ce42d384f72142192c31286c31cb60c246538d7e92174994341490383ca372c1798e8691fb1b8c64d48f7861e2fea478c1351115234e37f8da2919305748cd83eb044914fe10785b3272a14fc22e48b588661044751821c912f13b44a784e88f5f004c1828301018e1eba448c3fd07de0dfa445c2ab05e24af2415c01301be5a123fcc01301ce4e723fbc7f7154a0efc55047f787860f1c5e647699bce55f2316c0130c5a55ca183c013060e014a001d30d000649aa306c00f259118263048ec9053a3fba304c2b7053e3af2301cad125122b4a2fdc5cb2a3e3e9441745b78b765292277c2450c3e00f43b4446b88224b72009c9451ab2004c2e8875520b111a620683bd08990d4e2808d3b1b5d0c7e208965c845b0ab43fb40218b42169c2f3401b855232e2009c22d002633044e1831f08d213dc27d85cb01fa006c4a589ed13aa45cc41792888037008400d831f08d24a8c6a4801b08d20c7c27d811f01fa13dc2db822d2046279c8b889d48037006c0109165112108b60098cc100421114116401b803643bc010401b8036330423589c2862b16ec6d7422d88461d4422c401b80420c7c116801b0d0d08b618a8013045a004c2774315862a0084211831f0c12180c2fd84690c1a46bc67983530e1a53d44c747038a0e1b1e21f933086a7004c19e870f138d0c5618a801b8042108c18f860306a6180c00d91fe862b0c5436386030c1a34bc38c46c7863e008434383150c06182430685fb19e60c7c23494f50e311a1e22191c8862b33044e1831f0c12180c2fd860d0d0e110c2228cf31fea414c7aa8315027a53b4497468780260084211831f08a647241e8822d09df266c1a78952845b0cf419a89608433456418790ba8027008421186030bf6) (q (ReplayFast.packedGroup 6 0x11c0094977a2f225d61f5822692e30b7c66391c892cb192c9d9496180ae33b24a9cd392502509a4a7c68b0caa09f2044c057005602224a5d0371eaa04ec76749258b8624924a2c79d10da24ba495c449125609da499c47301ea13a2497cd63274a24ae06786931abd2496220917322de27543a580fd0d5a4b7a48dc4130e7e463473a49158b62179a485c49f2845004e009917a91fb004c99248f7802628ba469c0132d1d0b8e00982e29177004c9ec46f180261bc244fc01320c520f6009964c904f004c96947b980264d7a3d1c013278d17be00985ee8ebb004c7cd46bf80261afa357c013240d18e60098e2e8c23004c9ae45a780264ae2093c013024d168600989b28aa3004cab944ff80261e8a203c0132a19100600995148737004ca4b438180263802157c013253109f60098610804f004c01342458956356a11fc63d00b60ab4017823f04fa09141dc808e848b18648408778847f016c30c82ad005e1ef43e092090efa09741e1808e821b1d44b0e4081827649aa033c64900d238446fe8bc08037020400d875d00ce04343dc823f06b2209c12284a91a0109161ac883c847f04343dc8d60821b386c330810d25c21cdc6b08faf0e3507f62dd84df1176175a033c0670036198404081e505a207f4040801b00ce0abc2d383fb1afe360c8bc823f16ce220c22085c30f5a4ef4118423f8102006c03382af03fa169c1fd8d7f1b0645e49248d1716cd07f6040801b00ce0abc33081e503fa0b5407e875d0b4e0fec6bf8d832492080c6d48b672c024cfc22e41fd8102006c03382af0eba19840f2873707e61684200806b05a24d1c1bf8bcf0aa24b8437e862909cd019e44f81fd113e234c6d6808100361d741c08661080e0fec037806703d623dc1cd8245047e13fa033c06f113e234c6d6808100361d741c08639050e0a441cd81e51b1635ec6cf8d8f1a9e18640338dc887370fec2d3806f11a636b4040801b0702101c27c839b028e08fa1cdcdad0e72234c1cd86df0d5d18e61c087390b4e168431c839b0dbe13e449584ec8c7335741c089150522246c31c89250d9e242c42288fd241224ac1f985a11afa33749158ccb0082089c913492b807e4e6a492ce910e4e385a48dc6391b3e1b3c485891b1b15242e0f28bc11215246e421924f2636341248ac66125b200fc122490b9b6a1c9c6e9489f9b5a020444f801a91ef01bc056828691a736b4040801b0702234c70d88d303fb006c330808103ca0b640fe8dad0eba0fcc1fd84530eaa2f7447b8aa7078e360a47bc4350b0a2f94adc895a91a736b4040875d0036359c362838103ca0fcc1fd840100de114c3aa88f7266a0dfc46948f78ba20c240f281311b1635ec6c7888b1bd633440a38d04913f0e046c5849d1b1d0e062008661113e07941f9838111a5227e1278cc50c52227c3728d66913f47b435e8d66904f38e42548e6e8c7318e431b8e908f8f04f408547c3a72619768dc8d16855f0794157865d1b690abe0f282af054636c23aec01b0102364c3958d828cdf112c3a9465d855e0a646ec42e983b6575a00dcd97010236b439c87370b421d7433795a30036359c37187c305d232f432e855125fa139a32ec1e5080a0fcc1808bcf176a1974255849f0f8e0bcc6dc93151b791f1e71693151c951f0e009965120050ba60f282e919420a9c64c42e983ca0aa41598db4803736b404083f307f60ba400d867513b9006e39b866f2b460ba431286210d061b84b5191e500350ba600981e50e721cdc174466f8026079439c873707e6100481f82e985d2382c30886510cde0b3c341466f8cde242a174c60505d11d766cb93cf1b5a02041fd83f308a61d4c3718ed68c8f0ecc8ba46138dc6139a2a8c1e51a96373a296c62108a9120e32882c52a35115637186aa87f335a493a8482872f016c3ae4229816e010411443598e6e59f2086c5511c0502060868359008a2074040424583ca35ec6cf8d971afa3342040c10d06b2011412285a10a5a1f0c1fc80810582561c05d839709d90fe602285a707f658e453780b6810314b4122810d11fa191c20283fb07f20c2419183210d5a03f427988270cba0bcc73e8e4b1bde186436c808087f30914086835911fa18bc3e1852d008a191c39c83f90c263b943e386ad0caa186436186c508aa0bcc68f95651bdd115630c8b77298a220c3d689d52aca35fa1fcc52d0f8604341ac80450c8e169c27b84f90d5a03f41fc8455104f51645bb47c38f860d62317c2ab052637b2296c3590b4e4914122810d06b218bc41382c10a5a01140f28cf70b4e13e42d0814709d914b6317852c904f011405d81f50a591c8e493892d065624a2317c0450e6e169c2d5862f250602ec0fa88270e463b949dc91bd0aad209e2d385ab26f6155c03e462f91fa191c20283fb05220b043178e631cfa37b417986d70f8e13cc3728e81064623da3e3ce631cfa1b5c30e82f31bda34741868061027a0d543e387c524121e1c988825a8c5f0b043178de5096637a49708df68c5f23f41608291008a191c39c840507f61c8c1908ee50caa1b0c36288270c5e0c3468a84b31a324b84693462f80261ce439b89630c2218bc6938d390f7e1f241aa813d1cd5209e1798d9a8e4710141fd84f30646184e35783f98b4e0fec0a3861286b3043432382451b5a07941ac8723113e209c7eb90931b8a) (ReplayFast.packedGroup 6 0x183c126840b0842109405f846711f2255437e91b119823272233c60f2bd6568c23386050bfa0044126801f0cf6327405880fa88cf183caf595a30cc2093c0088251049a007c33c93990dc20c8c4748905123a24442bd8c9d2a8e03ec43980ad0ede119c46248e991d2269c4d1857b0b760bd42eb91e31ac523a6008824d003e23a45f480fb193923a600880230312331447483c302da3dfa662c24d198e16ec10288d505ba1f8446d4cad8162133c07d84ea993b0bd41798f3a8fd732a46568cc5017e109421087eb1939334601180110312093447c8955119e331e0b68cc6993b17f4127860f049a1bf464e894d19970bcc84d47eb8bfa0044011860f01a24a5c37e824d21361fac7cb4cc785e63dba662ccad08b11fae17987ea995b32a41288253195a10246568453049a093ca91820d0bfa0044011860f1af20bcc4a6916d01a24a5c37e8cc38fd63de2656c425195a1144210824f0c1e093466180252b4609341278c9c99871144b2884250842102c47c89551132054c8d88cc1819e21dc3b8821c993b32747684cbd82360c82654c055195246a2659c24f049a32ca65cc4a920bd32ce84a829f20cd32a62108ca90bfa183c37e8caf849e09347f982931fbd32a621284210bfa183c1268ca911f2253437e8cb2995310842fe860f195e32a4af54cb39c7a3f7a657c4510dfa4162656c011003e04c407d8f3281a3093c12680d09953182c05f852d0c1e568c8274ca58022006400f820d01f6014a650c25104a6108c5ae91f10811327615482931dd1326664c88d8993716c47ff4c9982ee231264ac4230d4e2d72646cfcf233a3fbc14b8fda99173f8c804836925b5321e1d58bce98d30d141a8897a983b1a5c47d4be9815a59425e7d4a12b5524be3cf9177125d2ed62df94a3294221fa234c43523a246342344a7182de05c448249e793ce0eb41d588de93cf23641d989a08e9b0c3c3a649e58d2e26b24eec2cd0ddd1fae4b388d102da23ea3abc69711dd1bc60538261059d136e3878a668863077453843279a9a23ca192c3272b1a049a17cc3a3105d048616880251299025e208887f11061e7c3d696070439020e04b8c35010631a4090833317b5048626d8c4f05f2020c634812118ea530c56f8573064a2e7c2de85d7105e45bc04b8c350862346ca9d4325824231d41928a6905f2530c56f8573010631a404b8c35086204743ab900106223d5a26dc32514d2136c56f80ad05f20c940a98a6889b7020c6348097186a10c40908c7508d21fac404857319b5025e0418c6923de2e7c04b8bdb09b6313c20683bb0c5b549ca2987e689b7048463a832514d247bc5cf808318d210cc08f82f929862b7c2b990010d5a531a04bc08318d2048463a91ef173e10cc17c921d138a025c007801709b6313ca6186f115be06542b987a689b70c94534811f010631a48f78b9f0866048463a808318d2136c05880ad18de2b7c2be84691c461faa26dc2f90291025e1928a6905f2487408f89c5012e009c0518148812f0c94534811f05f2025c0a6432585f2048463a808318d2271419c8345069630d46088bdb05be487421591a105fe0c1462782610d2610d42dd84db173e18b4308802705020c9435694c5110622143d687ed046611a456f809b1d3518b60418c69086a378c1e393cb02f62b7a26dc2df05fe098490e812d088e0c9c31684db13cd270e34984ec9367067c2b487a68fdf04749dd45e5888e046c11d42f9a2ca0be40778a6885f3020c63483451821048604185b302420be43a985e48f33111c4f243e3a40213ec0ca86ad051d04860418c690abe048456f94d70b0a313c639870d136504860418c6912b621e43f684130f3229a42d989c5078e399ca938339085a0f8c5cf8345186a4de4a3d85c918221fbc0908c4f085623da3ccc2f915be020c634893f0852313c1de875307aa437a2f2cadf0bca17242e28b9f037e31cc0cf89c285f316cca6b8c4f23a251b4639886d010631a4084c4352bb1020e3cc808305f22e7c2128441021231d42d9822502ce21ec63988338b0a4a92084c2f9173e170c4f182f9173e170c0418425105e45cc8b7837313aa2774a628c3501fa304435694cd17b641bc4198c4f25f604ec12b908302123aea419cbdb1822020c212906f189e4bec98c4083810616cc3a88bce8107020c3ccd4ad14d1020e17c8b9f15be2fa463a8bb505f22e7c56f8be918ea16f4212822502ce52244178831106645cc8bb879906e630d42bf808317b649b48e88c4e97d3476417c8b9f01f230445f3d547124a21b25e7c0bf179e2b7c1e6961a979f2f3ca598c74979f2f3c81c4bdd8b2641125e7c2f9173e52b45348bb5888216f42818c6f176a08cc66180fd18e62ee62e5848509f12ed62de91730f5a20bc44194c50d5a3d0463985690bad0be64e282f9154f10942d98eb5154e08925d9c56919912c2e8b3831e954f446c4c18d36954316f41b94a738b761db63b691d094df121434e462d85be0c848d3862d05fd290e417916f255d1e6e2088fe683c307843cd844c945f047cb0749ed886a27ae20695f093cf009c3088ce693cb17249bc801308b927764ea8e8f28a253124e3d5390461270e293871d0ada1c347e349bda3464dba4d9c3bf2719266e0bb8fe4931f12ac1fc409d81520274013498b853a4b9a4c2c0310956016caa74983818e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xec414d82a716ba00944e286e320d50c4e068896b062625344bf8333113a258c068896b129a1aac2098929049e0f14399c8d12a4d19f6127825106460c8435688a0862729c45da831312d1182e68d89d486270c4c06883d50c1603444b5968712c61814127860f0e661c6c3878ff5061a04747aa460b81a225ac302801104a20064307801f0e661c6c38784471b52416c41e862f0ea90c4e068896b079e25a433e896725ba1f948b7860b01a225ac96e87e522de45cc1ad842f14e226b41898962935b093c35589ac8c1703444b5889d2d0e08643058447291a24a25dac6050c1e1c6caba896894e303444b583b512d1279e128824d01e20bfa4f2c035246e096a4e5c663139526f61e789af260e237a4dcd3b909f126b63a28928934f16242f443138e1e0c4a4d1c443194126761a8833d130d264e06581dc92ff59dc1a5834112d525ee2c192308c1704c430548d9878e0efc46c49798e1e26ba483c70f120d23ee47d89a084a72474129842112d5119e2118291049e1a1c2218b5d19420a342334955883e0ec422648fb8c5e23ec4d3892b8ae2397247dd5c9114d18be47d892b031618ba46dc3c7076a236a0c5c5fd0022008c307824d03164d42317c8fb0c5e229a495c8a7086a0ea44954951877e0ed44ce48fb906623ea498c0cf042d24b6a5087a8923b109c129488786a2221a317c62f25b5244608e92de8c17182cb43425384a60934670837e91f7183c3028719114e10d44958435049a0ed44dc870d28fe2ed443f89690f3e3f841788d6291d316c494d48d18fca45cc8b78744919f1af44b848a7914e241a462c5652719229e1da87ea8c5b104c1df862c90cf478494447eb885e399a17ac2f505e63cc23ebc35b28f51d5e2de92248e9b10444de474593aa5654a62473391a225a498389288e4725e419689928d8716f46b946ab849e09442238cbc8cfb103420789668c5f29c464c460b849e0944a414237889a219c3994219843231a444e8347117d086645589d7069225aa0c4c9e7133a26bc1de88da824304844b18987068e2662090c12112d60cec4bd4121865a0cc44eb40d18c1e0484302871b031203442218445085a093c00c802304320f2c1e681bb0e46170c3058951119e1c3c0ce8fbf061a0c3c11b460b849e0934387860b11aa06747dd82931f7d182e127832b04ea23440ce8fbe8433093409083eb2cce03420c4c0d102420fac129824d12d206244ab83cb26d50626221832b13010346090844301a206244b489810656255a0c4c5fd0c1e1bf409086050e3603442218445049a06244b1897f12a2095c3879098831317f430786fd0432249c4a68955040e170c20e81888433093c13a870f217503460908443043226044ce89690cfa18142fe824f0c1e093437e860b089e57acb2880d12c6219ec058862e81a357ac305824d2a8e1b8c43686ab22e60f0c74788db01a222a2355d07305e6436a305c41d049e093485e8ccb061e215a10cc121088618142fe860f0e361bf410c897f075e1c3c86e844f22b908662fe860f0c161bf4090860f0c0a1c6c127870f22ba086422786e12bd5182e09084430c1618142fe860f0d861c6c37e860b0bfa1aac3a2896313321a5c8094745849e1c3c10c467d8242110c222842d125224c449a892d06b60b7420e832f1126034446583ad0e8a1c3c33e4745883a1f341b6816d295a23ca33ed16f0faa1f6c1d085970e9918be090842d0c5e25a419788a88c5f19f4197862f12cd19f610388a7113a221c38787d68c5f585446840d1815a0342296c2f30e811156387899c83130b743f041218bfa183c09083f303121bf422a862f08b21d44362801b0922182c127824d1b9e37dc17882f319f23a2429684e31d0638d431e87448c5f04841f9845908aa06242fe81210c161d3c355862f0bfa183c37e8e888c5f17f430786fd049a0bcc6e74455831217f430781210dfa182c74b84550e9e1aac4bd8e890dae39aa22ac18912ce25e42dd91d110da45bca1f8968831345b431781210312048430786050e3617f433e824f049a11546ff82931bad115630585fd049e094412686e108aa0c8c3ab8dcb1b62374c187870f13011d5e12782931bf637bc38782f312d118be3ab862f02411d5e1e595ea8c5f119c0c4c3f32cd20f341d4818888cf093c12692c50c5e37120c4c94d119e255c20e9562824317f43078ca90fd6048423388c50842109422888e90dfa06243ab82cd195e33423abc6930dd61d5c7cb89e502da307449048e98fd604844628425084211442338ca907a217f430786fd0d261814008824d003e327407d80af0d021bac34b895f135a095c65948c588ce32a41288253081209341798d7888cf048412880190046094c23383cd084223444b48409041e24a40dd8d0688cf04843f585fd049e004412880190c1e094c233840900a6329437e8147064254646fa830d1a49119e2fe860f084a114437e818908ce25341e88cc28313004401181ef0311119e127824d202d04863f58ca90d2618142fe8011003e114c21284670242231433d8cad0cf923162108967084a231447d4121849e093409048c5a73225e48d8886d22de52744b4446788a6108412782510c1e09342338025017e568c46286e1064623a4195897e91d3095c12683c120e52316126824f004a0a4430285fd0cf9119e3f58ca90bfa) (ReplayFast.packedGroup 6 0x412c821864f27a23b5429e8fa9269a019492082f305e241442728f368f63187c01e83971d9e00d481482931b4e36a481b81431e6e1ec4648823520a20d24272895520a6190c4828cb9094e412c821854127a125560308f55006a21c627990288f6301847aa803520521ec48bf887111f713cc8294871a06e01847aa83971d9e00d48148293120a4b9c2538065208621c47d4406180c204f481b4061872e3b3c4aa8f37007e01841868035205201c414990371b6e412c32784c912b223ec11a87b10f6a1e1c3e487c706aa030436286d720a209dc31093df129e484401348fb806a40a41cb8ecf0992193c17988fa92b300d481483971d9e1324038864f01fa3a824aac61f05261ef61788135018627921cbc3972032187c1499037028a26121cbc05b006a40a4149839720961ef49738d3920a625362798f548f7b00bc3de9209126747ec648892d9e6e138c8284397805e016c149892d072e3d5418689610ef21ddc904917f192209ec82885ed09c64e4479b4397806a40a42799037072e414a496c03520521304312864f00b60a4c4968f5509e640dc8298145096a4b9c82187c11a8a3b543be8f7b1b223ea2496c92d208612d481b492d827200d481484c10c4a193c01782931a8a3b547bd8fa91b2207243bc8df92412414c9858c910dba4142490c4ab206d00d601a89211d9e127c81b4921806a2484494d019092640da490c03509224f3c4904035925200d47674929a06e00bc493c1451a79248682586191242249c767802f1ade40da493c921006b00d481b4921a096127481b4035852600d465b904a8fe32ba46df4035852600d479b85910f621fc46ad9019099e138c8288c9100723dec48ed3ef20ad00d61498fd320a6381480c84cf242e00d43258c9111f7414482b86dd27bd238e36c88e283c723ec48e806d273e078c05b491da0520a4c48e82cd0712410c2ac852b17c924767d482931ad523ee0389079016e0b3480388fb1f520e4c531891d20a613cc81b813d1ea9247681b890585263f4c81483971d9e01c436886430262050c79b803f11ee4064830904b099241e405b82cd200e23ec7d4933b0f7a23fe8f38d5a91f74b340f1c1e3208623e628e8f7a91ef01c412a8273245e130c82580b9016e186442e82d103d201947d44397828a0e5c94088a291e71b3c31b824f028a12dca9988490cd640a402c88471f521df44c180911ef6071c0eb8f430a8e410a366c6370d9a0a4425493c3108a479c30b8cb91ab600040188fe11d9e0af442e8ff487f31cac803422d87f208b479b89831ef5186e26584d120323b3c30d803100ba0514aa7483d878650cc41e48ef847a08ec2ce897491c70aac6e848dba12213aa46cc3bf064523462da8932919f05dc8cb48bf80b64d52454c3ad27e5228e02d898a9143108c79f489d893a4a52117c5c3045d22660418b48911b07946e941cd875e0732443c95d2581216621488f685c718e417143ff87fe550a41ec41523211b6e20f95b2855b0ab4667437583ca0dd233ec3cf283d13d62e5959a88cf290ca2e43b185be38fa191d07f0bad0c4e078942884ef0c4c13b83230846094412682ff01f20944126842305fe033c5ae8693238223fc4f3888d192a0cf4490432386260944126832316ba0c0c8b4842b019e23ec1d8832712190ec647d80cf114e0c9eadd8d62864709dc18983230d4e0c9c1d88999133a228a1d8c339067622fa193c24d04a219044f388a7084e23ec193833b11422712193c24d04a2190445388a113010c8e34983130cfa0c4c128824d05fe0c4c215890d084e572c4d04277862609dc19383b108ce093c128824d064625c45ae830307d610ac0678321121a358c3ce812d09ea13cc7d28938864722ac3538693049e094412689d7069e256433e82ff07d610ac191890d0d5a52849d2885910ee1dc46b181430db6198416980b3139519f606780f9238224321d8c30907620c4a233c24d04a21904355890d1272093c12688ce864f09dc1898251049a0c9c23388df0cfa1e9443c93a50d2645a4acf89a08cfb09441268d631b12033c8cf89a088cf0c241d8c24f04a2093434389a308460de4878801b05fe124427184f308ce093c12683b1194e36c44718ddc876336f44718e20864f0c4c1278251049a0ec4221842306f20bfc127812d01f20c9a1d8c27706260944126867d121909de1898251049a0ec444c82770752247446c4277913a20f41f5842d16ba1a4c13b483d913a085441e844b049e094412683230d7a22a434993a510ee1dc46b180cf05fe109c47d8d89110e23ba454c24d0606033c91d8d62913b094412688998cfa229a41ec251049a190445388db0822093421a889c87630c4c127824d076220f43558899086a22a41d48be9124e233e49695ed0e8922a6208824d113b1134a5087e69133093412886410d56093c47c88f317d20f3c1d48905081a1cca41ec3b1049a20f444e88a7082222641d48bcf11520d444e248998c0a17f4127824d119e0d44b188898919f18142fe824f049a58c44af48a18822321a44ec24f049a1a9c4674893879e59a241ec251049a19f621580f905fd0ec6128834d069619f445f8413076247e4449467d84a20934320867d0822229a33ec24d04a2190435583b111e610d4a5087e712aa24d2320c42b0c810ec61a6824f049a19f439983eb0752)) (q (ReplayFast.packedGroup 6 0x1ddc3bd878324121e1c3ef903701123d544a580810216142c2f6833104b5022612789831e6e3a7c9f3406181123fd412a902903c6124403f800308e240dc1048fe100c209e403a8079200e3d544a58fa9113a49a4600420984aa40a436c878c8113078c044877b0fbe124481b86d904110226044813f806a3f82044c089054a078c24880030c660ddc45f8f371c1a40dc0e394228113078c24890070cc201fc001813f1e6e08fc01581e309220954814805d1baa3f84030807500f23d547d481cf011104fe0f1849100060a9c12a813e854f198403f9007047f3fd416b823f050f3f8412cd40120ad04fe8149007027e018403c8286827f40a4803825920a618ec15c866100fe3f8416c802f1eca3d54040903680c30adc12a90290c76093c0f18491000618cc13c900700c23cdc015813f24d501868148061050f3ea40e782b70c76078c24884e3206e414495b890a80c3000c027815b004e0a1c82181e700c10a1e03f81e30cc2157c26c4259856e096213cc2bb1d19096602e90371b9249f430a892c84ab078c25f904300061cac803946120ad078e48e800280c336cc9134039806a3fd2002c291056a0da2001c0391fc218cc001925b000a000c01c8fe100c2035622d905680c74a347fa406181aa412a001c0391fc2000c7aa80051ef63b3c016806100c640a413c8ecf1fea016c82582b7206e0514046877722fe20d447d40639d9e01847fa800520963dec01684a5124e40da030c0052096018c030905280c7018c8288005209600e47f080031eaa3dec7b282bb200e21c415b84a50c764adc769406380c6075e829905b107e415a031c0052096018615b8f7b005a00e47f09037096e0514a99902923ca0aec803872b1aae410a01cc0031eaa00148258f7b0072018c0f1905100c2211490491fb09c63cda030d04b04aa3b3c82582ab03ae13cc03041e39d9e00d47fa904b055600e436a8c91241221140eb8bc10c6e505c82941d7896e40da031d04b0c32018c3da9209109621140eb90510daa0bcc0f18255a05208061ca903683c74144279869b20a5075e15586190c5640dc6df855b2051018e155893280c3414c31b86cf1781000e0018fe1000a412c1558f7b0072075c82886d51922482442280611d9e04e40f14061800a412c031863b1782128403041e3800a412c0018fe105563dec01c8c910f6e1df436a80351fea25846c88d6d09723ea48148d412085075e0018fe1000a412c155861909c61ef479b416d8db240da031d02900a34e2c82b4003800a412c7bd8003000200cc0168f371d9e014407e82bd00de479461f93172052414432b90531a6a075c42a84911c25000e07e80052096000c767816d057a01bc8f293172052195c031905303ae12449b189ff0ffe3cdc4288c3f1a6a41420ebc2bd2a6e196c0a7416d80063b3c002904b00a33fd469c87c110023434814889d206d000e3198051000a412c7bd8139056e02240ea81c9200e3ea40018ff51a721f043be956b29ed000e15d93f500f20a1c98b9029061218d4252800281130adc4a98ff527e2022481491e5097e0aec06ac3f9208502269f88491056e509c3bb924f00ae4d8a002cf7b000a3d540eb902901123fd401a831d1fc102269178ecf027200b402b85f1063a012c7f08f3705520bc4061808902160c246b282c3200e078c6c287b3284d0226061802d0f121e2c3c192090ef6035412c816d0111075e81b80051eaa018c3128f7b027a0d5c325839703ae08047fa80351ff63f82100c62504a9075e7bd80051eaa018c09e839706ae192c7678151005a127c69e8ff503ae080480382b303c63b4c04089fd0ef217b40fb9209054d080616193d683af00140a88ecf1eaa04f47bd904303ae08044fe8fe11b7607e21cbc47b0922133c2658ecf208600b469e81d71fea022c3bc87772412493c23f847d0bda14ac153c0792432484c8038fe1054e4df21abc0051909095616293aa8103127c04040059ef60014039806b00ee01d47d48ecf20523fd401a8fe1005a0a749198356800b00147f0825506af0d5c8214369a642401a12ac0051fc20c7412a9028863b13049f84255800a3f8412a8ecf24263fd414e8f7b03ae00b402d84a325ed095626793f0800b40dc7bd80351fea00e431282552086132c9948ecf05520514aad82c3200e078c1b4932b00963cdc17882590f6a1edc3c2877d000909567bd80351fea095418e82011d9e0b1402280b88403157c03f82a9028a12d40eb8a3313fa0b0c100431d8abe3dec12a80390922133c2608ecf20520aa40a281d700ba242ca998c6b0ef2414c82892091eca0c7436e82c322be401c4fa8a030662361212ac13126523b3c0a982a90096138c2f8905120521874179890283c7076c0ea904325fa3dea030d04325c2415a01ac03520520e5c7678061203248bc82590370db2078c7aa84f320a60c3c12a8131028e222c79b425580c240641cb8ecf006a40a40f18f5509e6414c81b922f20960114261807104aa09cc67b88f70966410a0f1c3971d9e00d48148061203248bc82590370db20a4c1868d3911e204f43df8f370f92138c1aa82f320a1018681b80611eaa00d481488fb00c23d541cb8ecf006a40a414986430da2129c7028f37007e051c830904b0992078a253c6d10f6201847aa803520520e5c76782931b4e36a424884a9094e) (q (ReplayFast.packedGroup 6 0x3fd401a8fe100860934015904b0c7a015c00190190db21a340268db71e6e40a47aa8147018e09c417e80712576139442c40018056412c01d8ff50c7a015c00190190c2e1b543359565108a210c7aa91e70b2240a481b92390002217447d403b80ae000c80c806f007618d402c905111623f8415e931680b300ac825803b0c6e075a01dc02b209605b401d805700064064015904b0c2e417a01dc003203200ec01e8f7b1fc20af412c40578056412c15b82ab056a3b3c7f080d5200d00160028ecf00064064015904b006235c44228779000640640028ecf006200ac8258617056e4d5c4b090531eaa13cc8148dbf206d001601c8ff5000a415c037966d262d001601c8ff5000a40a4015904b0006406415e8fe111fe2114100400580723fd4037802b2096015c02c82ab000a010c7f0405980723fd48f2805700723fd403e802b2096369c6d482bd05823f8480380591e6e40dc36c806120a613cc7aa8541027a018c406850a80c7000c80c803d0056412c30b9209245609747bd836703e2087c0c640618056412c00186cd203101660018e052031015e821805700723fd4160900700561cac8254057807247947fa4051808243ec013815d0aad00e6015904b053e00e48149037009b00ac82580032032185c3f84039809a00e47aa404d80064064015904b1b6e40da01cc02b209618f400190190c2e13cc829885d0d9e000482f402b80563fd409f804d1d9e03540268ecf00ae410c9b88fa909a200e4028802b1fea401c1c9829b17a9015e02c80571ef50166001851d2031015e0288258807300e4028c04d1d9e00ac0408ff48073124401c8fe10c4e014496a902880a3000c494404d80563fd40019019009a401c0288499095e40a482180351fc2189caa640518006406402888f9009a401c0158ff527c604fa028c02b1fea04fc0288fa9009a401c0158ff500b6000c80c803127c60b247bd81c9053a023c3bb917f1146415c8299115051a3cdc237905080a30134803904300563fd4966902900a200e47f0862705920a7445190530c960a3434090510c3640da028d043259a40a401592591fe901360158ff500b6000c80c80310542015c02687c10efa20046ef808f2086073c7d492cd00a1015e0018921203101360158ff50006406401880591eaa01346f88fa8809b00ac7fa805b0542000c80c803100b201fc02b9029129602343bb8787206e3d5401c8fe1259a01ec82188f9049a00ac7fa804d02b6009c060830d0f8d016602b902900563fd427988a320a5015e01c8fe1049a00ac7fa82a100b6000c80c8031105235447d4830900b2200c3bf8057011e02347bd81c7026201340ad80610b4e565a030c1391ea90166015806280a34a348144039807200ae001901900a20b1476789210006406402882c51d9e00c41619007057e3f8414880590ef2482432f823520a20bac015905680b301647bd8003203201441628ecf00620b0c80382bf1fc20a4412789610ff63d547d489831c0a3cda02cc003203201441628ecf0586401c15f8fe1206e018425582ac80af12647694051a4e63b3c001901900a23dec81b84ab00c2016480382ad1fc2015c03a921280af40dc939806100b2401c76782b300a23dec001901909560ab47f0805702a227cc6dd81f680c340dc0a28ece80b349cc76792191f52016400190190956015c0288f7b0076022c3bc91e720ae018479b9115048a3f82030c003203235a4abd8fe080af49cc76780511ef607540e4900724323ea2028c65100a2546c7674051850e0aa481b80511f5201643288061000640642558031027602343bc91e70489014681b8651049e000c80c815b243201e4145900724260c241598fe100a240a4966904303b6015c7aa8983109a3cda02bc003203212ac01880570276263c0478f370eee011c3c39341004d014603c92131fc2486480382b302b6000c80c9037095600c403f824f08f601744c7822d1e6e3d544a5804700a2023426a877903ce1fca030cfd51ea9014681b813b01fa000c80c84ab00fe0544519402b9a22416a001c02b1d9e0184825800326523fd2001c0510006018482592fd208600ac76784cf011243ec29585591f5200d47f093e3200e0a6c83a408980c2412c0158ecf01030b2c09f406180c23f840158ecf03c640dc266904309220144814863b00060204421924f05f622747d48f55006a3fd4127898311c63cda040c0611fc240dc0288395205101860f1802b1d9e000c82b8c8f06fa50048b280b30319014601580511d9d00ae030904b01023f84015831d205100ae0018061209602047f093e3200e013c0448fa91b763fd4150805b048e4bf482181db049a059c6d284610946042c7aa898300263cdc060802b28261d8c174942b0ef21ddc294878322fe4c041c8838b02b240dc0a080d701b2106c16e83e8821702047f080612096000c0448fa91b763fd497e904309464f8c80382a103b6360409c941b0f810226001806120964bf482180811fc24f8c80381db00fe06540ff80892052156429588411fea0afc1598aa88113000c030904b09822472040c00300c2412c312804f01024fac81440818552000c030904b25fa410c251805d08f600bc0408fa90a56074442d4081806a3fd4127800300c2412c97e904309460174017807f009e056c90c8079200e009c6ed80c10ef2) (ReplayFast.packedGroup 6 0xdf2192c32506d10df6386947f0b7e55c21b4c36906fa0acc15a838b072e0e6c9ca88c72a02111c19c8900873723d4a7088cc872f0acc15a8397272a0e461c88942872f24641c8c56505790e2e1be82b3086a0ad41c583970722399c1da89ba872f10d473383b5126d0e46159844b0bd21d4c1c881b311ba0e561da8e668723121434e95532402145428b86e12c6604ec23a8126871710d4102846508c616fc3c095d286fb0acc21a82f705650da615a8895064a0acc15e85790aca2224459929b0366167c537432585660bf62af82bc857f117c23282be85670bf417482b2857f0afc689431d88be119492f939285d3117c232939310e6205c28f855f25490ace15983e50b2e0f8439f886d22de0c94111943f12110ace15a82b311ea16cc4bd831d12850ace230822306d20acc2df891905d2160c4bd91192546167c95592c286d315942bc89191a5e231a1abc74f2bc10c9615a88f50b6625eca3f8942863b16fc2b282b285fb0bf4186c9cf0b7e0ad449d846508c60c3448782050f1e3d3a186c70d0b7e119423093950abe47bc29a898923ba2204a9842fd890a25ec15a893b0b064e54487859f1d16526447042fb88ca1184386853a85770aec07e82330f5a220cac28f40855b1704589856d0f56477415642f7878e399a17ac20708ca118c3c782f190da256a15ac2b525490bae057814a85d3121448c42e38b6225ea162c2070b860aca15fd4470f410af622f846524be256a15dc48507c50ae62af82b788be119428f42b58b86157c10382b388be119423194470b350ab62328461033e14da153c2f706e90a868b9916f0c150a2e2b991d10fba21dc2ca88091ae50a1e1da83b9075e2b3213ec077231109e610c8f5b019909dea2a949c84b70d9c37f900484b310d42098e5d089a1ca4a2682e684ab173c2da812704a60fec1f9845d00260892129c20d119216ba128c6a723a9093e2188c58849b141ca7e4247848e05c40bb8a84848f2ce40b78ace848b051ca3e405185560972008c01100a108fe0088982813b004404e42358022253a116c0110f31088e0088aa6843f00443d7421980221fe2104c0111055004e00880128403004447e41e78022382a0f1c01105c5076e008908683af004437941c58022227a0ddc011104d062e00887b8831300443d1416d802217ba0acc0110eb9050600886be827f0044357413b802218e2099c0110c21049e00885a682430044093410b8022101a084c01108010346008839a811f004427f4061802209f2013c011004d008e2d880ef2922357a00fc22104460fac00cc59d08b9004609d801104ee0cfc1a0832b1156261c20e86ab127225e4a268d1680230184047801f003200440688251049a19043558121027e09dc011832d131a15ec72e40238ba21d5413b841d0c0a183c126871b135e5274387887f213a45dc2964011811e006400f80d1049e09dc1758219002222ac1978edf130d0046068827705d60044128802302125a1c08584470b760c94356874b10fe00ae8bb95468033007c04780d1003227440158109116d00ae128824d0c821aac0154019803e0184047801902660474b07413381a2094412686410b66172409985e6827f093c12686792a3904ce13b86ab0242244437095eb075204cc196841311aa558c4c04133883a04ca00cc061011e007c2d980d1272a09dc1758219003204fc1f5822503e6050200cc061011e03442d9801f0b92179c13b82eb043217f41278011003209340ac897b265602dc30982d282b3018404780d1003e09dc1758219272a056433c858e82b30184047801f01a216cc2e485e704ee0bac10c9395049e004400c824d05a633dc26684c7049e3b7c27383a726d905061278019049a0b441678679266a4e5209fc5c9049e093422e929b1cb207ac167402b8e46274200fc061011e034409f802b003e24e4465891b1269007e00f83a90882399c4de413f811e03443078605049e1c6c0008455083204fc4d7893512a21ccc13b832d130104fe302860f0e3600042fe86fd049e0064011813f20b205043aa94e1038905067f9839f1f4d04fe1278019004606240dd83d51f3d03468b280d0811f023c09dc0d105d609da047c08f027e04ec31788df2932243209fc13f0c5e2434030841f0282033c6b187a510f21cfa0a0c24d02820f3c1298be905ea485445541418bfa183c12686fd1fbe3cd41788276827f1814307871b0002241c09dc24d0eaa3f8c13b82f105e6470209cc711000104ce46f940d135d042e21a88ab088210fc49c86ab130d04261a2827680c31814307806081b310a449f40d781de16d42e7811d12ed03562b8953a818303bc98f408f914e2432045c3c10e0902262dd8062810345cc4a2401f8bfa004400c860f003e1bec469818a80f31ab4a4240638a0e4cb2030c9570e360166387800080af51a48e8404da2e62a8201cc70d000100de4ad810910d900d6a2692ae805710a44494005850258ba001c05f01861d92000c02b2096000c80c8001095240da000c05700023b3c0019019006200d4423877d12c23d5442291e700723fd4002802b2096185c81b84d7006e13cc79b88f320a500ee729845c806b00d482880570056412c001901926ae075a01ac0570056412c001901926ae414c0008ecf0c2e1b54335863b205240dc099894c800340dc00090510076)))) (q (q (ReplayFast.packedGroup 6 0xd145bc44bd858a13fc2729165097a30e459788b50a1704d40a1965e897b11040808339097913fe5d1833917091396162847d08bd12f66f3953a88fb0d145db445f97ee0ce460a42f985f22eb4577930718e10be625385bd058a117c17c847d15e2141c0318cbf156d11f6162845f094e0be423e842521fd11f6afd85bd058a11f403184cf16b10be617c84e5097a2a1a272c5bd2b7a2adc232c57129fd0be6221846505be0be436144cf8afe53fa260d1d1167512ee8df883088bf0b1425d845f097b459423a8ab688bf117c16244bb894e117c5438ac52bee3a3a22fc45f094f2a6c2bf95071735117e253917308bd129e74793f9186111f62dd8c210a0e1764417917327f2303223ac5bb08c51196362846508ea4c1c00f841d088226dc2bf953b2002137c778863f0e121a5434c883b109e3d8223ad307181911be6f086c288cb16ec5bc8463883a0f8a230c70f1735117e41786c288ab11545fb8341178d11561978335177509d65bc832f17090626606832f1861038613a90be803355a48c594c30306167c070816d00320fd40b2818888631cfc8dc949c880f05c429143fb8b6232c21f4c0e302d90f961e3832287c71cfc8f089e2878356bc1cec79f1062278a1bfc7e704b10df636596a686d3488c12c43618882081c8b9916f073a1f6a1afc413287e459c96e4173aa5e05cc4ea42f58f3a21b487e93a485d31d3c39242c594ca0ae638e8058855b10ac12f8e1f05be3ce48d08183079e0e141bf83f506be0d843148d4d0aa216820b9c01f00be567c8d892db10ee05540b987710356358c3b08792822b02b40a6401f822a16ec00f846508c608142b88f5883035314ab789d4822b007c156811513a60604475857906f90606156811513a606042e185bf128e27a4b1f940b05ea22e20c0c2ad13820ab408a89d3003e0ed43878b0b29450456156801f08be119408a88eb02de060445c81dd135256bc3d088170571060600f82ad022a23ac0b7845f08ca060440982b98af214820c0c2ad057258f44a34115803e107c156845f08ca4b6cae5873f02ce26a443983cd03ba205c45c851f0abe15d473d89e0803f0ab40c082e9128e247c08a85790aca23ac4f49501003e0b1422388b913a60bd619c899485d3060415685c305d223ac16282f513a50ba62bc8114858b0604156811508ca118c2b289e91a5e251c10385c30f0221fca4689c0857f16d410685cb177223442d781130232145c01342b9840e0afa15bc4450b9a0f043dd425581c603d4013423b9eba03bc2da962302f608ea0c0c5710229007e00f9503030205ec08741df8e961ab47a041238246095208ac2b703bd007e0d995012a06007c1fa83eb022a0894aab8218856f16ec15b41df86d20ba415689e903be0ae416282ad1a5e23ac1dc89c083bf0ab40ef82c5858a251a0efc2ad0b9a0f940b383e913a634bc22288eb08ba06541f1879703bd0fa621a83e502ce104c22687e7102a0f8a1f2c2ad07d241b44d442b5881a0ad422643c1847e117212dc3c304b50e96ab481268717145c0db817f27890da6156891f2a0e242213cc10f11dd08ee11383eb021e08ec0d8827902d9043e08a810f004d0c76223812104750c3643391d085fb01c49dc42bd888a006498e42b7856e175a15cc2ad057a274a15bc2b710610ace13a83a4855b0ab415c82b3061a276c2ba838b058a0bf2186c56505d30ba41f28368855b0ae4156830c85fb2464111894285d3119423084630b7e1c3441142bf88ca118c1e042b985d20afc2e283fb0572204c40b916f10e60c7420389150e9e248c39d86c9298a0bf2203c2bf295a0c7618e82bf254a157c4478223058a22521fdc2b91032201c1fd82bf0b660c74952855f0b8a0acc22f8461295a22bc25d8663194623021fdc2b91032201c15f92a50abe1714159845f08c2244c25d89150cc61d3c49142b985724a921f1c45f08ca14821f0c92512890c76952855f063a0f8c95285850abe0acc463891307f60f8440282b7902a0ada1fdc2b307c6244c95285b1057e157c282892319620b1447a43e3857e16c498e816722ca088c95285850abe117c23285211032205c403887307f6101c16283e2880f0accaa3897287f70afc2e282b30bce1d3caa3897d0a0a25ca15fd2a50b0a157c156845f08ca23841fd851f102e21cc20389d9057e243cb32954712d9101e15682b3139a141445693930e7e243c205893e8803123405b43fb855a4a944d884610e1e0004083901c87c723342c083e0871715d418e42fdac7a23d215ac6910a490ab6156857505790ab615982b512260ab417e949a855b0acc2e485c51282276c1568f0d07c50ad615992a50abe0ad447285850716276a011d62300450fe60259182848716c410785c7048604b496f84f90d8228d42a6801b0b5d0fa622f846524be47421f1c8e529ae26921f0c45f08c2021425e43c18b861e3a1c8c71d00010c9604281e085f7011403880b6856b157c1be42b385f60acc22583250d8a0f0415a83908783160ca49439b87661d32192c2b505f6252419282b3056a0af42af85650af217a44a188cd090a02bc7a086e109b10bee192811d05f60e5e242927a85f70acc21a83250fde065417d89bb12b61c3c436955512210bee2df947f104a0bea1c5c43506d10df622f846502de26ac9d041398e3a04e21b4c46508c2) (q (ReplayFast.packedGroup 6 0x9d616280810032050c026827523de16ec31b82f3027a119430b8b0285e72c8c09a8b7884eb110c21291ad0dfe533438e92fb00023f7c30a834105e637345eb418983122eec1a48bec83130d3c1a08c20809b013460f832f1881013602683fb031204d413a43fb96460cbc5974189831218bc597418988aa11148b6832f180609dc0c4404d88aa10948d7804c864f0c9c621834917ed0c9e19e856c852b166c5ac414380320204162916502862d5c14a8c4123de18e214ac423066a2fac8d78bad1d1e07743d491b518b9050e8b2801901020b141fd94bf23de18cca5f8423052a141c0a18b59064e317a1fdd1650032020416283fb08be04d430d8b2e88bf16ec2608b02826b16f42208ea31ac6050c09a968a87f7194438e82f18002181419a81218e1e2f5a00cc01902420b1417883fb16ae077462e8c710756195a1fdc5bb086a0fec751850b1ac60d7e1af8b4487f716ec31e42f18032048463e8b4d17460ab620f84bc824300641628121055a0bc41fd834516f2307c2de835f18190fee63e8c15174616ec20e834109fe11045ef8503027a31dc11986790f5250249c4431d8b860d7a178c2ad07620482156c2c508fa459422f4121842a006404082c507f61a542c6853b06a20d2c5d78bed055a317c44c807987561faa00cc2c50d220064a02847d08be184c19c86a7188216ec21a87550dce01e41784019a3de006201dc44705be10ac079803b063a04847a4816c807706b40bd803a80330b1400c8413067217f46204019858a11f4040801918291a561a2834918fd1a4616291ef07f516362c68c1487f71a441fd8c388d230ce419e8c7e800b023c35e812b000a531a346c571208119ae2fc93968cbf38cc30a80008cb71c7430280008caf0d6cad64651884646ba002c005011d0ae615c8c648c87535cb0d40f3885603ca31ec35f173518ee12a91da803331f400c8c6504ee314a31ccb572b7a2eb231bc5bb0bb220c4a6c84ff164518ce16f84230d4e094418080f70d7a182e9c48d430d0d130620f83e2852b13048df883105291306581905d098114ee63e82c518fe14ec63e82c518fe141c8b2860a8c5f492c5fb404d809a2e145fb86298b7a118a026c04d09cb107c2fe404d89ca41bc026461dabee2a82026c61d23a209dc436804d173518765c8934f1895186e0808617ad3a080a30ac70f1819184e5a6841f0bfa31f21f4c5cf2c4616d409193bb07d225da308c43d02020352307d177294246c412f8b908c172d34290c5710a4118163878d2a8bfb16ec1f145f18b7a1dcc55040fb81f61702161c6bd05861ba2040c0810b4f0ae456d459186a20d2c5f644ef84be45a2040c08105ef10d417b416582ca009a267c9b925bd0fee1a88c42803f1d4c7ff4003803e000a1b4c01f09dd002600f8008825b007c3e54081825a0b141b48ae301020fec3a785ef0b4d0fee57883fb150e133c7198ab6899f0fec54391ef2b7a2a6a1fdc2231536459455b954710da45bca468ada81030da4571812d058a2b142678a870b220fec0408a9a8b230da4162812d15c62b1457884cf150e4e4c436916f1f3a2b6a267c33d28be2bc21b4c3690b22133a2f7c6bd0bd217ac26286e88bdb4e1c0de45a78b8e169a2c8d4990b2117066af881d23d10b0e45091f50d0e0b0cad845a78d7a566c374827d0bd51646096859107f61d3c2e385e90b4e1af4acd86e90bd6131413e45a79606170c22085c70b620b145978e8f0f5a220c3a586ad09fa17ac434800d23d2335c9ff459b86922c8a2c8c59116064c1c5a24591858a2d648f7833d165d02060408e8e899f0da4a4c8b4c86d304b41b484cf28be04b4162859122ca249443693072a8e30322c8d165175e0d245bc456d865e3082295c86d0e7d148eaa38c14899f0da45d1930718c90da6096822322ca305420e822306d24dfc1bfc70f18c90da611183b918c90be690691e8825b148c1b482f9058a133c1bf82f90a5604b4a0282c5068a0ce4b328bf6825b14ac162837f025a141c2b68345184115b6209933d0d2615462b98ef0825b14ac0968345058904b629582c505f21544223812d0ada16361a88c208adb0b7c90196a68aa30b141a882c50672310a295c2c506fe0da417c852b280a31fc8b2853b81123052295c2c506d214ac1b4837f0a6f16ec2319665182914b635695908a5730e43818c7e86ff0da416282f906fe133e571833923de2b121bfc369058a0be4267852b23de14b419c834b178e27b4614825f29420dfa296c5bb1a261e7c4188de70bad14ae5a683390a5347bc59744cf8a5247bc267845e8a532d341a28b2286d30da4291caef058a16342bc81dd0dfe4102267c5bb099d148680d939286d30be41b485712a0e2b6a1b4c369084a11142b8858d1b26519a1cec39d1a250da6a4c836889cb16ec2318b2286d315fca838b44827f265c09f42f985f20da45778bad18fa104c3238c70897b16f41f1436985f20b142dd84e50a420d4425e836915e112f629082f9058a12f429486bd068a148c55b4529858a0be427285210b760da2291c7551b550da616283690a461b0a1b4c3690bb1148e4179173027a2752290c2c505f213942dd8ae30a4220bc6b94521a2e64fe463244ff8bb200ae015883089cb2e8c54d84e509fe0d2c5b444ff886a13fc8b28b0289ff104c4f58b9104be2e6c1d98bce89cb) (ReplayFast.packedGroup 6 0x84475785a081cb102472a80e4843f1a9c3a8415f8b96087c09591fd0aba1bd48de815f0d0d03962c980e4843f172c8fa83790d82589c991855c82bf47f443e855c81cb172c2a986c90dea057c38d848b0aa902aeb1b924c813702ac04d83fb043e1b4c123806b01ca0914b1b9428848f0fec369809b043e532405585d1132612143538f410dc2135c26c85570b0e0f5a10fcbb9015506d624282ae81cb172c2118d2f0c2e1b7c7d940ab8b960fec04d81b50156108c2e887511326039479982012552003403a82470a06599410f42478c121b8c37095c110d20c0a10fcbc516ce187458840e58ba20fec04d81b501561d444c984231e663b1410080e525520a7403a8fea8403111469783d708a5078e2fc868483b31b3c81941b5813606be37785cb1e5600fc92180b881cb16ec2ec883122ee47445df85f116c102aeaa58d2f0179026e04d83fb084602ac229844507ee172c24286d30cf22ee4b1a8723043e1b7c27b409b87f6108c0558453088a0fdc1fa85cb01361b4c072806b1f664aa435286df0dc6468427b848b03c6145437f86f90a8a470a072c3fb084602ac22984450136172c79992a900ea01dc10084f681370fec21180ab08a60fdc369809b04be45a436f908281370fec21180ab08a60fdc37781b50da606bc1fa81d90136039484186ff299e1b840f891c283b30fec21180ab08a60fdc37781b50da606bc2e886270b2601c42e584010a2a142a0dac2612a5506be1fd84230156114c22286d3035e0034b1a80730d4e07620d7c3fb01561b4c21186f1048e06d40d780e48de3114c22292470ddd189e05b8261007e0c0c37187052a2247b4a8542cf8a2a1c6a163c89123410abe2e584fb27464bb42ae4247abde1bc48f68e9c84030b5c167862721410766157821e81570fec1e885d10402164c3698679089e108c39480ab0e56076404f82c7048d076e95482fe83b3164c24285cb0cf23ccc61684e321e21b9435b86b903b6138428a81d88157164c0558f33009630b2394c3fb07a217441008bb90b25091e954927905fd08061fd86d322ca113c1fd842307960f4412386790402121426c809f0d4e3ecc5dc4247848e1ca42bf8503159e09dc56c472b8b9611740db81268403108c2e687bb08ba06dc39587bb1e66031c100804b28491cce2ac851523791cae05582c706be042c06382fe8e531bfc81a46f38afe1bca14fd03b053e3fb2392c7370a7643c2391c07500d60b5a382c26105a11bf637d912f0d9e44e237dc6cb0daa44c2379c5d10dce0cf4a6e46e78ade2b0a366cee3053e3c3a2a9c6c90b964b0c2a9801b08111b262d5960d081116367a0801a8aaf108c22982d707ee4244180440194de100434e4553ac1a154c2ab848d23f911ae2c38a6e87f71634364969507f61af46d543fb92560fec28186cd1e821ab42b8846b20011b362b893088d931b242c6c5710b191b26b4a892b22ca16ec2b890450bae20c43cf90390a0e1b242c38b511a262b9a364c5070a0631ea35fc63702651abe5dc80fd2c9d1aae09d848b09ed0fb621383ec8d53196432684d88d430d4419c834b17951a6e2ca89e28d2b1c04595459182ee1e6a1b8c5910ae20dc2143c3d5050e4022348c18d19763df232fd17322de19464ea941d2989190e2b98a98848f06347ba902d0a06091a31eca112b5e296231cc6390c7a125c7a6463da04212c47614639a01640442528ec08c6f0844ab3445f953e526458340e588be03940134633879e389a2c8d17712b6164207cc0f9279518beb2589fa8c370f1cb2446138b7a226a07cc5b501f2225a143c2870c25185e24284f6850f0a1c1e383bf1595184e1438ad70786311a307c3b917a5169621a882f27b620e22cdd1d1143d16468e88a588b1b16ec2eb88390fda541c12c8a608adb15c4822453b8d521a84030445f88be009a285c5932a1615548de85a488fb10d4235c43f0ed50a2e0b8828a88bf0abc0664455881a582a203c8390fda1a3a1abc1b506ad0fee2e8875520710eb61b383a58eaa586a1afc3f712ba0aba1abc1af004d0c9e4f8857114420ee46d042f385e61eea190c3ad0fad0bce1c583a485e313cc37242b98886439215ac0170016063a14ac5710af22bba140d4eb09cd019e01e861f00cd09d61e383bf15a106ae00b848e83130ef42bc81710569025e2b89024811f06ac3ca8008810315e420340199ec611aa002c081058a0064002808f012e4e641e8871d000218541a08120812f0b140408019000a023c04b844303120f4487282950e3a000432f804c812f115419383d12731023e38e80010c2a0d141bf400580320204162800508461c740478443299a0d5c000804d069e0482047c0190102001438e82c5011e1d3ca1c82f0811f1c740008605067a01363878c72800b00641628005009a0d2c047809704ea0f845b4427587c2183c3f3846b1735025e58185c306bd0136002804d169a023c1408ba2811f47bc0264005809a006404780050101023e026801901020b148f7808f06a22ebc8b28b59012e5234639408fa3de09d45d1808f169a0a06140887f291a3192140d177237e46c42138c52811f0b7c079808f0c86005c140917d02660c8213ac59117be0d3c63f414386b60ebcad6404d858a1c7415c80010672181200cc081058a00640a1804d088609d460f834117d60f44872924b16ad))) (q (ReplayFast.packedGroup 6 0x50236dc8cf0fa61b6a3c4c15502ea000a15fc0ef057e225a074c71d24e20002068c0d1023a03a4050814882370b7c08d442b815a1e22079c0ed085608840bd80f307021e2e0a482e102db046401340d1993e1fbc1fb81ad036205b406894948f131fbc08e81ad036219ce06881488027004c0ff4447842e5204467411b8bca111c08d81ad036219cc06881148f0b025401342c782fa0614013425f84be0f3c1634783869a0cec5e442e185c252523bec5130aca266a125c24904961f6a3bdc5bf0e1a52a48ef873e82bf11040af4773883200d23b5ca7703522a023b2c5bf0e1a2084a544763883e215a3b0c41f083a29ea395c70d0e551d7620c841f14fd00261ae80088e8716cc2e48c9f0fde04741f58977044a039c06d815b02164614278472b8e1e2b6a394c6b110ad06d639481b515cd1ca619d833115651c8e08c94ee8e3709f427e46818e1a2ada326c64d0e3e1a02382c25f2342338444842a185421e72047d531011d1bee2148e2902fe086411346f9ac1257e2082ce432945023ea9789d51a2e0554082870f011d1bd608e814e8de7160ca1240198e1e0062378c6d1208d1b9e82686d92071022e04587f68d9f198c70446c995ae0edc55246bb8ad210ec34346a58b761e743cf87a522de20c443c94c52b6e17620d0cd0b03421a9205cc0b914a9025e2e880968d4b1c5ca4f469180720012343c71709bd1a1635696048ce7046c99385e480731c7401c45a182321682332c4411365190e386923e8c4f10f44d9461d8a02176a30cc6c323c218c20b9d1b110da45cc0b940938126176a30bc40f081a28f2305c3b9082a0d6c0b8836c8bf702c40a945f1a87e2a522d0c09902a10a0e35d82828b370b7c3204279886a09e22b6c3d9211640222acc11f0d7a531a2abc41d08610ace1db82b28aa706741dc89c68a8b10fca16453f8a0e406c318450b85162e52277c48506bd06be0d78b8089a715ec321446ba15e0a6c86743fb8ba215cca6e43e58afe1b9a1bcd2b321410d7e2e58fa482bf10fc54840b982be04c405c40aba5d602aa193c6d70df50b0e3a782c280a3186402841398a4e04e2188c09b00090bee26193d2848b130c17d406b80d6091214fc29f2cb10bce2e2853e84031ac410042cfa2de077a14ec413064509e6209857f07c9099643f87a9030108d6220823484c3526457f4235890a172c8b9916f046608c407e819528324e8c35695210ab908062bf9000836b0cb455d40e58b9a0e2c07280e701b6043c085823c81cb17341c581b504f2042c08780e4836b10a40c38220835f16ec269415f82be30f41a48bf482bf0cf41978c1881cb45e41fb80cc81730d44671834517f502ae959823481370fec04d947507f6026c2e886d308460b7c35383010d7a057c34386e50256484a04dc3fb015602e474a809b07f602e469785bb0ae2175c417883122de45dc2cd8d170e1e06ba05cc3fb0ae202acaf0842d0ba2400482286ad053902ae1fd81b5084602ac05c86e301ca46b41fb830109de1b842e580cb0c2e3b647288e9c81cb0fec055809b1a5e16ec2e585710bae20bc418917322de45dc328859a81730fec0da80ab01ca46b41fb809b1a5e032c2b88e472d2e17ec2468673090a4efc05c40e587f602ac211809b1a5e16ec0728453085a15c42eb882f106245cc8bb859b046640042fd95070d5a19cc7f88a4a81cb0fec055809b1a5e16ec1e885712762175c1bc882f145a0a8450c40ab813606d42e8857101ca080405585bb0bae20bc8b782cf04c248fc06586ad0e0e02f4aa2829d1c3902ae10080e507f606d404d8423041e173422287bb08ba257422994c9036e0bccb4880ab0dc643c472a835f04ca032ca3e8302815702ac3044201813615c42dd85d703fa20bc418916f22ee080413087430b3654ec18889f50516292214ec5cb25c613da100c3fb01ca108c10040e587f606d421180e50796097c8b683f704ce0c04b3686e32a81098680094c52559039637f80e4836b09840da86d301360a7419385870ad90c9e3418571209a1994193429da2ca0a721bcc29f03ea182214eca3906f228b20dac2612762098404d85d10ae211ac14e85930a1613440da450b8136098423585d10ae20a742c986090bee3d0214ecfed053e0a7414986831d8e3f64242963700d63cb20dad24d2c6e01ac03681b488d728e45168d8d08031ac47274379940e57b418a42618da60feca1c83fb0da6098404d8fbd0d210c9ea838a6884c30fec369885301360982167ca1d14964c1c4fa42618ae216ec2eb9507064e20bc0d7c2a1149503968b2809b197606347bc409b87f6026ca3a826101360fec21182cf2bc606bc035954901ca3ecc74a95be835f2ee413081ae859f026caff42af8daa44f2130c3fb04c2026ca1c4261855e0fec04d829104c212447a08485282e578cacb82cf0d4e5752167d2eb237a00047fb8fab105a40aa130c3fb0136108c13086a70dd602fc16488c2855f0fec04d943907f6026c15786a70dd6277405f42af9772098604d85d10de62f72128c2cf0ab1091e1ab846a83b71a2c3258c4881cb48a40ed409b87f6108c04d82df01ca52fc36982510d4e03dc180860b01361af4369421f87a20b5a0afceaf23e903961fd809b0ba246cc8f78443043e43c416f82471caa108c20480e50d9212140af4247843e475407b82df0886) (q (ReplayFast.packedGroup 6 0x11ee070846781ae18a45bf446594864a2218bc167062d0c2e36886d710ad0bae21985bd105e20c48b9879f22c208cc8b187892cf507f68d683f5079a02fc21082eb0615004e05783cd08ca2ee42c381850226004a070c15901c2035c233847b0b7a07f466684c10d2907f62de91ad0cb60fd429f84c103f914fe1e68421030654a43cb80db01ce0d5a23dc5cd01ae056423385bd0c52278c417916f291a2fca233c44908ea2dbc6668b8115f2536443f949c88cb161c73d444988ea15f2070c92b0ae2035c0ac84490b7a175c418917708f6060c9e580e0889324ac5c14317879a10841188233032a03f40fb8797012a02841fe80cd1175068e2de91731a06458411984490f36068c18b438d8a0e119a18bc03300050af63658ef082bf1a4c060415981ae0e340af857f02b252b415e84650b7a0c5a232c5d517010af615e8af882bf2a440af87c7158a15c47b4837faade54ea15ed307165505661bf85bd08ca0af42e6857102b10af615e846506fe18a4b328aac88cb0dfc29f85cd08ca1b0a29fc2bd06fe59942bf945b0b7a118c5f9437f857a2a441bf853e8afb17345b7437f88ea59945b742bd86fe026c188857d057a176c664882f22e638ec55f45db857a0dfc04d83110bfa067c0df8c351496141c7d142bd8bb60dfc04d8a91057a28722edc37f01360c449e5857d0b72059c2eb8831102a46521bfc37f0b7a186498385da8c3327d45648063155917f62bf945a8bb72fcc30c8c3486ff2a4450e8b8906fe2dba2e6c09b0cb51196417883122e61e7c3ab8b2b17e653cc525438d81ae11941c6453fa9322be223dd393165911964958ac117061b0c418917708ca03c4a4c8b2d0e7616d44e14465925603865c185bd01c10e661a38aac871b035c1c6809b0ba21d5404b438d8ae217443aa8097208a164ca1885bd0d5e0386b2383e281af035c49580e1071a309c697865a871b4dcc83784e516590226599808916310af62be82bd06220e34418879f105e45bc861947e857b176c2838bb318850386070963d01c2035c4958c270b762b0406c839d1659038606b80e1057a2af42dd813f073a2ca215ec2bd0cb50e3635d8b2a857b108415b809b057a1d842fe42bd813618740fec475163105664fa8a7d29fe2ab2070c0d71256038456080050e1a15fc0fe40e1813611d45fa40d782b206b40ac963d01c224ac2dd8acd02b2035c1ce8b3682b30564159c311013600e20acc159056603844958a591a5e0b1415e953110fe45dc51e8a0d08361cfa15ecd2f058a159c386953110fe220440a91dd149e065415e816723290d9637b836482b30acc0ac82b301c224ac2dd83e90ae22ffca7f8b3685670acc3218310840310fc100437f8afe14fa159c0e106fe0acc4fb949914190ace1598aaf14fe16ec23242b38afe16ec2eb883122ee0aca1bfc0e106fe109415b87d686ff070c2fe42b3aa8e4e4c58d413f8b9e109440d812329610386495813f01c258f408e963f0fde583c0ca823d087e16ec3a488810fb247745278c6505662f7a11ec70d06fd038609f892b01c2056669787d681c310fc31985cd087e16ec07082051482106c16e8159000a1c342b3953110fe22043b391dd0e3a298451d83cf0b9e144ca6d8535032a0e341cc847b047a51048524159863606cca80815907ea0fac33e8a3a8b9b10fc2e686338f8e0c422e6c0e10b761c042328c0881c34dcc8378a110b9a026c5a695311106202438685670b7617443aa85d30a0e140c5a88b4b0c662c3c7268b410e3a03822e6cb1f083a10c45a0413f9256139409f963d0b9a036454145cd81b2173209fc4e5125604fa1c5c3b91f7104fe09f838b150610fc3f9800510f6059c83647f393f6026c1978ab28f7f4594559438b827e17342e88755012e0e2c21f857126ee4004356812728d517362ea8b40827f108409f85cd01360adc53d841d08622a022e6c445000a10fc2dd947f110247742e7845d032a536a09fc445027e1efc04d87f70afe173421f85d10fe640043568f4109ee164c8f6830f21591efe3df80048fef282420e8431141d1fce21f85bb0a0640042eb86ad105e3d048b7943f16851efe21f87bf17650ade2da931d056e089a3f8c63115bd1f7e2dd83168faf0014321c5670c851f4e28194fc8e230ed438841ef81e2539c0f7431381e21a9c45283128c3b16ec1ce457d8ae6158456242eb815a032a026c70d009906c62be861c835b58fc08e85cf0fde06b40d882ea8f331e640c28799036602840fc42eb89f2082427e82eb27711f2e87e96208e231c4446247c98ace00123e3d2890f7f576441747bd8ace39720f7c0f10d4e236c1894165814207bc0b247bba3a205dc8e647b98cd6146a3dbd49502da052a3bac5b51a910afe2da8774854b16d415f4297852e3b6c84a82a520cd0a5e14b829905623ba214bd0b9052e3c8a3dacf0f27aa128478047b180f606f2052c0a50132009a3d7c15b250d1e0e3d78783188a0ccc5f747af9876320419b8be08f571034387836b2396528a3d1c5cb06ae1572178c67905e2135a3d0c0af02a51e66a81831b021d1e5e0fb80ad231d1e567b1831e8f2718dc104433f867e0cb45e44181a2e645bc0c0478d823e172c3c647358af21cd20e6c1cd0e911c8e0a9872304111e3e058814c8eeb0afc7d043df87be1dd2177c2ef0fb51e3684185af0a2a) (ReplayFast.packedGroup 6 0x1034225832321660eac50743199a16459c22a42e5875e1cc215ec35b075e1b6a130c82f106245bc8bb82611a161fc2159c43116c50a768f780d6834b218caa340cd819a175408b81038412529c0134009887a1e9c0d2953b0206002491f418386ce060c0dd40098e26002213cc43d0f8d060e4958319012e0b940c1827929d2462a0c1c2b30866025c172829d24da0f3c2ca81830ba21f243aa87a7208a06542c580b303ed0ace14e926d0b2a15c41594181830220ba13cc57105ca09e42de85d7105e20c48b791770c6250fc041427984f234b421990010d5e104c15e42eb88ca3052124c1350866106c2de82070bae20c469182ea834704d421981a304920d821d1c40f0b7a175c41c83470fda4b7444c42e5a3de025c17283a3297e24ac5ba43a385ca025c15694bf12562c7a172c92b012e52fc31491ef0b760b92004c5bd0bae20c441782070f4e54ec69187db00be002214ec57104f20e8c2de85d7106245dc417916f053a551ca468c0887470a7418cc5bb012e47bca5f82e588c62dd214ec29d20de025a14ec57106320b942de829d0bae20c43cf9177078a281c3e58a2a86330b9409a834b068a2c22172c44b23de4ad2159c23d0d3d0a762de8433053909e6a5f809783f6025c213836703760b7ca3182790ba21d6c04b8367037607ec09682df01e246841ec900912561b2213cc09706ce06ec0fd842705be518c33841fb8566025a096c097084e0d9c0dd82df025a518c159412d812e0acc04b8367037603c421382df025a0c1434985bd0ae221ba096c5d106ce06ec0fd80970ea251d417283110b7209e409642e586ce06ec0fd809728ea0b7c07891a10ad9025e2b8809703f617342de950708c62ac204bc57f0632110480082e50ba21d542e886ad17ba3d0404b431985ca16ec2eb883122ee07ec72e954716e90b962bf83a306320d9c17281ba874707ec2dd85d7105e20c48b79177293a551c5b943198afe0c642de839d0b7a175c41891770d7d0c660fd94990c390b962de84430bae20bc8b9916f074654944ea87450d3203f418c90828223107c29b40df84a2169a066c2e50222037c06646bfa8b6551c58e46afaa0e304234ac11f177119c61b381bb0886108436984588afb172c35f44a7ab4a20c2216c49f222d0a562e784f884c3342c55842518a4e00e205ac06f0169086e155902e8433106c10d41ff8ce219dc03041fd84a215520fdc36723de06ee009864301a9055e3d688832a6104b635d8b968027004c0ab842101ae04b418881fd079a09842dd871d08a6000421684612d3a53643d48831046208cc2eb819501fa157c0ff814f03f6025406e81ba83fb004c06b8157026e04b42dd81fd062252b407882190d4e2a1c9fb857d0d8507f618894ad15360e74581412d826e004c0ab842101ae04b41e68005235a16ec38e83f5085a000423081fd2d3a53643d482310466065407e879702fa1752096c0d70026129c09682198b7a0a542eb882f10621e7c8bb8d63274a033c34993f70cbd04b606a801301ae08642538a871646245c2bf812c8433055c0098698826f035406b81570026174409b93a70d2a0c44078843d052a53c4a9d413781ae03540ab80130d2a04dc10c84c11841086634c843d0b7a13045ac86af0432278a357c611058904de06b80d5002604dc34a4699a95a001214ac5d1052904de34c813715e2516c63946998ba20a54200469589822eba33ec41f0cb710c45b9461d95ee155c57e4619a2ee09922eac151029e02541044317a9b2099210cc8310f3e20bc8b9841b20e2086c067831681cf0c6c0c194c301b6039c10c8357012a07da009c595002514de352821a8a43172c27b886909160d7608484ec825b1074096401382ae035406b801306b90a8e5028af7032716ec281841d0fc6064a065c0a10f09004e29083cd063610840098e9508a60fdc06580a1012a009c104949480270f342e887512872402400993b10d0640e429b8ff7209a14041518b668a6f2e7ca898b6c8a4314dc2b8906f0a4114de04d906f0ae216ec2008a2916fa53fc583435d82ae035406b853706ba52b42b885218b76393c3568f410a42118c3ef8af68a6f035c04d85370b9b11d4547453781ae026c23a85d516e5117e8f885a286bb0d74a56845f098315c4200435d813611d45be870314350986666831082af24ac2e68261017216f429b84c1169904b616e843d0b7a081c2eb87a72a0e137c8008ef1105e1c2c38486b30d321f6c096815706b917f676e86e88bb716d406080ef2921173613085958b9616f44f1857d8cbe20ba130c0b901ae098229fc0f10f420c4a290c31306211396056872284c315c472e8260857f0afc06087370b1a1a8c09d426184c2139457f4261a0de2a5c13085bb07c61074b328b74857f10a415f44678d2e10743944381acda4f7a181c0f1060502e61c080b901b224ac233447b88260f8a233c5bd08ce13045a844678ae2100406a438181ae03541c08baf06762e8a1c0c0d7017203644958aff070215c45d3841f07c61cfc290859510e6140440b8ba10a3e161c057846d28490e0657f9499152d05662e594ca8173001404d80b8829303c43d040d581ae03845bf85bd01aa130459440d581c2035c5bf847b08ce0564612843901da0e040a480fd01a9119e070846717e111ee07080d716fe11ec5f884650621))))) (q (q (q (ReplayFast.packedGroup 6 0x6862df81a084af15c49ee4249884a0ada0acc11902b106ee06a8c2a825b071c09641af86ce06ea009c3670025058e0b1836481c30d9c07040dd81ba0b820d3c5c309fd00469a380108327046c06b4173ab4e05ca0bcc5bd00c505d613b8b9e82d716ec2808353035d015e6f085d8800f001c02b85bd0ae20ac40c1950717f904462de95ed2bee107c0888daf0d4a2754a97816b02ea000c6b14093882e095a02bc007053a060c5b884190cb5001e0c180070dfe015c2c3868c80af069c00285b908c5001e14e8183000e18a42b88a73171d001e0c981a7053a060c0038a250492296a003c1a70ae2001c049829d03060c8c15182eb0b7a1b1421285b52c46476c071822502ce05ec12a805702f20b148e880b30fba21cc25485110ede1cb4383848d0f450bae20e843114ad0a8e50f841508622882049c571053a060c049841d097a0baa049c355034e140c0498629053a0a8a1aac1a7053a1fdc20d84bd272621b48b7949d1441095e0bb825685d70bac5c741a78ae2069a19cc151047e054a0d3c007295a069a12bc5bd094e175a0d3c62904ae0a740c181a7053a18748e888770ee224c4a734257853a095c19c85bd0ed90ce614e825703061074156843116690c8e0c182b38ba21d44b0d4257830618740d3841b0566095c9e487ba863f541c59a41a78aae2e2a0bcc5130b721104957870d10f621fc440888302f220548ee88090a3e536c29a94af034e2ea2177c5b907c50baeae58b00856310641f142498b7a10541f1421989620ac4424400783060a74003892b0b76086412489e2854321b4aa342838c324742124c2830d8a16ec417883122e645bc150820706e62754a978d17298a03f407f86ad0c7e0b9c3c0853104910b9e34486b509ba2152150c83122ee47445c642838b76278c5118441105e45cc8b789d5298a51fc07e86ad0493420c00242198ba21d640c1961a82ab0d4460340078012001a059d1d124ba1492004c93f07de3d740bd962301de52543db809d0bb5001e0598007001203f40aa4009801208620aad5f713a902ce0048007053a2bfc0c18b3701fa57d44ea4009849200240aa85bd000e03f4219823322e61f9409a80b303061a3c51e424982aa00242de800701fa10cc119917305e90556004829d030605545b8823502aa0a740c18b7108aa2dca11ad1b50fcd05560598009053a060c1a281548167001c05985bd01fa10cc1199173105e16f44f140b3801202cc14e867c816702cc00495cb065a035210ecb95062a0352059c11f000d002600380fd0306002405985bd086608cc8b987e5043a103c1a29527077e2832059c29d15ee00241a28a048013001c00485bd01fa10cc11991730fca060c08f80b3043b1a3c58d40b3865a57e406a4009800e0a7457b811f065a2be2003c0b3000e0a740c1800916ea2ffc17591b504c9002614e80070b7602cc004821d046a53cca7f879f04ca1f2211ac29d0012001c059821d0306119400282650f3e18f210ec5bb144653fca7e850317422ee43e440b3853a001c57f8b1f00122844059906509ea0014a9f8b4081670a740038aff0b7a2c7c0048a1100c62d42003c235000e04d414e8009043a598495a8f2b0dde1af4141801501663a8210ec29d068a04d41a88b7c800f087411a8009038e060c12486c50542001c51e42a183060bbcad785bd0f3a1e7c8b9916f106209948b082e70542175a177c32d01aa13d4162953f14ad0a8629782c48493087411a80090306092451e8a470676101c51f42498306092423e834714d109261a38a5e843b08d4004821c846b08d4004818305de0a8458d8339163213d412442ef846a0a841a88b2685430d1411a42499e1a001211ac29d001228142de81830c2e283418f8005077e14b4841421d853a060c0aac2ef143d00262b8800880bf314411a8c528013017c10c85bd0bae20c43cf81552b5e017c10c85bd0bae20c43cf882f053a00220aac5bd0bae20bc8b78441298a1ab40aa4219853a060c10c41a396962ee45a6405f843a0f041248537082210cc2de83bf0ae20c8a003c411086616f4ad781770f3a1e7c150879b22e6068c41883bb22c208cc944835500be001c3e245378ae210442de81830bae16945fe447d865a101e208845503461f92124c3c10ae20cb412443c18b7a278c1e08433080d0f062de818308fa45cc8b783c10ac219442e58b3a88fb20bc4f140078f0e1e44003421d853a060c10e853705de153a10ec29d08fa087229bc5610ade14da2a7c5610ade2e445dc8b8e8a6f2c045dc8b028757153cad7421995fe0bbc5c64155a1060eaa004d16f22e604c40c18b8d166e2ffc4cf94c513aa54bc10c907108361ab40aa81750006420c16e8c5306c2002223ec40d0b7610d446c43c18b7a060c58d85d7081e169459a421d83062bec5b88cdb043a2e2a1d5c7c7169906460c8821126d10e3ea0280d6863f28347868a1085cb342c440876f05c90a761f4829c85df56bc3cf88310ae21a6c4cd429d875616ec1e0829c843b10d42088205105e20c441c916f0f3e1fb4173821d063e0e3c17743ab875611f46978701168111f62e783ab23de06b42dd847d088a15c422e85d7032a20bc40f94db000911f65a0800508fa158434343aba3de035c22581ad216610d429b8005141e16ec22a83ab0fca15bc8b781df142514de2dc85610757) (q (ReplayFast.packedGroup 6 0xec1d88475155d015e35e80888077091c01d805701fe01e41a88ade80af00ec098801322ca035401d82470262004c02b8adf01ae140c57691ef153e54fc00284ef2b51035e1239165157600ec2dd80d70262069c2ec8a9f04c2092400240578b7600ec283805681ff025c1a88ad481af2b9c0318ab281ab47bc11340c3a3de004a047c465012500ee01d8003295a025c019808e807700ec01981748077004c00380930076035406194bf08ca287a061c013000e00ec04985b90ace175c061882e81ab0c3404940c3a2e645bc06140898b96420c0958088818716dc1564093800e000c188408989ee16d42c68637091616bc12a851506b9004e00980d7006715c453940138026000c019809301120352049c0930b7600cc00981af01fe0a2c06140ffa95a0a2c5c68573082603860af8ef0812700cc00981af00062a4c21f85bb042e47445398a9b10da0b3c2694033802600cc10e80030126000ca568ac105462b2400180b9158a0a0c06a409394fa0354001824b012656bc56283e509de1e72019c013006603842de839c81c3000c0d780e10172572c18b8ad081c3000c0d781312b962b5446b81108067004c0d7803301c219942de80ff08de060459d40ffa95a0304b3286930516070c2a840e1802600cc0d7846f01c2080459f40e18cca52b407084130402315a019c1af02ae02e407f8003035e29fca568033159903fe001841901fe000ca5680c10d261d048bb8c2f04ca2b8a0abc157000629fc14e94ad1599055e0018419061a038407fc283150d038600194ad01821a4c3a09177185e09942e88c7f0ed21002009c01301c21122044c28b1521004e0708013011206bc07f85bb073a572c54940ff94ee0a2c57d40138c8600142b885b5002610fc10690010d5a064a070c0ff01c203541708311000e0a2cae58a7c81c3184407f80e101aa572c50540e181c209e418840ff802605ac0ab80d50d8a03fc1418004830306046b94157802605ac22085b5041a16f455087ad11061d2c3568157000a064e2e5858d2c3e14820abc157154105ae009824704665994070c0e10b2a0b12070c00703060c340c94089887e05aa009c01301122e2421f80e102d718cc00340e1835e142c54f40898112004c0708311000e16ec38180d516de2a446b988310f9e182c5c040e181121c0c17040898b76004c5148a1d1b5e220c40480890622001c6b989f08113004c2dd8a2902d62872009c08901c209e4009416b856236ba044c1df011206c407f8311000e087456440ff888216f410385610a26137ca9d90011eb21c5407f82e68113077c0d882eb0622001400385070b7a1764418879f05de02242de844106a20c1421285b50a0e1764417921f0d5a184c07e85cb09de0ca400d863702d50c1606a828b15810bbe00380d51b12093455642eb871a06c2170c30d01a9077e0ef81b0856f084c09741df9e5e2a843d6888329ca45cc417843d0b7a0adc1fd92891ae6077c57842b7800e159c18841b1836211941888007046727d410ec28b01a906c62de843d043a297c6d788830f5a202411980fd05620b141888bb9000e296c0d889f68563220c4049288843b0c3418880070982087450142adacae288a0c9c19313ed0a76001833b15a9092e2b0809281eb03d40914247a2ca001a113c00703062abc4fb8ad502f22a4a10ec46f1451085e1868a9283f746c4a1e886c8327189c50f417583f627da0b5c255044d05a6273827109d104de00a955e8237047c27a40c3873a2bea05cc0b9061a030c08d94ad025a1ef409b411b81720c3406185b9025a0e7408d4137aa4a2e3208dd52515f5030e186838e8173000c05c94ad012e1d7417740b98006025c186808f92562b32019c003012e0354b32832d155d000e0038149000e174415880332bf6000c38082e0806700cc15885d1011e1d44a1c86830dcd023e00182b10e0231ba019c003186e02e401987c7002624ac4e4817318a100ce00182b700060ac42e88759000e064c1b3886b201210ac1e94003800e000c15885d12bf616ec003800302360ac405c857b006614042e9883122ee091c156829d000d00ce003811b01720ab44958ba6800700cc15880b9038e04c42e8857b2c7a000c0b5875102ea02fc1e68b94800716ec22087a72a76541c2eb87c7105e20c4009879f000603542008c4e80670ac405c80070af6023c0c982ad026d000e8b79173040a105c10b92530496030c0198169000504de2dd85d710721fb4417916f05d657e42db813704390bae5d3840117050b864958c62856f24ac5d042b18626001a047c57b0755000e0478002853b24ac5558b8c848f46c405cc0070a7e02e20d1d22d242105b606e816c829b1a4c42b40b9800e02e42e884230ea250e405f845901e20f341fb81532b8a0c12079c517048d02e605c80f3000d02e605c829d035a2bfc2de8b51000e110420c80f1029a2cb418a84010d8e220c2b085010f5a35d40d1414d823e05340578b4b0a02487c3658cd2817302e414ec29d05620adc3168b06856f0ac414e963f11320c645ac42b185460ac400380d106762be2158c00702360d3408f8af501e2045214ec29d0b7a11ea151c4130b7a0c2c1be8cd2853b001c0c98b0715f60a7419d80e0853b001c16f80f123420d3457a40b9800e45945a880f1270a2cb459b80b90ac2100213bc3c30e69) (ReplayFast.packedGroup 6 0x22ec21382fb09d2167cb3a928326c90aee1a9833703ba0c8c20f8728830b158c1198365083e02220bec0dd030a05f4065878a850f03c427587a104474fc4181418189563d9a05ac2c1016905e6231817915aa060459f818d02de1bfc7cb418183022e5423181790576088c1434463857606045ca8463167e088c3a9446382f2526456a41798576118c62f858502f1118e231803718ad118e0c08b95057634bc88d822318be06543b28b3e8007000c3c1433f80060cfa127c003049d112600184da8707000c1c1443d80064afa218c0032c5510ae00195ce882f000c56e4407800639fa200c00323a50fee0018dea87d3000c4df43e580062a721f1c00315710f060018a66877f000c52943bb80062fe21d8c003170d0eae0018ac68747000c4c8439d800614221c7c00314e90e360018a6a86ff000c287437d800630ca1b9c003168d0dc60018c4c86cb000c636435d8006319a1aac00319050d4e0018bac866f000c5ab4329800631f2191c00319110c7e0018baa8633000c582431780062e7218ac00317250c460018ba4861b000c5d8430b8006289a182c00315c90bbe0018c7885db000c64042eb80063012173c00314b90b860018ad2859f000c62a42bb80063182159c00311cd0ac60018aee855b000c57942a380062a2214ec00315d50a560018a448517000c607428380062dea13cc003182d09960018c2284c3000c5f5425980062f4212ac0031779094e0018b6a849b000c5ec424b80062f82124c0031649091e0018b4e8467000c5aa422780062cf210ec0031429085e0018b14842b000c5f74201800628da0fdc0030a1907be0018a0083bf000c59841dd800631020e9c0031889070e0018c3a8363000c5ad41af800631d20d3c00313bd064e0018c588307000c60d41818302317c0c19437167d06060c18181167d060e0018c610b663ffc0c18ad50326549462f41938ea6000c0c9818318c216cc7709443008e000c52f8ad518c225ec15a86ff18b602dc0428ecc8327064ca568c568327000c63085b30cde3ffa0c1c18304a2317a0c1c00329c231820c0c00318c21714a4c939315aa21b42c28d290b3e51b20bcc003254a31820bac7270f8505ae2e182ba82bf16cc8c580d482471c3c331944880f74e541f4858f07d216cc468812327ca090414a807b241608920abc253207a0fac40d812680c31cdc39c806082ab0cdc1998a6c826b1a9caf4412d80e2123a088c00301a22d3c63e80030efa3152086c2dd03f503fe0018c5d172654fc62640d18006034401b80ff18ba2d5c1df91b110da21e43ea87ed14a20cb45d68c410bca31c401d880e81ff00dc086943b01a20444a1d812d077e0cb407f412da8760cb46144111865a2cba086c0d1006e0434ae483bf081e2c0c2e18207168a1f8417687aa821b2e4459d892505e9041600191d32b8d03ce0788d5e81a303cc0688105086a571c362875323a221b48b7810d067614a4581410d80062d5c19d8b2f298a3ffc08f8684820b0efc20684350e1a51fc43f888122ee1dbc39e86d50e5d03ce07980d1806e2cec601810501a22e42082c019189503ce07984351e1a571c59140f383de03ca07fc657186103ce1df8f0d0b222d62074c00323a23012070c01d01e5035e81a81451d9903561d285b301870944a3680048173149c1c8409b8006043204bc00301d1024e21a8104811f159492e91948113558439f407980060772031c3af2bbd017e0018ef88077000c938403382ce00ae28985650fb9004e08f85cb02b21e4c0a74007823e4c1434a815903a5000e00991ef0006025c0498183002652fc2138007005646fc43f87e704b241f2015c0070006025c00994bf0056024c3de8afe800f000c04780968007018c2dd839d000e0acc05c80030066004c08d8ad0800f017c2dd839d00be02242dd803b000e01e401980130ba22abca7987d30f3e2b3c41886bd1e82180a044c05f0b76001c019839d02e9017e01d8079002600cc0158b1b0112069c02f4089806600ac0448b3b141a01e400985030d7a3d0459c4089806600ac044405fa80a2bea01dc05f0622026c2b0803a813700ac01983110113001c53f86bb1669017e0038079006616ec04480d506e2026c061803300262ffca7f94f30fa650142b4879d00be2e3206ac92b062202240038033225a2b32061c135068a0e3c5b8409b959a0d145574089806600ac4958b36800f001c04d8039012501e62dd80630112018c2dd80330056175c418879f1a1e01e401d8007197653fc1ce8aae80f3018c2dd8033073a01e40ba80ff1599022601985730ac2024c1888ad502ea09345574079806616ec2eb882f22de024c6858c4714ae0d446274063806600ac03185730ac2024c53f4063805600cc18f403b80260c4421184bb199100ae01594ad00f200ec09685730eea070c070402b8186004c01d8063076201e4096808916e216ec0158d728113018c01d80132a4a0352031c079007604b4031916501ae0d140aa40638222022401d812d00f204442dd8b9500c645945b840898b7601e401d812d0cca0c4400281571ae60224417415798ae05e45ff411180f200ec0968a1f088219942b9900106fe001206bc03b025a01e48b28215143e28f42b983a281ab001402bc20d00ad02262e585b509de0d7c00d848d0c6e18ea03cc28b0077091c04b80330026))) (q (ReplayFast.packedGroup 6 0x47c2f99304800f047c00392a524f64c140c592de808709a47b6804302a50a3e30680ba850f16c469f4201851e0c520fcc5eb01b90716167832106b906e621a843f03850596387836481bb059409f80a7082e03740d9c3d5040105960d980a72b96059415141b78d461aac08441b381ba089c053949905c106b6197828682cb0c841b940e5a3de0efa06ec1b301ba06cc08580a702ca03941d5811b055903960d9963d035a05940d9963d026206dc21a80e5021606e4a02874d03bd06e63a681b082cb06ccb1e8131036e029c0b2832d07c505960d980e52c7a04c40db81650fce1e7c1968d13005505961968164836701e40d980a703de04fc10e8445083e108422983a908924dfa0d9c0790366029c2bc81ee836701e4224838d014e105c9c640a79a5e029c2c283a50366029c2c28078836734bcb1f80a70abe16140f4838d08924e32053d2a51a5e0e9405381b32a0607140fc40a7aa060c6cb1f940b024e029c69781b8880f0b3c123814306b908063aa90de8373101c1c683bf066608020dbc38d06ba58fc18281b901ca06da0dcc38d2c7e105c1828247083e558c1ae41b786420b3a085d63d23de115c12440dd81ba047464f87ef07ee06dc0dc810b1c8e19ca22bc0f10de910b61ef849d1e35109e7eb86ed2c4a3b8a1efc34d077a12cc24d8f04877b12dc25a842c871f4ddc2ed434d8f6a4f5425c84a322150cee1e3860e844325ec995416d89961a0a0a5c48d0912163a076d569084e03b4110817f02da052a090c70d024109de2a09678831701c426393b88297052c21380dd1a9208840c580712701086638e803b22b5043e08793e4824715e4091420b82e205e20f0c20b03c229b41c78219140629a438882c50b0a17a210cc1e114da256c439876f078e15e47dc8a6884171d4c0f0c1e11452082c501838f223606542bc812314d1082e0f08a29027e285c1c7911b032a34bc3b282c483c30cecad38a68831315e40b883bd086610342e195f90416271c3f387e903120784385819b0f9e1dbc018836f04ee187c10c433b94d205e41c793070676280ca6b8a168677107c39f886d22de52345344325860a0cec1d54185830a0d341a182788493092413c833b07750b963a888ec84930cc41a381c2834323b492b412387720f7a015c02b0492118c4748af680571194124802b14f6161458e82e5164500ae0d08465049205c40158b270e9e2c7c1de948f163900ae23281710342157c2318af7049200ac2c18b1d164210ec1d7812308ea2c6458f943b081a0c94504402b805611920d0c46506ce09240d08585163a29ec0c6870f02e23e64ae68f96834306845938465164616fc22b8a7b005705c4591802b08c9115e23282490b122c7459083af0d9d06862af84650492115c53d8585163a2c8c0d087170b7e082c58f4457838e11941b3845688cb11942378b1f049248c458e855f076a1c3c9c64465894e11bc58f8b1b08c62bdc12485df082647bc01b8b232166282458e8799076a1c3c23244a799360922237cb1d0492118c57b8b1b08de2c8c38685bf22360654685847d91024774a54446f88de2c842318af7163a34bc53d844508ea23b21efc70f08760e2c9bf83df10bd11d62bb846315ee09243a78b270772048c8f78b1888df118c57b82490b92160ca4d4465a6fe29ea231c463164e119423a8b1e88c7118c53d846f0b8611d458f8419163652fc58c8daf1102477423e8b230a722c7223ec24908c620cc53d447b8b0a526a23ac41308df110412485b108c629eca368b23289a51fa0b5c58302d5115e0c695f28343068422b846515ed115e124874f1646446c222819508ae2c6c20c877a83432c8c0d08a7a88cb118c53d82490e9e269c590857508ca0f349cc446584922c6c37f8773229216145914463a60e2c720d0c5130af2068458e440380021c3400243fdac7a0ec21f8d59f070701e40dd40ab8b8e49ec05584fc850316c41408d5e86c700549dc927a86a718ec03b85ea864f17d42ff42b7841e0ada08bc211022e0c9c09941178422045c104805286070c1c20183f100aa1a4c181432780aa1a4c20183f100160c1c181c3010b450b0610885a90b5a084c013835700ee155215dc2e7078204fcad3830a850f0cd412a426f808200fca94425f82621a420f4c1e908560ed403c83c083d307a42154223883a4a3c39f41e980f20e320d6c1c7082d06161258255068e08520bec6250c561baa0b2c2791cea0a2a0a7c71d0eaa00ec7e641118eb604420a4c3270dfa1b4436c914c82231a0c1c1904c8197006c31b401181ba03c40a483132916025405080ad019605f42fc860106c619fc0c2811106ae533c00891eb07061d448a9411181ba522c065817d0a321cdc07890b702920c4c0a781850b5e02541b181650c0e1804004848f25460444211929d08a506162fc80a10b3a06b20bec14902fa522c050814901e217d40c281ada65613a20c2d48b014202b40a785f504de0254078800901ba167c0c2811108460bfc1fe83f708a605960f48164830b122c3d186532aa505f629d80f1044613aa0a7c0f102a60374078814f023e05f412f8009035a02bc05080cb0a7e0a1c18d8693058220742748fb70b3e1ab44b2967503d60aec0c2903b0606385472290e2860708cc3b1831e85830374078814f023202bc065831b091e18040be825f0142) (q (ReplayFast.packedGroup 6 0x87611186c5043a10ec77080ef2886059c2d9822112f621ec0024221a54a45947709443008e16cc106801b050e05742c7863b207a0d4c09595e7256608842734223843a459409f945f1576088c54f421d843a459477080ef15620d244fc424390f646541ee881728f10876a2f8ade842b06d41cc42078b620882101c64f03df150424741dd86960d3c19a8c3c83b32c3c0bb8bcc80db01b414741cd839a1b640ec41d385961a0a0e6c6f1205d06c604a9290834f18ac92d418b8e9e062a0c9c70d0589060e2e394aa82fb05f41e483c5076e2b5a0bec33b154505ce30d862e82cb13641a6805882bf05f49954157859e0f7c19440e789ae18e402c40e580f2006607283c1287e21fc8bb801928ca551c0f78173052903962e180e4803306c400c838d01aa07bc23482e681cb039c185407b8876073202cc07b043a0164103841f01ca31dc044815e81f310ec13240e580b2081c0ab8ba100f60874a4c80a715c1016607c805901ca055e03d821d02ae4e4a072c16501ca01ec0ee821c80b31724a4d80f9223603942c7854900b2057a0b2c7a510f201ec9c9821c81f301ec10e80e529320a72072c0e51d2a586c072c07b043a03e43a781a702ca060c18f80e503a6024c101819301fa0c6c2ea418380f6087407c874f083e057c697808906a903e610a875080f701ec07c9165027e057c0e985c5293616140c18b7715321c3c1dc96408307057c21c807b01f2074c2e2949b0b0a157ca21816722ca170c2a98223156903e603d813f063e03e4121829c81f3057c03d85b5263a05ecb1191d901c6009c0b394ad027e093c8b28183082a09441aa831f075e0d6c1b6848d06be1f3203dc20705de03e4609807b17ce2e8211dc23b0e85055e436916f02ad09ce14084ed06c64b7a03dc01b00f509961dc870f071652e4a17886082af52340af407ba72a171c2d9820d04ca055c03d426585e601ea119c4351ccd067e0cf819d17ad08761328b01040e2d2c119911b032a08745a9815f0e1a342c2df847c84cb08745a9953f02bd08d69f890d6843b08cc11a8585150a08745808243a60e057a11ad2a5046508761038b4b02be34bc5428207169608cc88d81950245081e21a839502bf081c631815f1732087456c843324aa399a0afc20718c6057c1b2943b230e09ca103c36502be16c41038ad9295a52645a1415f82be08d48b28b4282bf08d45a1815f18de298c1a48c0a82bf057c631945f06c908d611a8285173108d61b2826529322b620afc36502be10cc8c382431731057e225827317320a145a1815f04690a161f0836484e70d94225823504cb172423d81d2846b26d4733421d86ca08562d8820682bf057c1b24207a8da074a102c6d9229d07766898a9883a70e443869470837306e40ee81d303be46c4436916f06fa52341fe41b983a606e20eec1d303ba0ec41d1809303bd07761df8419040a0eac0e981b91a5e0774044837c8373077c0e181b92b8d074e1b381d3074908161f881df03a6070c78680dd03b9074e09f820503a60efa102d4ad0759074e1c183b12b4e0df20d8c2bb003106a68b2801101fd05ce8b28011020301e400c40ff80be039600c807901ca0c641b982270352110437c835b075e345c1018247110204043ec81df0742110cac18273082a353401540638e1e10ec1d7835b22de1f5403187db0e8e0e841d882db29a1039600c80e5062e01e40a1831481cb039400c83e900f2024c1b840e59e8e006408080fd00f2026c94791b1037613d407f4019843a006418583c12bda5232049cef502e5006610e8019071a10440f48092803306c417391d110da45bc00c80e4836306c48b54019aa6200620d8c0e7079a07bca3283c0835f104c20e827883531c3c1b9410d821a0cbc14583af05d504361be83af0375024e1c684490126039e2df801880bf037404b401981ba0b12001c1af00060ab400c9307061900660d7801900060ab445480dd064500660bc801900be0c3422282e480bf000c1569307035d00661768003055a246c0d740038006078400c805f07a20854073916506820992073c1af0032017c1e6817906b60ea4ad681b080bf000c0f08019075206bc176842f00f205e406a840d089a08d40d84003835e000c0bc835b0352074c22981af000605e402f81b1083e08140864003835e00641e682ed079e1c4419180e70005017e02f94ad050a074c008820705d90a160d7835b035300641d481af01ce0c8c94f81af032a06a42f2830c81cf00640d7940b061a039c1e6841681cf502c18681af063a0bb200cc1af00320c8c07381e11a1622143f68285035e0bb403c845502f1039e0d780190646342c43f917701ce52b49c981b0840f0cb413240e780320c8c2df81af0e2e0bb4a51887f01ce53640d840e78b7e06bc38b94a310fe45dc8e8805f81b205e200cc1af040e074c02f940b061a0a1400c80e7082f569c0bc401985da502c18681af003206c202fc1e1040e074c0d780dd061a01e40bc805f08864394b1481b0840f10b410381e1020210fa103c42d01fa540c18693c10022099410381af298a21fc2a2817906560c6c20b44538022099221fc0a706190bd61b082f4885b03741868f47035d105e272821480bf017c0f043df91520d721dec56529750d361a683df077a10b478140a38146503a0c5c4430342110c22c83ef017e) (ReplayFast.packedGroup 6 0xc7418c408f8112091c8f7832d03bd02261b9808f03be47bc18c8089044e52fc98382a281130dcc04781df23de0c64221808904f6560a047c373011e089c1ad8089005610dc069843105560c62069c35f2c7a0062047c08f0632022401582dd04f60dcc1b082a0811f0224015844522da0cac10b408986be0064b1e807b86e606a415193070631019e387841900f500d62bc80f88067042ca4c8373033a0c6200ed01d201a0b6c8174007800e0ac400e94ad2c7a0a8ca1b83e4803b001c00e82b101ca0b843be82a300664f2a00ec007003a52b415183e3083658f41f280350561007600382b107c600741f184250b6a1074a39808e803b001c00c82b10546034c223810105c1005600e800f01f5001e64d85b10e9e019c918858f002a59540038182802b019c2d89231022203c400a84410e9e07f408f835501e500563a780152236087454d8a77083e022454a4067800a16fc3a780152236087438680670882345c43f88830f5a08c4497876a80cf16fc88d821d14ee25148b785f0802b07f400a8067002a026c00c4067821606fa00ac01523de06fa00ac067193608740ca81fd01e6080c00a8d37050219ac1d383270e3217ac51a8127021a1d9453e410d86621ac43408e90802b16c400a8d5f05de02ac2f596350f6103ce0028ab7158a58f42338a9a80cf08740fe810d00ce00145628a872c7a03cc20f86b1029a2a6a033c10d0b6248c410180670b1e049e2d89231030601cc15b828702c2085409381bc80cf080c08685b1246208740ca801b0306093c00d81e5080a108c878872505fe121c27185eb0e3a505c0ed872b1bf639bc72b888d1d0a019c71c410d88860b7c129810d0e49094e2e385b1037e1114443424f8eca27ba10ac5b108e6146c8f484e70bf2181c45e42058b6205440a980730412171c1089612840758f40df41fd84061d4c0fe420384062bc4001821d1516107ca1b877b066a2a7a101c0030b8a16c41018a9f22362b7c38780010a92178a101c003043a2a2c20f873f10da415456f41fd9936000a0dcc6d7040906d60da82151581060e2e385b109f202ac25f84e6828b171c2d881830586566c35e874f0bc217bc095811705021ba427b86a303ce080a088c4e919ae496c0a9410d8d8247dc2f540e1828a1b5c01840a982c24fea04ec09d021a0b8c12f409d813a029e0be83d92b4102760868131014e06e4057824f04a60274088800d0b8e1c740f182c11e82194c35b85b103ad0276129824f015e06e4086871d024a02740fe8f32813b02a4070809c83fb1c7424285c50d521bcc0fe804b06ad094e057810d049e0e5c38e424f815e06e4086946f2586097a086c253049e04341ec8ffd028a3afa129c10d02f9093e098810d017909360cf8b68835b0cec760410d815e06e495240af82620d94072810d08860d7c21290e50dfe533405780d6821b0d940d6810c837304c412685870d2106b60d483d1079a06b40dc424d86d60db4126810d8262039437f81a9014e02fc8028063021a110c949840b07de586439f424d86d604c4072836d014e07d41e88293010e094c12c95a70499087e1e8824f043d0e2e77f82bb1e150e0e817833f20190dfe78482bb1e290de638f91c686db0d941b5c58504bd0b6616b824f85b201f41274365826203941d241bba4ce40d2053c131014e0014293825e822304c43508110837306e40dd4363811a1d7c3bb427fa2fe09fa1aad47f048621fc0b39177288609ec39f43419e4644cc176911e866b065488d4309829613ea177d5e709d90bae5548a8d286e29e200ac60d002a17b2162cd33033230fc8f442abac2e21fca46425784ae1bfc2c9904085271bfc766408f811e1cfa13dc41f083a00aa12ac30904f61f04400834a83bb0774810903b058a40420eec1dd05de0cec80541dda03e0b6c8074155852a0a3c5b64111822207745188155149907760ee833d178504465f181dd03c103a60fa92a5015f07d412a80e9003202bc08881a9079a421437f8295066a4514241908f052642d2130d0a9052641ea088c0e900320044074801904c202bc2ac811084c3095412882790656070a074c26102620d5412a83a903520f341a082eb083203a443987d10ede0dac155870f0e5d03a60d480e886bf04c407f4355803209540d483410515098603c83d284ab09541d4824b0fd6093212ac3cd04b206a412a824d2a8e21b48b782612b4e094a130cd2f1a160982046c49101190d4e248839c869f12441bf434d89221202048c49101210d2e248847e80b312bc02c43498cce016219fc4b100b10cee2568058810f021c02c43358aea0162194c58100b10c8e2828058863f12ac02c430d89520162185c4b500b10bce252805885df128402c42ed893e0162173c49d00b10b9624c805885b7125c02c42c5892a016215dc49300b10ab625c8058853b12dc02c42998966016214ac66900b10a3e33180588487159412142858dc20de2033c49d00cd09963248264836f172c0db418189523d7a018c0310301034622580d082ab0cd40aa40678532019a0ebc06103ad0996034955d04fd01062d99337008221920e2c1c50609094619f83bb06660952127d3f101cd018e18a83170eaa06a414184150a5610ec387916f28ee018a03dc07b0b2e1cfc031886c84470b7c211844308110886a56813982720012042c08500b1)))) (q (q (ReplayFast.packedGroup 6 0x19e36280f10369018e03180671e2e0c347924067867e0c7c89a4063a20e3bfc14e90f880bf0b9c1798f1680af357c001403b87961d4a019cfff000500ae34180c50cf500660a980f12325004670c82d2801306c42ea81130205000e00180970b96002401940038006004404b805f062e1c3c00081e30032018c39090588033015c00c81b1235a0c6c1fb8209292a040a008c0030022017c1f2831700ce0c5438783b900be015c00c94990af200ac0d280ed0505004600180570032004400394ad0b9600ce015865f1e9d0046a4c802b0013000c02b94ad0031000e00480a70eaa002402f805700320044078803b00564e142fd81530626000c3739039064a0b3416586d10066322c38282008077015c00c80f1018259949e5800300760a9420281e50c8100ee02f8057003210f40df8fc50da21b647e58fc903b6166c1658cde802300ec13c807b0022070c16e805f06220d740d7809105ea00aa048c07b001200ec04d805700320afc0e2407b807609e4004830506ba06bc001869700aa024403d82488123000c02f802b032e46ea03dc0570032047c00483050b6a03bc3c78cd700360e3c3c68156807706bc004805f007601ec0088003068e0f8c323828280f701ec124800280f7002404d803b035e002403d83e3065a0eaa03dc05700320024057805f0c8e04140158321057e0c5201dc28b00760cb41be403b80220d1c00140118012015c00c811b01350026004803b0006015c00c8011145e092201dc00900ae006400881848013015c00c801100f600ec3aa8057003202b402f811b0012056407a831b079e082408a81130bfa009ca7d82628077015c3aa80190022071c01d871d013e1b148a0807b052202b479480910616162c8a5407b80ae00642ac807a81230d3c9f48090813f015c00c875500220614001803b0e3a450404f86d901664552057c05f0329027e01d871d00061b4436b8219239e414204dc05f087a06fc0a74093a79a01e6022819c80af02bc03c8057293200aa03cc0af00ae0d9404b807901ae030c09f81310dfe0a4c12b9035200a06ec13780b5090a04f41eb8ff3204e3d4c148809f018d015e02b83e501ba0d9202bc0e5000e0acc03c82e1012600ac04d80572cca0eac19783e281cb04c407281e90365035e1e183b906e1030e06180790dfe01fc06b40c3826216cc0de80c3043906f62d9808512f6097a065c5b10b8e05644bd80cb041106b6108802683534bf40fb419d8096054a0cdc71d032600020cbc8790fda21b48b9948727f20c420cac441086a0c4206ec0dd000d048eaaf822881bf160c2c480de820b0c5c1cd83e481eb00ac07a8105080d03d621582cf0802399a071d2f9018a428206ac0d501c6036407240e381aa04fc1d240d5827e08ec071906f01a9038e11d91650b6a04fc07a881b1d6a0894071822d147503d612080f50b920fac22e8429127a056c17c40818102048a097cd6d21b1031e063864900d20954097418b89c21e4a0c4c02f055202320c2c1850005061e0c38189223a0aec8974189861a0b6c8864187a20a439c17390f2818b03140599038818b19d40628750824f049c7894183805e55646484123824643ca093c12721e905fe3659032824744341728f10821f0f3c068410d815a03f676082ed2015036e18f8eca8167189433a80db0166000a06dc6250c42036c275950f019e031401586d72381036e33b83230032031631280b38c420662041c6d70103020415d82ed1df50206873831f1e0d01d60f28d3129be4d34073402381de054c0c194ad01b23d7401186c50b663524a49855f03e20432011c1830106008c0e385b31a92020403a871d01661d3c0c58cb11f7a06fc7e686150c0a0cac09040b38246319203ac5b3010238a49ac80db02fe042c0c381830106008c0ca810f038e02cc9cc874f0bd23ef41bb858f014a054403a826d049902ce5d1819d18c902060c180830046071c2d98d490312517c60a8c5305ba06a41ed81ad10da45cc8b7823b25422e8ca6286b3010208bc07e96550b1d02060c185b31a92305420a81ad10da45bc11d8ba31a2e1c2c38492a10abe21cc40b87d110ea008c1e181c7032e066c2c7817101660204b2a85fb06de166407e80cf018a0da20d6c5b31a92148a0d4c1830046020ca2f825b18a506460a38f6a8313008c2bc8189185205c407c8c308313008c2bc818301060ba4629817101f231920c1c2f7004505ee0589592810716cc6a48c2101062ebc09f8c7f23de0cb462140838b663524610802302f631fc110808282f7170c0e38131081e06241e381792b22042c35692a102320c22011c17b01de1e84011417b81b208745718f5d02ce2b4413a948f15b5043660a8c5315c60d0c41e8bdf0bf60a3a047c08f021a3b041868ec8821b0a74086414d9d560b9c753412785ca0c7c887410da0220c7c1c1410b8b661bea01bcb65006e2da207fc0ff22223c5417290f6820301dc08982c7004e05ec0c8403d9fae422401e8ef681ff03fc87482ed1df903fe18f837e81f700dc5f640f38e3a0004646812081a70bcc762408f87063b12044cec9035a3b1a00ec01d0112404415d902081130c34173900a80f709440e182790656092a015c089048e03fc209808f0056004415183730766504403d87e501ba45bc685833680f7023c03d802a811f0dcc0448247011e) (q (ReplayFast.packedGroup 6 0x1f4090804d06920982041c1f502a603ac078810301064fc40cc94c1079e09c2041c1f502a603c40f98f5d01820544081801b022a020c34984e300aa025c05180e7064e07ba051c15309c6085c3418379021e08f411340978106040c0fa815309c6045404582170dba06ca045c1f502060454073807d05a603ca041c1f502a603ac0a88115020606649e683f9265601ec03bc08307a61c7c169941700fa1b9402680768107040c0fa815301d64cac2fa93cd02a204541e78fd501e501de02f915080cb11b40cc8103061a0c7c236801b022a04c434980550182020c0a981510116085c03e80772772123c9a68ee704123c8431a8659061e05843688063044207ec1cf806504fe202a045c083020611b407f808308da039c0a980f11a220672041c10308da045405a407b8dae0202021c04300f605240a884f301ce00bc03d814900861b140a8807926564acc08c801280f700bc02186c5011200ac32780930105010e362802f0086022c03d80970056541489d40979b32061c0a480712772028c89e407b8116010c6cc802f012e061c0a48071277201ec051c0cb0036150204bc0430d8a00bc044802b2a0a1b448ab408b815e025a02dc0af0b1d010e36b802f0dfe028c36280890dae1b2c89f402f81b600bc26880430dfe1b5436b9132808700bc26684d1098e02c408180430dd603b437f83db011604c486290d121b2432c0c083fb03223cf2021c0df02f20f0c081802f01621bfc26683d702624314868821520e64b3c021402f8206054c0bd805b005e054c0678103025e036c08980c502f23d740bf806705521bfc07090911fbd05fe58b844717d9031606d86d7005e054409780db02fe0314051c6d5205d016e081812f00ce036c02d818f014500c637f8eac805f054c01880db025e00bc0c6818f8dae3b120c6c10300ce028e1058ea4805f040c097806701b600bc0518075031a132c164822f0dae03820c6c103005e028c03a8151025e06340f380e6831b040c03380db097e13cc0a480e184161bfc10c80e11f0101d60a8818d031e0574abb80c70eea01d202dc03102a500be1488153005e00c6081817a805f040c097806701b6016c118810300ce04c437f82191fbe00c40178f8100ba12fc7c3405b8416054409886d70daa07547eb903502fe40bc017862309e6016c02e8fe88463054409886d71fae05fc01784f300ba3e0a0bdc0ef031904be08181310d8a0a4c11884bf09961bac076812f03ce0f540bd402f805e32443d98188825f1bfc84883db0116432c097907284630a4c36280db020604c4118823b00620f5c0ac808b1ff108ee11d83d702b108ee1ed808b1ff908c61788150845f3dcc0eac1d51ff9079ea458d3081b71bfc82740c5823e17da040c0db018a08c404040db818a036c7838f1105ce3c7a06dc0db053a0bb488e40dba25e0bcc88640c5818a079c06d8f1083cf031418f9030818b3664117823b03ce015c0cc804b04824f340624241833203042a081aa83cf39f4716862503cd0316062912e847708bc77d8f1f0463189423c8056845f08bc77d82311e3a0a647884231846214f465a8d99038908c665a8d99035508be14e9030845b04540d5c057038a012c99585f90bea06ac28d414d829a3aa2114cf8905ce3e3a02fc05f1e160a74889422787160c7c17690ea844b0bcc1738ea8824f193c01540898c9600aa02cc08900b20cfc156900e8107020c09386cb0101088675b8eb3061a3ae210ed3bb091607be03b81ee8433082c7c64059811240ec02c9010842f4f4413e815081d30f4407441ad8e661a720c2c13d030a06b49534215869e1fd41f341c38c4a070a0c2c0c1042616ba011c0c10309000e01180028217042c00140df81be000a103c2c5000505160a28002802b00540014205840a000a100c2e3000507a610e80028083010400141df84e6000a0ccc1990005076ea708002838b0a1c001416b82d6000a0e1c207000502ae0558002837b23a4001401f803e000a0ddc3e1000506e62e08002836b534c00141b38bd6000a0d7c97b00050696a2f8002833b326c0014197922a000a010c02100050656a218002830b51b40014159a732000a0abd27b0005053e94d8002828f47a4001413d8b8a000a08dc5dd000504562c280028227160c00141058b8e000a081c589000503d62e4800281db1d3c00140e58bd2000a06ec5e70005035e2f180028197177c00140c78b66000a060c5b10005027ea4d800280cf019c0fe407b83720abc89b406780f6073400185c70b62027c2738d5f00ce051ca4d80cb24f6133417e40678006027c6af8151023e030403340c58616450a04fc0030b62027c66b84e902a6000c2e380450ab649ec08c949b040e1334059409f8006138c04f80c5013601c406580b2818b01ec27180c4813f01ec2718091013e031698180e681870f9c93a8188818302bc00340b5816601c404d40af8006032c05740b380064a9404b91e90136051c05940138006006c2e385b1023e004c26740b3a7724b7a057c0030b6225ec8f484ed00f22072053c4cd013f131c04dc0030b6213a40a3927a812f000c2d882fb24f6051c088407b80f602440a992f1000647a403dc0030b6248c403d8151023e000c2d880cb0b1e132c26284e703b617aa048d2a5000501ee001807b0b8e526c48a84d101c501ee001814725bd) (ReplayFast.packedGroup 6 0x640b2402980a200a4844802d00fe01d600a8f7306ee01d2043c0df00b5014680e805d00fe016c098808d0eee493c043805101be005402d8067075205940da81bd0cf22a341ed8aa501b21e5453c405183a240b403f805102a5021e2998645069901460e4901d1ee6016c02e8131011a1de49048051005e138c138900d01863f5a028c05b06ce0dec1bb8fd700a2097430f9133099643da02dc091002a016a020c13d0b561cdc8de855c807f015404840078016001a007c00f007e0102041c547043901f602a81dc80f7011404d407782e205dc53b406b801202ca031c70d0ef6090c0e5937e80bf03141ec4055802a163a011c291020a01ac01193150182015425f80d680ab005400d806b0046015408280c101ae0a4402f858f27e2325c2a0405f80e2018a011c06b020a030414884e9004601c401f805f098e035a011c07700aa0a440118c8c80ef0a44060819900d604143278621275e035a035c291036600540358199051a01da035c291033a06cc048806b0dc205b2035c09102ae0a4400a806b00aa1822035c0c100d6069c276407782ae0304274806b01cd014e108805304120c0a030c06108e2006a02ac29123ca0152031c4c3008a017e00a80ba80ab01540ab404382ca044c021404da96e4cca011c199187e051a00bcceb002e52f200ac00b00121d4c0ce400b802a002c05f4013884208d2005c0150122040c01180090016013400981eb0115004e00480230122040c00a800b009a004c02f80cf24b5017e00480230122040c00a800b009a06a4040404da7e24c2c03e82fb05aa03ca005c0910236002c00981030046002402381eb20ee013409681470caa21a2026c091020601da023c10f024e023a012c70d08c100561e88013016e3934048800902060f4434180e90016008c0008193009a048404383230d99002e00980910206008c00480250036002c1e683d101d21a0c0a98151291603ac13594c90e3a109c090807b1cda017c40e822c801702440818013004602fc00580ad043e0a1406d400b8016024401280150206008c004868300c641dc023871d01060134090834908d5020e34190d31f8642c489a829b072605540ba8b0c808f004cb16400b802602440818023001207c40a880470d06532400540559eca06ca005c0bf023655e400d8cff024201ec38e800b00bd011e04881f102a6011c0a881030046002410f827d0702020a00ac023295a1a42009c091002606540f982b880270244081801b002603042218023001206748d680cd08a200540ef819905be4fc418040158d2601540e28163044600543dc40cd818246ccabc801503be1ee40e240138122040c0668017002502de011871c80df011405b806f017a4fc416840b38b1e0242057c1c7037d01b60368113005e012c06080ef244e06fc07a83ff02a208e444383f303ca0d641c3406d8b1e151c03680e6812b037c04f408381fe4f34041400980120242049c48502ca135402781c281170434040c1570366019481780d323e501de086801c8013002408a871c8013002408a84028013002404a8103022a02ca004c15301d6040c18980c102a2006c08a807709e609f408280090dca040410884e30b5e05840fb808b02d20f3c103407781fa054c07581030182054400d81150d8a04649f8809302be4cac2718081015e046c0d880091f5a16bc0ae807703ed0466081810f81ce04360ce80e3036503f60818313018205440a9811507f259b40d8819d023e139c24783a7036503ee0ed869080cb0194176829d2041002e06081ab106e2074007800b04ed038620f90a681b7041438d81b28137026caaf814681a3059c834400380060012067d2b30365032e025804f127902d606380b4818b11140df40b5832a109415a81228087010c05a90c7053a432205ac2f305da433a04bc14d012e3e141768f8a814308bc7624097829a089414e8f8281070d0481382f31d99017e02f91351e4a0bb4890406380c64dd40a9808180964cac2fc927f02a2006c0398fad038901b609e8151003601cc0c5406380da039c2a3807d2696018c04084f1037e07b467f812080db02040f592d7007e1bd40f5806d0a8e0072040d22101ce151c002934b0e1a018a03dc1210e3a018a03cc3c91b85019676482e71d85010e7778eed05ce3bca012c103022a019404180250126085c021815900f207ac05684830c9a000411e8121078a3f04860909f06660e7c299826480f3040c08a80970049010e0818115004a085c0498065021a1a0a012c083022a040c03c809503e202b4050807b27e2460c17d881d24b63d741c285f50e3e03440219317004a02040bc8bdb17da0af458b40819eba05640ec823d04523e5203dc079022a040c05a407981060194081811505b2032c081811500ca020c04082d902a6033c0a893f100f2460c40e80c501de01ec2fa8fd519fe05fc07d81790cda2f8a040c2d902a2071c098871d01964fc403c881d0dca0204279941719fe048402f90972156060c79240cb8e3a039c031807d05120482062c0792655025e10b809300ca03f2041c1f502a6033c0a881f3022a040c7ae80f101d6020c1e883cd04d2025c27193cd07f24cac02185f51faa02bc0bc829702fd02be076815e812f020c1e881f502a603ac07883cd04d2045438e80650206025c051c0ed0339025e34180e700c6))) (q (ReplayFast.packedGroup 6 0x11428b802d003646f401b4057802227c432e8011272627ba029c011041e41dc017819a806b00443878035293227e2017c201003603042a18090801b004408282010122014c00694f9037221a4279802e80a704140048011018213e4055903d0a7a052c27685a301ee0122014c1050022014c0608637002a04cc08b81c50a8214540d9814119ae11dc07b81370051014e08280c10c6e083431d812b207901467308540808f002402340498182061200fc009003d0116060857c807f030495340178a96005a01bc1132585008e0118b16805b0844016402780461a0a00ec00b03d1006600880fa801f0044038955e801304140088019007e031c06b820d0012007400281af0036009c00794f92079009e0828011007e031c00c801d000a06bc00d80d7041a1504013401d80c600dc1214019803a028c00c800915ad00fe004801d014600fc00c8ad6807f0074051801929322d0201bc40b01a10076008801d04021a4200ec0490032008c004803f003a2a0435384352b8e4b6c7338acb02ce0ea41f6401d820a027c2258049007e04140088037010a0154011801b001203043538135008a139c31b92ff250e0fe400e8e3707aa01ba01fc03f009200dc00c800900a22a049b38ab080a3041404f804900a2011608280c101ba00dc04281470372015c02286e3003901460088037010a006c00481370182324c953853d0115012601b801900120bdc8b28345156100de0088019001227e4051861b0466298200cc105003203b40cb40278102009c0874019802204e43878018803b044c00d8c930a82020200cc105013e00dc00081e3076a10bc2af8113020e00743308018803b020492d801c806f0044004803713f600f60b985790e1e03e49bf94bb02ce102c8348a10806f041401b809500d6002401b803d10fe45dc9c995470f7e2a0a01ec105006e025400d80090e1e10ec04f80c1291a1d1c54b86ad041e020c0fc40378e1e00442bc83b901720014000957f200a410481a8113020e02148138ecd05ce0e24824402f8226022a014c1130366039c325819901ce06dc01540278196070a011c029004606940a24023802200bc22f8029020a566c09581250d7a13dc0608091006e015401188d1098a121c0139389005a042201bc58d0a81008e0149405004600241758011000a549401b403580224e3a017c0290d7a04147e886a703324c5427b4029805e002401480ed088a0682014c09d00220024014803d005e035401a843500461d345034035802228440b7803514c100f60088078807700440cd402980220024014402f8122004401d86a70182139c08284ed10d2012435c806101ee00bc01e80550102123429e8184807b0044082819d01da0254089803d0009012635c86e12626132c072403d802254945af403b8146004451d402f8022002405e802f048a1224a3e8146805f0044004954902ad00a601189f2804311040b54019882608da008c05b020a168401080c100a6027c10081970222008c04382090052054408f8019097e1314279848709ce032401681090022073401d40118ea647b416982d70022113c1ba402d8e6e14640e24019820a016c04f802902a2047c2d080c102220824078819700a606cc01e847100321ae435b813b03ae068a00cc05b0b42041404f80c1022208240d9819701e200a40a8811f007a138c04384cb004200b4098801906a620443bf8023040200bc9688d331d6200ec02d81310db21b5c84981891e3d00ee5b6952517d900be082805b013e0304088819701e21684104802902a2047c0d9803d09c600bc265803b1db900f606084e709ae1b7c9728d550d160a3490881fe8053029c02d4021802a47bc07a805b09e21fbc08e8c9f177213e405884c9098639c42b5805f007a131c7b8829f0a3a3fe200cc09100323b14010805b016202640248029010e016c08980151ffa3e8c1ec83d7033e41dc0858af516d204841de40298052012602d80870162044c38e800107920482014c05b1ffa134410d8fd708b640d2010c0211ffa005402d80210052044c058820302f900f60be822b037d00a604383390141008602d81130032008480e80150052134490c805d00be00f4024896e807b005402d811300ba017c2688021007a01260a980512b8500f602d84d124323b8c034864909963bdc7eb803d02a6012406f405d80b613440a9805b0cf20b2414884d124323b8c00a806700b61344265803d1fae01a43248ef70093054411f8ea900921ff41a540498c3e482467d402980b60054014805b0226005402f8c9f037d00a605880e700ba054a010c05b042608440528caa8033407400a807f0052008403a815300320124073805d89c601b2024c07f02a201cc0a9801524320174164804924de570c18382a7089e0f6202ec07f1fd6192402e805b026242244b78362803300647d1407580323e8c02d80150182053c0d781be804300640104051854e464a010c07f1f460084102402d80b6044c0574029802a00b4033805100ea00a486a4075805a01fc03a4051805a01fc0288075810e0592028c015005a019c0ac805b0cf205f2016c0191f4601fc0a88153047e08ba00cc019005a073c7fe402d810e039400a806700fe0594014c6e10365006603f802905523f5ca07801900520aa47eb807f010e072403a401980520aa47eb829100fe) (q (ReplayFast.packedGroup 5 0xcc0178001000e00b40008003000e0244089800b00d2006c0028029006a2a42002c001001601a4003809102260a3c00b80c102ae016c00d805080030244000811300720012000c09100aa018400f800f20ee0244004800d0a8e00040188019012d0006009801f001e41dc04885470a9200240ca800d00be006400080150e4e00441e580428033007c007844522da009a00ac061001a3b22009c01f001e41dc048854700c20034147801703f23c3c0718f18801f004c048800d001e044c030801b008e324c02581c309c609040404013801a015a004c00900c20034009801b008e3b1464992fd009e20741208064802700240308329001a3b1a004c00d0026003c00f9077038e056c11580730382002400680138226024a004c01f20ee056c1158073027e00340e387af00260024073854700b1004e0e381c080230184194828f052a0384011400d8022080400640118e3a0054007800d0226387400a800d038e02a401b400f8722000c012400d838e012400a801f0022476c036801b22da49b400783cb07ea004c00c800d00f90066033805d04cd00460018015003a00640e3801100420ea4037802b00ce59b41c2949915f500860018015003a00640e38049003e008457d83cb00de01748024021865201fc070401d80060054a4c803c8033000c0e38011002a0ca41b383c300ee1bfc7c88f7f00a63e4c147803d0286010200ac1c7009a030400f9077041e071c04880330402131c266918502c207140d98199107e368a004c00900d607e2001c01500320074a9280c7035e000a00ec015003a007a00ac01500c6008400cc03b0031005600c8015004200ee02d806e802b06ec00c8007002a00ec5414019837601c403480450032002c18e803e80e306ec983804480df0a3c00b902e80c75494002405b80120432026c06300b60132031c157025201ec031404d801e051a008c01100990026004812680db004405a406b80120222015c009005501a600481fc80cf00240e94063802253e200bc323002d0186042801680bf0024105405d80120e02002c0110009016e008824480af3ccc00b405380220e22024c011017901160048898808300245cf403f80122d4201ec009160d00ee1a88016806b0cf400b402f80121d4a00bc0170896007e060801e805b41dc107802e802f0054008801713f600f4530401780a600ec005802d002e06cc0ab81ad0082044c014800c802f0024082801100a600ec0f0800b01821214093848d00360a3c31b863b006a005c6ca803e802f004400481e1051e14f400b80570652451a016d2cb005a1214246854d00360122016c011259606cc0ab95972a2e) (ReplayFast.packedGroup 0 0x182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38391 : (runProg 6 (evenMask 217) (s38391,get4 s38391 0) p38391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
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
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h24 h42 h60 h62 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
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
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s38391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R (R Z7438 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R Z617 u80 80),Z4746,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1495 93),Z5433,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2512 113),Z6494,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z148,Z3883,Z7532,Z148⟩,⟨Z968,(R Z4909 u91 91),Z968,Z968⟩,⟨Z1789,Z5743,Z1789,Z1789⟩,⟨(R Z2678 u124 124),Z6660,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z308,Z4135,Z7750,Z308⟩,⟨(R Z1143 u88 88),Z5063,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2047,Z6108,Z2047,Z2047⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z6848 u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z496,(R Z4374 u91 91),Z496,Z496⟩,⟨Z1355,(R Z5223 u91 91),Z1355,Z1355⟩,⟨(R u60 Z2262 60),(R (R Z6306 u16 16) u80 80),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3366,(R Z7254 u58 58),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R (R Z7455 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z718 u80 80),(R Z4772 u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1527 93),Z5495,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2549 113),Z6536,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z3992,Z7581,Z178⟩,⟨Z997,Z4939,Z997,Z997⟩,⟨Z1826,Z5988,Z1826,Z1826⟩,⟨(R u102 Z2770 102),(R (R Z6733 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨Z340,Z4174,Z7785,Z340⟩,⟨(R Z1195 u88 88),Z5092,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u42 Z2158 42) u46 46),Z6154,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),Z6870,(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z522,Z4426,Z522,Z522⟩,⟨Z1382,Z5258,Z1382,Z1382⟩,⟨(R u109 Z2316 109),(R (R (R Z6338 u16 16) u58 58) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3454,(R (R Z7298 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R (R (R Z7471 u16 16) u58 58) u80 80),(R u65 Z63 65)⟩,⟨(R Z774 u80 80),Z4802,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5572,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2587 49),(R Z6572 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z4035,Z7688,Z194⟩,⟨Z1023,Z4968,Z1023,Z1023⟩,⟨Z1847,Z6024,Z1847,Z1847⟩,⟨(R u103 Z2832 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z366,Z4215,(R (R Z7817 u64 64) u104 104),Z366⟩,⟨(R u24 Z1213 24),(R Z5127 u91 91),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2220,(R Z6202 u104 104),Z2220,Z2220⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R Z7053 u16 16) u80 80),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z562 u91 91),(R Z4495 u91 91),(R Z562 u91 91),(R Z562 u91 91)⟩,⟨(R u60 Z1428 60),(R Z5328 u91 91),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2395 45),Z6376,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3505,Z7343,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3859,Z7492,(R u1 Z100 1)⟩,⟨Z921,(R Z4838 u91 91),Z921,Z921⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5643,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2628,(R Z6606 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z281,Z4079,(R Z7733 u104 104),Z281⟩,⟨(R u93 Z1076 93),Z5002,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1968 102),Z6064,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2871,Z6809,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z447 65),Z4300,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1287 93),Z5195,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u42 Z2243 42),Z6260,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3319,Z7088,Z3319,Z3319⟩⟩,⟨⟨(R Z591 u16 16),Z4571,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1471 29),Z5368,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2482 u104 104),Z6416,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3596,(R (R Z7409 u16 16) u80 80),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3668,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u1 Z18 1)⟩,⟨(R u45 (R u29 Z637 29) 45),Z4753,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5443 u91 91),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2516 113),(R Z6502 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z162,Z3975,Z7537,Z162⟩,⟨(R Z984 u91 91),Z4916,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨(R u103 Z1798 103),Z5853,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2693 49),(R Z6680 u58 58),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4143 u91 91),(R Z7769 u104 104),(R Z322 u39 39)⟩,⟨Z1148,Z5073,Z1148,Z1148⟩,⟨(R (R Z2052 u38 38) u39 39),Z6116,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z6853 u58 58),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z506,Z4379,Z506,Z506⟩,⟨Z1359,Z5231,Z1359,Z1359⟩,⟨Z2286,(R (R Z6314 u16 16) u80 80),Z2286,Z2286⟩,⟨Z3384,Z7263,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R (R Z7459 u16 16) u80 80),Z35⟩,⟨Z722,Z4780,Z722,Z722⟩,⟨(R u93 Z1532 93),Z5515,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2553 113),Z6546,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z182,(R Z4002 u91 91),Z7591,Z182⟩,⟨(R u24 Z1001 24),Z4946,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1830,Z5996,Z1830,Z1830⟩,⟨(R u102 Z2779 102),(R Z6756 u104 104),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨(R u103 Z344 103),Z4194,(R Z7799 u104 104),(R u103 Z344 103)⟩,⟨(R Z1199 u88 88),Z5102,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2191,Z6162,Z2191,Z2191⟩,⟨(R u60 Z3062 60),(R Z6883 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z531,Z4451,Z531,Z531⟩,⟨Z1413,Z5271,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3462,(R (R Z7305 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R (R (R Z7476 u16 16) u58 58) u80 80),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4813,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5588 u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u49 Z2591 49),Z6580,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4052,Z7699,(R u65 Z226 65)⟩,⟨Z1030,Z4975,Z1030,Z1030⟩,⟨Z1854,Z6034,Z1854,Z1854⟩,⟨Z2843,(R (R Z6787 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4239,(R (R Z7831 u58 58) u64 64),(R (R Z400 u80 80) u88 88)⟩,⟨(R u24 Z1217 24),(R Z5134 u91 91),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2225,Z6218,Z2225,Z2225⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z567,Z4513,Z567,Z567⟩,⟨(R u60 Z1433 60),Z5335,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2412 109),Z6386,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3547,(R Z7387 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3866,Z7499,(R u1 Z104 1)⟩,⟨Z930,(R Z4845 u91 91),Z930,Z930⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5659 u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2648 60),(R Z6616 u104 104),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z285,Z4102,(R Z7738 u58 58),Z285⟩,⟨Z1091,Z5015,Z1091,Z1091⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R Z6072 u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6815 u58 58),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z465,(R Z4322 u91 91),Z465,Z465⟩,⟨Z1321,Z5202,Z1321,Z1321⟩,⟨Z2249,Z6270,Z2249,Z2249⟩,⟨Z3325,Z7093,Z3325,Z3325⟩⟩,⟨⟨Z599,Z4675,Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),Z5378,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6424,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3616,(R (R Z7414 u16 16) u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3696,(R (R Z7447 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4757,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R Z5450 u91 91),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2521 113),Z6510,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z166,Z3980,Z7550,Z166⟩,⟨Z989,Z4923,Z989,Z989⟩,⟨Z1818,Z5962,Z1818,Z1818⟩,⟨(R Z2731 u101 101),Z6696,(R Z2731 u101 101),(R Z2731 u101 101)⟩⟩,⟨⟨Z329,Z4150,(R (R Z7773 u58 58) u104 104),Z329⟩,⟨(R u24 Z1158 24),Z5078,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2083,Z6134,Z2083,Z2083⟩,⟨(R u60 Z3009 60),(R Z6858 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z510 u106 106),Z4401,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1365,Z5241,Z1365,Z1365⟩,⟨(R Z2293 u124 124),(R (R Z6322 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3422,(R Z7275 u58 58),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R (R (R Z7463 u16 16) u80 80) u104 104),(R u1 Z39 1)⟩,⟨(R Z747 u16 16),Z4788,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5526 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2557 113),Z6556,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z186,Z4012,(R Z7610 u104 104),Z186⟩,⟨Z1005,(R Z4954 u91 91),Z1005,Z1005⟩,⟨Z1834,Z6006,Z1834,Z1834⟩,⟨(R u63 Z2796 63),Z6766,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z353,Z4202,(R Z7804 u104 104),Z353⟩,⟨(R u24 Z1205 24),Z5110,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2205,(R (R Z6174 u16 16) u80 80),Z2205,Z2205⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R Z6932 u16 16) u80 80),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨Z543,(R Z4471 u91 91),Z543,Z543⟩,⟨Z1418,Z5303,Z1418,Z1418⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6352,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3488,Z7310,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R (R Z7481 u16 16) u80 80),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4820,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1645,Z5598,Z1645,Z1645⟩,⟨(R u113 Z2605 113),(R Z6590 u58 58),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z255,Z4062,(R (R Z7709 u58 58) u104 104),Z255⟩,⟨(R Z1037 u88 88),Z4985,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1864,(R (R Z6044 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u24 Z2850 24),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4258,(R Z7840 u58 58),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1221 24),Z5144,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7078 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z574,Z4534,Z574,Z574⟩,⟨Z1456,Z5347,Z1456,Z1456⟩,⟨Z2435,Z6394,Z2435,Z2435⟩,⟨Z3566,(R (R Z7400 u16 16) u80 80),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,Z7516,(R u65 Z118 65)⟩,⟨Z934,Z4863,Z934,Z934⟩,⟨(R u102 Z1750 102),(R Z5693 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2664,Z6630,Z2664,Z2664⟩⟩,⟨⟨(R u102 Z289 102),Z4108,(R Z7742 u104 104),(R u102 Z289 102)⟩,⟨(R u24 Z1107 24),Z5043,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2021 103),Z6084,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2928 113),Z6832,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u42 Z475 42),Z4330,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1335,Z5209,Z1335,Z1335⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z6282 u58 58),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3337,(R (R Z7191 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z606,Z4734,Z606,Z606⟩,⟨(R u93 Z1487 93),Z5418,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),Z6434,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3632,(R (R Z7419 u16 16) u80 80),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R (R Z7451 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z4768,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5460,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2526 49),(R Z6524 u58 58),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z3986,(R Z7564 u58 58),Z174⟩,⟨Z993,Z4927,Z993,Z993⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨(R u62 Z2752 62),(R Z6712 u64 64),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u103 Z333 103),Z4167,(R Z7779 u58 58),(R u103 Z333 103)⟩,⟨Z1187,Z5088,Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z6144,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6862 u64 64) u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z516,Z4406,Z516,Z516⟩,⟨Z1374,(R Z5248 u91 91),Z1374,Z1374⟩,⟨(R u45 Z2306 45),(R (R Z6330 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R Z7292 u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z767,Z4795,Z767,Z767⟩,⟨(R u29 Z1565 29),Z5536,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2577 49),Z6564,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z190,Z4031,(R Z7620 u58 58),Z190⟩,⟨Z1009,Z4961,Z1009,Z1009⟩,⟨Z1838,Z6016,Z1838,Z1838⟩,⟨(R u103 Z2819 103),Z6773,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u24 Z359 24),Z4210,(R Z7808 u104 104),(R u24 Z359 24)⟩,⟨(R u24 Z1209 24),Z5117,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2212,Z6194,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6951 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z556,(R Z4490 u91 91),Z556,Z556⟩,⟨(R u60 Z1423 60),Z5317,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2383 45),Z6364,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3496,Z7316,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3827,(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u1 Z90 1)⟩,⟨Z904,Z4827,Z904,Z904⟩,⟨(R (R Z1656 u80 80) u88 88),Z5612,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2615 113),(R Z6598 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4070,(R Z7720 u58 58),(R Z270 u38 38)⟩,⟨(R Z1041 u88 88),(R Z4992 u91 91),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1869 u104 104),Z6052,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u24 Z2859 24),Z6800,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z429,Z4270,(R Z7849 u58 58),Z429⟩,⟨(R u24 Z1227 24),Z5179,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨Z2239,Z6252,Z2239,Z2239⟩,⟨(R (R Z3315 u124 124) u127 127),Z7082,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z581,Z4539,Z581,Z581⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5358 u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6408,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3575,(R (R Z7404 u16 16) u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,Z7524,(R u65 Z128 65)⟩,⟨Z958,Z4905,Z958,Z958⟩,⟨(R Z1762 u106 106),Z5712,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2673,(R Z6644 u58 58),Z2673,Z2673⟩⟩,⟨⟨(R u102 Z293 102),Z4126,(R Z7746 u104 104),(R u102 Z293 102)⟩,⟨Z1128,Z5059,Z1128,Z1128⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),(R Z6092 u58 58),(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,⟨Z2942,Z6841,Z2942,Z2942⟩⟩,⟨⟨(R u42 Z479 42),Z4350,(R u42 Z479 42),(R u42 Z479 42)⟩,⟨Z1348,Z5216,Z1348,Z1348⟩,⟨(R u60 (R u42 Z2258 42) 60),(R (R Z6294 u16 16) u80 80),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3352,(R (R (R Z7199 u16 16) u58 58) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z613 u80 80),(R Z4739 u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1491 93),Z5426,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2508 113),Z6442,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3641,(R (R Z7434 u16 16) u80 80),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R (R Z7440 u16 16) u80 80),(R u1 Z4 1)⟩,⟨Z618,Z4747,Z618,Z618⟩,⟨(R u93 Z1496 93),Z5437,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2513 113),Z6496,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z158,Z3885,Z7533,Z158⟩,⟨Z969,Z4910,Z969,Z969⟩,⟨(R Z1791 u39 39),Z5774,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2679 u124 124),(R Z6664 u58 58),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z314,Z4136,(R Z7753 u64 64),Z314⟩,⟨(R Z1144 u88 88),Z5067,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2048,(R (R Z6110 u16 16) u80 80),Z2048,Z2048⟩,⟨(R (R Z2997 u106 106) u126 126),Z6849,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z497,(R Z4375 u91 91),Z497,Z497⟩,⟨Z1356,Z5224,Z1356,Z1356⟩,⟨Z2273,(R (R Z6308 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3373,(R Z7257 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z7456 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z719 u80 80),Z4773,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1528 93),Z5499,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2550 113),(R Z6538 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z179,Z3994,Z7582,Z179⟩,⟨Z998,(R Z4940 u91 91),Z998,Z998⟩,⟨Z1827,Z5990,Z1827,Z1827⟩,⟨(R u102 Z2772 102),Z6741,(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u103 Z341 103),Z4175,(R Z7794 u58 58),(R u103 Z341 103)⟩,⟨(R Z1196 u88 88),Z5096,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),Z6156,(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R (R Z3051 u91 91) u127 127),(R Z6871 u58 58),(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z524,Z4430,Z524,Z524⟩,⟨Z1383,Z5262,Z1383,Z1383⟩,⟨(R u109 Z2317 109),(R (R (R Z6340 u16 16) u58 58) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3456,(R (R (R Z7299 u16 16) u80 80) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R (R Z7472 u16 16) u80 80),(R u65 Z64 65)⟩,⟨Z776,Z4803,Z776,Z776⟩,⟨(R u93 Z1581 93),Z5573,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2588 49),Z6574,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4036,Z7690,(R u1 Z195 1)⟩,⟨Z1024,Z4969,Z1024,Z1024⟩,⟨Z1848,(R Z6026 u64 64),Z1848,Z1848⟩,⟨(R Z2835 u127 127),(R (R Z6784 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4231,Z7818,(R u24 Z369 24)⟩,⟨(R u24 Z1214 24),(R Z5128 u91 91),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2222,Z6206,Z2222,Z2222⟩,⟨(R u63 Z3229 63),(R (R Z7068 u16 16) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z563 u91 91),(R Z4496 u91 91),(R Z563 u91 91),(R Z563 u91 91)⟩,⟨(R u60 Z1429 60),Z5329,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6378,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3506,(R Z7375 u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,Z7494,(R u1 Z101 1)⟩,⟨Z923,(R Z4839 u91 91),Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5653 u91 91),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u60 Z2645 60),(R Z6608 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u102 Z282 102),Z4082,Z7734,(R u102 Z282 102)⟩,⟨(R u93 Z1077 93),Z5006,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1969 102),Z6066,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2877,(R Z6810 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z452 65),Z4314,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1299 93),(R Z5196 u91 91),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u42 Z2244 42),(R Z6262 u104 104),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3320,Z7089,Z3320,Z3320⟩⟩,⟨⟨Z593,Z4572,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5369,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6418 u104 104),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3613,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R (R Z7444 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R u45 (R u29 Z638 29) 45),Z4754,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1500,(R Z5444 u91 91),Z1500,Z1500⟩,⟨(R u113 Z2517 113),(R Z6504 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z163,Z3976,Z7546,Z163⟩,⟨Z985,Z4917,Z985,Z985⟩,⟨(R u103 Z1808 103),Z5954,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),(R Z6690 u58 58),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4144 u91 91),(R Z7770 u104 104),(R Z323 u39 39)⟩,⟨(R u24 Z1149 24),Z5074,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R (R Z2053 u38 38) u39 39),Z6118,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6854,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R Z507 u106 106),Z4380,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1362,(R Z5235 u91 91),Z1362,Z1362⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z6316 u16 16) u80 80),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3385,(R Z7266 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨Z724,Z4784,Z724,Z724⟩,⟨(R u93 Z1534 93),Z5516,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2554 113),Z6548,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z183,Z4006,Z7599,Z183⟩,⟨(R u24 Z1002 24),Z4947,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1831,(R Z5998 u104 104),Z1831,Z1831⟩,⟨(R Z2782 u126 126),Z6758,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u103 Z345 103),Z4196,(R Z7801 u104 104),(R u103 Z345 103)⟩,⟨(R u24 Z1202 24),(R Z5103 u91 91),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2197,Z6164,Z2197,Z2197⟩,⟨(R u60 Z3072 60),(R (R Z6886 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z536,Z4452,Z536,Z536⟩,⟨Z1414,Z5272,Z1414,Z1414⟩,⟨(R u109 Z2323 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3463,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R (R Z7477 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4814 u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1606,(R Z5592 u91 91),Z1606,Z1606⟩,⟨(R u113 Z2602 113),Z6584,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4054,(R Z7702 u58 58),(R u65 Z232 65)⟩,⟨Z1031,(R Z4979 u91 91),Z1031,Z1031⟩,⟨Z1858,Z6036,Z1858,Z1858⟩,⟨(R u24 Z2844 24),(R (R Z6788 u16 16) u80 80),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4240,(R Z7832 u64 64),(R (R Z401 u80 80) u104 104)⟩,⟨(R u24 Z1218 24),Z5138,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2229,(R Z6224 u58 58),Z2229,Z2229⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z7074 u16 16) u80 80) u104 104),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z568,Z4514,Z568,Z568⟩,⟨Z1450,Z5336,Z1450,Z1450⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6388,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3559,(R Z7394 u64 64),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R Z7500 u64 64),(R u65 Z115 65)⟩,⟨Z931,Z4854,Z931,Z931⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5666 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2651,(R (R Z6620 u58 58) u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u102 Z286 102),Z4103,Z7739,(R u102 Z286 102)⟩,⟨Z1095,Z5016,Z1095,Z1095⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),Z6074,(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R (R Z2892 u88 88) u104 104),Z6829,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u42 Z466 42),Z4326,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R Z1329 u58 58),Z5203,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2251,Z6272,Z2251,Z2251⟩,⟨Z3328,(R Z7125 u58 58),Z3328,Z3328⟩⟩,⟨⟨Z600,Z4676,Z600,Z600⟩,⟨(R u93 Z1484 93),Z5403,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6426,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3618,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R (R Z7448 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4758,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5454,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2522,Z6512,Z2522,Z2522⟩⟩,⟨⟨Z167,Z3982,Z7552,Z167⟩,⟨(R u24 Z990 24),Z4924,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1819,(R (R Z5970 u16 16) u80 80),Z1819,Z1819⟩,⟨Z2734,(R Z6698 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z330 103),Z4151,(R Z7774 u104 104),(R u103 Z330 103)⟩,⟨Z1161,Z5082,Z1161,Z1161⟩,⟨(R u45 (R u42 Z2084 42) 45),(R Z6138 u104 104),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u63 Z3011 63),(R Z6859 u104 104),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R Z511 u106 106),Z4402,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1368,Z5242,Z1368,Z1368⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6324 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3424,(R Z7280 u58 58),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R (R (R Z7464 u16 16) u80 80) u104 104),(R u1 Z40 1)⟩,⟨(R Z748 u16 16),Z4789,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5527 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2558 113),(R Z6558 u58 58),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z4027,Z7612,Z187⟩,⟨(R u24 Z1006 24),Z4955,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1835,Z6008,Z1835,Z1835⟩,⟨(R u63 Z2802 63),Z6769,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z354,Z4204,(R (R Z7805 u58 58) u104 104),Z354⟩,⟨(R u24 Z1206 24),Z5111,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2209,Z6178,Z2209,Z2209⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R (R Z6938 u16 16) u80 80) u104 104),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z545,(R Z4474 u91 91),Z545,Z545⟩,⟨Z1419,Z5313,Z1419,Z1419⟩,⟨(R u109 Z2359 109),Z6358,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,Z7311,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R (R Z7484 u16 16) u80 80),Z87⟩,⟨(R u113 (R u65 Z876 65) 113),Z4821,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5602,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R Z6592 u58 58),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z261,Z4064,(R Z7710 u104 104),Z261⟩,⟨(R Z1038 u88 88),Z4986,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1865 u104 104),Z6046,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2852,Z6793,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4260,(R (R Z7841 u58 58) u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1223 24),Z5151,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2236,Z6240,Z2236,Z2236⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z7079 u16 16) u58 58) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z575,Z4535,Z575,Z575⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5352 u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6396,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3570,(R (R Z7401 u16 16) u80 80),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R Z7519 u58 58),(R u65 Z125 65)⟩,⟨Z936,Z4864,Z936,Z936⟩,⟨(R u102 Z1751 102),(R Z5694 u91 91),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2666,Z6636,Z2666,Z2666⟩⟩,⟨⟨Z290,Z4122,(R Z7743 u104 104),Z290⟩,⟨(R u24 Z1108 24),Z5047,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2022 103),Z6086,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2933 113),Z6833,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z476,Z4331,Z476,Z476⟩,⟨Z1336,(R Z5210 u91 91),Z1336,Z1336⟩,⟨(R u42 Z2255 42),(R Z6284 u58 58),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3339,(R (R (R Z7194 u16 16) u80 80) u104 104),Z3339,Z3339⟩⟩,⟨⟨Z607,Z4735,Z607,Z607⟩,⟨(R u93 Z1488 93),(R Z5419 u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3633,(R (R (R Z7420 u16 16) u58 58) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z694 u16 16) u46 46),Z4769,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1508 29),Z5468,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z6528,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z175,Z3988,(R (R Z7565 u58 58) u64 64),Z175⟩,⟨(R u24 Z994 24),Z4931,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1823,Z5978,Z1823,Z1823⟩,⟨(R Z2757 u38 38),(R (R Z6716 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z334,Z4168,(R Z7781 u64 64),Z334⟩,⟨Z1190,Z5089,Z1190,Z1190⟩,⟨(R Z2133 u106 106),Z6146,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),Z6863,(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z517,Z4408,Z517,Z517⟩,⟨Z1375,(R Z5252 u91 91),Z1375,Z1375⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z6332 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3437,(R (R Z7293 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3767,(R (R Z7468 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R Z771 u80 80),Z4799,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5537,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2578 49),(R Z6566 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,Z4032,(R Z7630 u58 58),Z191⟩,⟨Z1017,Z4962,Z1017,Z1017⟩,⟨Z1839,(R Z6018 u58 58),Z1839,Z1839⟩,⟨Z2820,(R (R Z6779 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z360,Z4211,(R (R Z7809 u58 58) u104 104),Z360⟩,⟨(R u24 Z1210 24),Z5121,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2215,Z6196,Z2215,Z2215⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R Z6956 u58 58),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4491 u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1424,Z5321,Z1424,Z1424⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6366,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3498,Z7318,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨Z906,Z4828,Z906,Z906⟩,⟨(R (R Z1657 u80 80) u88 88),Z5613,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2616 113),(R Z6600 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,(R Z4074 u91 91),(R Z7724 u58 58),Z275⟩,⟨Z1042,(R Z4996 u91 91),Z1042,Z1042⟩,⟨(R Z1870 u104 104),Z6058,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2861 u64 64),(R Z6803 u58 58),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4274,(R Z7851 u64 64),(R u65 Z434 65)⟩,⟨(R u29 Z1255 29),Z5183,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2240,Z6254,Z2240,Z2240⟩,⟨(R (R Z3316 u124 124) u126 126),Z7084,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z585,Z4567,Z585,Z585⟩,⟨(R Z1465 u124 124),(R Z5359 u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6410,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3589,(R (R Z7405 u16 16) u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3880,Z7525,(R u65 Z129 65)⟩,⟨Z959,Z4906,Z959,Z959⟩,⟨Z1765,Z5713,Z1765,Z1765⟩,⟨(R Z2675 u124 124),Z6648,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z294,Z4130,(R (R Z7747 u64 64) u104 104),Z294⟩,⟨Z1131,Z5060,Z1131,Z1131⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z6094,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z6843,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z486,Z4354,Z486,Z486⟩,⟨Z1349,Z5217,Z1349,Z1349⟩,⟨(R u60 Z2259 60),(R (R Z6296 u16 16) u80 80),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3353,(R (R Z7200 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z614 u80 80),Z4740,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1492 93),Z5427,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2509 113),Z6444,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3642,(R (R Z7435 u16 16) u80 80),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3653,(R (R (R Z7441 u16 16) u58 58) u80 80),(R u1 Z8 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4751,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5438,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2514 113),Z6498,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z159,Z3886,Z7534,Z159⟩,⟨Z981,Z4911,Z981,Z981⟩,⟨(R u103 Z1796 103),Z5775,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2680 u124 124),Z6668,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z317,Z4138,Z7754,Z317⟩,⟨(R Z1145 u88 88),Z5068,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2049,(R (R Z6112 u16 16) u80 80),Z2049,Z2049⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z6850,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z499,(R Z4376 u91 91),Z499,Z499⟩,⟨Z1357,Z5229,Z1357,Z1357⟩,⟨Z2275,(R (R Z6310 u16 16) u80 80),Z2275,Z2275⟩,⟨Z3375,Z7259,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R (R Z7457 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z720 u80 80),Z4774,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5509 u91 91),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2551 113),(R Z6540 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z180,Z3996,Z7586,Z180⟩,⟨Z999,Z4941,Z999,Z999⟩,⟨Z1828,Z5992,Z1828,Z1828⟩,⟨Z2773,(R (R Z6749 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u103 Z342 103),Z4176,(R Z7797 u104 104),(R u103 Z342 103)⟩,⟨(R Z1197 u88 88),Z5097,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z6158 u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u60 Z3060 60),Z6872,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z525,Z4431,Z525,Z525⟩,⟨Z1384,Z5263,Z1384,Z1384⟩,⟨(R u109 Z2318 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3458,(R (R Z7300 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4808,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),Z5577,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2589 49),Z6576,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z218,Z4050,(R Z7694 u58 58),Z218⟩,⟨Z1025,Z4973,Z1025,Z1025⟩,⟨Z1852,(R Z6028 u64 64),Z1852,Z1852⟩,⟨Z2840,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u24 Z372 24),Z4232,(R Z7820 u58 58),(R u24 Z372 24)⟩,⟨(R u24 Z1215 24),(R Z5132 u91 91),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2223,Z6210,Z2223,Z2223⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7069 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z564 u91 91),(R Z4498 u91 91),(R Z564 u91 91),(R Z564 u91 91)⟩,⟨(R u60 Z1431 60),Z5330,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2409 109),Z6380,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3545,(R (R Z7376 u64 64) u104 104),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,Z7495,(R u1 Z102 1)⟩,⟨Z926,(R Z4843 u91 91),Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5657 u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u60 Z2646 60),(R Z6612 u104 104),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u102 Z283 102),Z4083,Z7735,(R u102 Z283 102)⟩,⟨(R u93 Z1082 93),Z5007,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1970 102),Z6068,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6811,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z455,Z4316,Z455,Z455⟩,⟨(R Z1304 u91 91),Z5197,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z6266,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨Z3321,Z7091,Z3321,Z3321⟩⟩,⟨⟨Z594,Z4574,Z594,Z594⟩,⟨(R u29 Z1475 29),Z5376,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2484 u80 80),(R Z6420 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3614,(R (R Z7412 u16 16) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R (R (R Z7445 u16 16) u80 80) u104 104),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4755,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),(R Z5448 u91 91),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2518 113),Z6506,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z164,Z3978,Z7548,Z164⟩,⟨(R Z986 u91 91),Z4921,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u103 Z1809 103),Z5956,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2714 113),(R Z6692 u58 58),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z325 u39 39),Z4146,(R Z7771 u104 104),(R Z325 u39 39)⟩,⟨(R u24 Z1154 24),(R Z5076 u91 91),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R Z2054 u38 38) u39 39),Z6128,(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6856 u104 104),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z508 u106 106),Z4382,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1363,Z5236,Z1363,Z1363⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z6318 u16 16) u80 80) u104 104),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3388,(R (R Z7269 u58 58) u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3756,(R (R (R Z7461 u16 16) u80 80) u104 104),(R u1 Z37 1)⟩,⟨(R Z745 u16 16),Z4785,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1553,(R Z5521 u91 91),Z1553,Z1553⟩,⟨(R u113 Z2555 113),Z6552,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z184,Z4007,(R Z7605 u104 104),Z184⟩,⟨Z1003,Z4952,Z1003,Z1003⟩,⟨Z1832,(R Z6000 u104 104),Z1832,Z1832⟩,⟨Z2787,(R Z6761 u58 58),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z346 103),Z4198,(R (R Z7802 u64 64) u104 104),(R u103 Z346 103)⟩,⟨(R u24 Z1203 24),Z5104,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2198,(R Z6166 u64 64),Z2198,Z2198⟩,⟨(R (R u60 (R Z3073 u58 58) 60) u64 64),Z6894,(R (R u60 (R Z3073 u58 58) 60) u64 64),(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩⟩,⟨⟨Z539,Z4454,Z539,Z539⟩,⟨Z1416,Z5298,Z1416,Z1416⟩,⟨(R u109 Z2324 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3465,Z7307,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4815,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5593 u91 91),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z244 u101 101),Z4055,(R Z7705 u104 104),(R Z244 u101 101)⟩,⟨Z1035,Z4980,Z1035,Z1035⟩,⟨Z1859,Z6038,Z1859,Z1859⟩,⟨Z2846,(R (R (R Z6790 u16 16) u58 58) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4254,Z7833,(R (R Z402 u88 88) u104 104)⟩,⟨(R u24 Z1219 24),Z5142,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2230,(R (R Z6234 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7075 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z569,Z4515,Z569,Z569⟩,⟨Z1451,Z5341,Z1451,Z1451⟩,⟨(R u109 Z2421 109),(R Z6390 u58 58),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3563,(R Z7397 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,Z7513,(R u65 Z116 65)⟩,⟨Z932,Z4855,Z932,Z932⟩,⟨Z1712,(R Z5667 u91 91),Z1712,Z1712⟩,⟨Z2660,(R Z6622 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z287,Z4104,(R Z7740 u64 64),Z287⟩,⟨(R u24 Z1096 24),Z5017,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),Z6078,(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R u113 Z2921 113),Z6830,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,Z4327,Z471,Z471⟩,⟨(R Z1330 u58 58),Z5204,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u60 Z2252 60),Z6278,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3331,(R (R Z7173 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z601,Z4680,Z601,Z601⟩,⟨(R u93 Z1485 93),Z5404,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2490 49),Z6428,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3619,(R (R Z7416 u16 16) u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R (R Z7449 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z671,Z4763,Z671,Z671⟩,⟨(R u29 Z1505 29),Z5458,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2523 49),Z6516,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z172,Z3983,(R Z7554 u58 58),Z172⟩,⟨Z991,(R Z4925 u91 91),Z991,Z991⟩,⟨Z1820,(R (R Z5972 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u62 Z2743 62),(R Z6704 u58 58),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z331,Z4152,(R (R Z7775 u64 64) u104 104),Z331⟩,⟨Z1167,Z5083,Z1167,Z1167⟩,⟨(R u109 Z2121 109),(R Z6140 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3016 63),(R (R Z6860 u58 58) u104 104),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨Z512,Z4403,Z512,Z512⟩,⟨Z1369,Z5243,Z1369,Z1369⟩,⟨(R u45 Z2302 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3427,Z7281,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R (R (R (R Z7465 u16 16) u58 58) u80 80) u104 104),(R u1 Z41 1)⟩,⟨(R Z749 u16 16),Z4793,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5528 u91 91),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2575,(R Z6560 u58 58),Z2575,Z2575⟩⟩,⟨⟨Z188,Z4028,(R Z7615 u58 58),Z188⟩,⟨(R u24 Z1007 24),Z4956,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1836,Z6012,Z1836,Z1836⟩,⟨(R Z2810 u39 39),Z6770,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4206 u91 91),(R Z7806 u104 104),(R u24 Z356 24)⟩,⟨(R u24 Z1207 24),(R Z5115 u91 91),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2210,Z6182,Z2210,Z2210⟩,⟨(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R (R Z6943 u16 16) u58 58) u80 80),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩⟩,⟨⟨Z547,(R Z4476 u91 91),Z547,Z547⟩,⟨(R u60 Z1420 60),Z5314,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u102 Z2364 102) 109),Z6360,(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3491,Z7313,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R (R (R Z7485 u16 16) u64 64) u80 80),Z88⟩,⟨Z883,Z4822,Z883,Z883⟩,⟨(R Z1654 u88 88),Z5603,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2613 113),Z6594,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,Z4066,(R (R Z7711 u64 64) u104 104),Z268⟩,⟨Z1039,Z4987,Z1039,Z1039⟩,⟨(R Z1866 u104 104),Z6048,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u24 Z2853 24),Z6795,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u1 Z408 1),Z4262,(R Z7842 u64 64),(R u1 Z408 1)⟩,⟨(R u24 Z1224 24),Z5152,(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2237,Z6242,Z2237,Z2237⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7080 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z579,Z4536,Z579,Z579⟩,⟨(R (R Z1462 u91 91) u124 124),(R Z5353 u91 91),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6398 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3572,(R (R Z7402 u16 16) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,Z7520,(R u65 Z126 65)⟩,⟨Z941,Z4894,Z941,Z941⟩,⟨Z1754,(R Z5698 u91 91),Z1754,Z1754⟩,⟨Z2667,Z6638,Z2667,Z2667⟩⟩,⟨⟨(R u102 Z291 102),Z4123,(R Z7744 u104 104),(R u102 Z291 102)⟩,⟨(R u24 Z1111 24),Z5057,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2023 103),Z6088,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2934 113),Z6839,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u42 Z477 42),Z4332,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1344,Z5211,Z1344,Z1344⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6286,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3341,(R (R Z7195 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z611,Z4737,Z611,Z611⟩,⟨(R u93 Z1489 93),Z5420,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2506 113),(R Z6438 u58 58),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3635,(R (R Z7421 u16 16) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R (R (R Z7453 u16 16) u80 80) u104 104),(R u65 Z28 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z4770,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5469,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2529 49),(R Z6530 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z176,Z3990,(R Z7566 u64 64),Z176⟩,⟨(R u24 Z995 24),Z4932,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨(R u102 Z2763 102),Z6724,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R u103 Z335 103),Z4170,Z7782,(R u103 Z335 103)⟩,⟨Z1193,(R Z5090 u91 91),Z1193,Z1193⟩,⟨(R u42 Z2151 42),Z6148,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6864,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z518,(R Z4422 u91 91),Z518,Z518⟩,⟨Z1376,(R Z5253 u91 91),Z1376,Z1376⟩,⟨(R u109 Z2313 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R (R Z7294 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R (R Z7469 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z772 u80 80),Z4800,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z5538,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2579 49),(R Z6568 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,Z4033,(R (R Z7631 u58 58) u64 64),Z192⟩,⟨Z1018,Z4966,Z1018,Z1018⟩,⟨Z1840,(R Z6020 u58 58),Z1840,Z1840⟩,⟨(R u103 Z2823 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u24 Z363 24),Z4213,(R (R Z7811 u64 64) u104 104),(R u24 Z363 24)⟩,⟨(R u24 Z1211 24),Z5122,(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2217,Z6198,Z2217,Z2217⟩,⟨(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z6989 u58 58),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z560,(R Z4492 u91 91),Z560,Z560⟩,⟨Z1425,Z5322,Z1425,Z1425⟩,⟨(R u45 Z2386 45),Z6368,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3500,Z7323,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,Z7490,(R u1 Z92 1)⟩,⟨Z907,Z4833,Z907,Z907⟩,⟨(R (R Z1658 u80 80) u88 88),Z5638,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2617 113),(R Z6602 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,(R Z4075 u91 91),(R Z7730 u58 58),Z276⟩,⟨(R u29 Z1044 29),(R Z4997 u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1894 u38 38) u39 39),Z6060,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2867,Z6807,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),Z4296,(R (R Z7852 u58 58) u64 64),(R u65 Z441 65)⟩,⟨Z1278,Z5193,Z1278,Z1278⟩,⟨Z2241,Z6256,Z2241,Z2241⟩,⟨Z3317,Z7085,Z3317,Z3317⟩⟩,⟨⟨(R Z586 u16 16),Z4568,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1468 29),Z5363,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2467,Z6412,Z2467,Z2467⟩,⟨Z3591,(R (R Z7407 u16 16) u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R Z7528 u58 58),(R u65 Z130 65)⟩,⟨Z960,Z4907,Z960,Z960⟩,⟨(R Z1787 u39 39),Z5738,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2676 u124 124),Z6656,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z300,Z4132,Z7748,Z300⟩,⟨Z1140,(R Z5061 u91 91),Z1140,Z1140⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),Z6096,(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6845 u58 58),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z488,Z4355,Z488,Z488⟩,⟨Z1353,Z5218,Z1353,Z1353⟩,⟨Z2260,(R (R Z6298 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3357,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z615,Z4741,Z615,Z615⟩,⟨(R u93 Z1493 93),(R Z5431 u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2510 113),(R Z6446 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3644,(R (R (R Z7436 u16 16) u80 80) u104 104),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R (R Z7442 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4752,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5439,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2515 113),Z6500,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z160,Z3974,(R Z7536 u58 58),Z160⟩,⟨(R Z983 u91 91),Z4915,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u103 Z1797 103),Z5779,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2682 49),Z6676,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z321,(R Z4142 u91 91),Z7757,Z321⟩,⟨(R Z1147 u88 88),Z5069,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2050,Z6114,Z2050,Z2050⟩,⟨Z2999,Z6851,Z2999,Z2999⟩⟩,⟨⟨Z502,Z4378,Z502,Z502⟩,⟨Z1358,Z5230,Z1358,Z1358⟩,⟨Z2277,(R (R Z6312 u16 16) u80 80),Z2277,Z2277⟩,⟨Z3382,(R Z7262 u58 58),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R (R Z7458 u16 16) u58 58) u80 80),(R u65 Z34 65)⟩,⟨(R Z721 u80 80),Z4779,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),Z5510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2552 113),Z6542,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z181,Z3998,Z7590,Z181⟩,⟨(R u24 Z1000 24),Z4942,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1829,Z5994,Z1829,Z1829⟩,⟨(R u102 Z2776 102),Z6755,(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z343,Z4190,(R Z7798 u104 104),Z343⟩,⟨(R Z1198 u88 88),Z5098,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2189,(R Z6160 u58 58),Z2189,Z2189⟩,⟨(R u60 Z3061 60),(R Z6881 u58 58),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z530,Z4450,Z530,Z530⟩,⟨Z1385,Z5264,Z1385,Z1385⟩,⟨(R u109 Z2320 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3460,(R (R (R Z7304 u16 16) u58 58) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R (R Z7475 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4809,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R Z5587 u91 91),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2590 49),Z6578,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4051,(R Z7697 u104 104),(R u65 Z221 65)⟩,⟨Z1029,Z4974,Z1029,Z1029⟩,⟨Z1853,Z6030,Z1853,Z1853⟩,⟨Z2841,(R (R Z6786 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z380,Z4235,Z7821,Z380⟩,⟨(R u24 Z1216 24),(R Z5133 u91 91),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2224,Z6216,Z2224,Z2224⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7071 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z565,(R Z4500 u91 91),Z565,Z565⟩,⟨(R u60 Z1432 60),Z5334,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6384,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3546,Z7381,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3864,(R Z7498 u58 58),(R u1 Z103 1)⟩,⟨Z927,(R Z4844 u91 91),Z927,Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5658 u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2647,(R Z6614 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z284,Z4101,Z7736,Z284⟩,⟨(R u93 Z1083 93),Z5008,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R Z6070 u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R (R Z2890 u88 88) u104 104),Z6812,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z459,Z4318,Z459,Z459⟩,⟨Z1307,Z5198,Z1307,Z1307⟩,⟨(R u60 Z2248 60),Z6268,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3323,(R Z7092 u58 58),Z3323,Z3323⟩⟩,⟨⟨Z595,Z4576,Z595,Z595⟩,⟨(R u29 Z1477 29),Z5377,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6422,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3615,(R (R Z7413 u16 16) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R (R Z7446 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4756 u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),(R Z5449 u91 91),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2519 113),Z6508,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z165,Z3979,(R Z7549 u58 58),Z165⟩,⟨(R Z988 u91 91),Z4922,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1815,Z5958,Z1815,Z1815⟩,⟨(R u113 Z2720 113),Z6694,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z328,Z4147,(R Z7772 u104 104),Z328⟩,⟨(R u24 Z1155 24),Z5077,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2055 u39 39),Z6130,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z6857 u104 104),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z509 u106 106),Z4400,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1364,Z5237,Z1364,Z1364⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R (R Z6320 u16 16) u80 80) u104 104),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3408,(R Z7270 u104 104),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R (R Z7462 u16 16) u80 80) u104 104),(R u1 Z38 1)⟩,⟨(R Z746 u16 16),(R Z4787 u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R Z5522 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2556 113),Z6554,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z185,Z4011,(R Z7606 u104 104),Z185⟩,⟨Z1004,Z4953,Z1004,Z1004⟩,⟨Z1833,Z6004,Z1833,Z1833⟩,⟨(R u63 Z2789 63),(R (R Z6764 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨Z347,Z4200,(R Z7803 u104 104),Z347⟩,⟨(R u24 Z1204 24),Z5109,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2199,Z6170,Z2199,Z2199⟩,⟨(R (R u60 (R Z3074 u58 58) 60) u64 64),Z6918,(R (R u60 (R Z3074 u58 58) 60) u64 64),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩⟩,⟨⟨Z542,(R Z4470 u91 91),Z542,Z542⟩,⟨(R u60 Z1417 60),Z5299,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R Z2328 u101 101) 109),Z6350,(R u109 (R Z2328 u101 101) 109),(R u109 (R Z2328 u101 101) 109)⟩,⟨Z3467,Z7309,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R (R (R Z7480 u16 16) u58 58) u80 80),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4816,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1639,(R Z5594 u91 91),Z1639,Z1639⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,Z4058,(R Z7706 u104 104),Z247⟩,⟨(R Z1036 u88 88),Z4981,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1860,(R (R Z6042 u16 16) u80 80),Z1860,Z1860⟩,⟨(R u24 Z2847 24),(R (R Z6791 u16 16) u80 80),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4256,(R Z7836 u64 64),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1220 24),Z5143,(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2234,(R (R Z6236 u16 16) u80 80),Z2234,Z2234⟩,⟨Z3310,(R (R Z7076 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨Z573,Z4531,Z573,Z573⟩,⟨Z1453,Z5342,Z1453,Z1453⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6392 u58 58),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3564,(R (R Z7398 u16 16) u80 80),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,Z7515,(R u65 Z117 65)⟩,⟨Z933,Z4862,Z933,Z933⟩,⟨(R Z1735 u38 38),(R Z5668 u91 91),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2661,(R Z6624 u104 104),Z2661,Z2661⟩⟩,⟨⟨(R u102 Z288 102),Z4106,(R Z7741 u104 104),(R u102 Z288 102)⟩,⟨(R u24 Z1098 24),Z5042,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6080,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u113 Z2927 113),(R Z6831 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u42 Z472 42),Z4328,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1333 u58 58),Z5208,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u42 Z2253 42),Z6280,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3333,(R (R Z7188 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z605,Z4733,Z605,Z605⟩,⟨(R u93 Z1486 93),Z5408,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2491 49),Z6432,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3620,(R (R Z7417 u16 16) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R (R (R Z7450 u16 16) u58 58) u80 80),(R u65 Z25 65)⟩,⟨(R Z692 u16 16),Z4764,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1506 29),Z5459,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2525 49),Z6520,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z173,Z3984,Z7555,Z173⟩,⟨Z992,Z4926,Z992,Z992⟩,⟨Z1821,Z5974,Z1821,Z1821⟩,⟨(R u62 Z2749 62),(R (R Z6708 u58 58) u64 64),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z332,Z4165,Z7776,Z332⟩,⟨Z1186,Z5084,Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z6142,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3018 63),(R Z6861 u104 104),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z513,Z4404,Z513,Z513⟩,⟨Z1370,(R Z5247 u91 91),Z1370,Z1370⟩,⟨(R u45 Z2305 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3433,(R (R Z7291 u58 58) u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R (R (R Z7466 u16 16) u80 80) u104 104),(R u1 Z42 1)⟩,⟨Z750,Z4794,Z750,Z750⟩,⟨(R u29 Z1564 29),Z5532,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2576 49),Z6562,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,Z4030,Z7616,Z189⟩,⟨(R u24 Z1008 24),Z4960,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1837,Z6014,Z1837,Z1837⟩,⟨(R u103 Z2816 103),(R Z6771 u104 104),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z357,(R Z4207 u91 91),(R (R Z7807 u64 64) u104 104),Z357⟩,⟨(R u24 Z1208 24),Z5116,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2211,Z6190,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6944 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z551,(R Z4489 u91 91),Z551,Z551⟩,⟨(R u60 Z1422 60),Z5316,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨Z3495,Z7314,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R (R (R Z7486 u16 16) u58 58) u80 80),(R u1 Z89 1)⟩,⟨Z894,(R Z4826 u91 91),Z894,Z894⟩,⟨(R Z1655 u80 80),Z5604,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2614 113),Z6596,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z269 u38 38),Z4069,Z7712,(R Z269 u38 38)⟩,⟨(R Z1040 u88 88),(R Z4991 u91 91),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1867 u104 104),Z6050,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u24 Z2856 24),Z6799,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4266 u91 91),(R Z7843 u58 58),(R u1 Z420 1)⟩,⟨(R u24 Z1226 24),Z5178,(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨Z580,Z4538,Z580,Z580⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5357 u91 91),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R Z6400 u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3574,(R (R (R Z7403 u16 16) u80 80) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3878,Z7522,(R u65 Z127 65)⟩,⟨Z957,Z4904,Z957,Z957⟩,⟨(R u102 Z1757 102),Z5711,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2670,Z6640,Z2670,Z2670⟩⟩,⟨⟨(R u102 Z292 102),Z4124,(R (R Z7745 u58 58) u104 104),(R u102 Z292 102)⟩,⟨Z1127,Z5058,Z1127,Z1127⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),(R Z6090 u58 58),(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,⟨(R u113 Z2939 113),(R Z6840 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u42 Z478 42),Z4348,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1347,Z5212,Z1347,Z1347⟩,⟨(R u42 Z2257 42),Z6288,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3351,(R (R Z7196 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z612 u80 80),Z4738,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1490 93),Z5425,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2507 113),(R Z6440 u58 58),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3639,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R (R Z7454 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z715,Z4771,Z715,Z715⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5494,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2532 49),Z6534,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z177,Z3991,Z7578,Z177⟩,⟨(R u24 Z996 24),Z4933,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1825,Z5986,Z1825,Z1825⟩,⟨Z2764,Z6729,Z2764,Z2764⟩⟩,⟨⟨(R u103 Z336 103),Z4171,(R Z7784 u58 58),(R u103 Z336 103)⟩,⟨Z1194,Z5091,Z1194,Z1194⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),Z6152,(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R (R Z3049 u91 91) u124 124),Z6869,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z519,Z4425,Z519,Z519⟩,⟨Z1380,(R Z5254 u91 91),Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R (R Z7296 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R (R Z7470 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R Z773 u80 80),(R Z4801 u91 91),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5545,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2586 49),(R Z6570 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z193,Z4034,(R Z7632 u64 64),Z193⟩,⟨Z1019,(R Z4967 u91 91),Z1019,Z1019⟩,⟨Z1846,Z6022,Z1846,Z1846⟩,⟨(R u103 Z2829 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z365 24),Z4214,(R (R Z7812 u58 58) u104 104),(R u24 Z365 24)⟩,⟨(R u24 Z1212 24),Z5123,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2219,Z6200,Z2219,Z2219⟩,⟨(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),Z7039,(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4493 u91 91),(R Z561 u91 91),(R Z561 u91 91)⟩,⟨(R u60 Z1426 60),Z5327,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6374,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3501,Z7330,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3858,Z7491,(R u1 Z99 1)⟩,⟨Z920,Z4834,Z920,Z920⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5639,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2626,(R Z6604 u104 104),Z2626,Z2626⟩⟩,⟨⟨(R u102 Z277 102),Z4078,(R (R Z7731 u58 58) u64 64),(R u102 Z277 102)⟩,⟨(R u93 Z1070 93),(R Z4998 u91 91),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1967 102),Z6062,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2868,Z6808,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),Z4298,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1286 93),Z5194,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,Z6258,Z2242,Z2242⟩,⟨Z3318,Z7086,Z3318,Z3318⟩⟩,⟨⟨(R Z588 u16 16),Z4569,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1469 29),Z5367,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2473,Z6414,Z2473,Z2473⟩,⟨Z3595,(R (R (R Z7408 u16 16) u58 58) u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z7529,Z141⟩,⟨Z962,Z4908,Z962,Z962⟩,⟨(R Z1788 u39 39),Z5739,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2677,Z6658,Z2677,Z2677⟩⟩,⟨⟨Z302,Z4134,Z7749,Z302⟩,⟨(R Z1142 u88 88),Z5062,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 (R Z2029 u101 101) 103),Z6106,(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z6846,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z491,Z4370,Z491,Z491⟩,⟨Z1354,Z5222,Z1354,Z1354⟩,⟨(R u60 Z2261 60),(R (R Z6300 u16 16) u80 80),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3359,(R Z7245 u58 58),Z3359,Z3359⟩⟩,⟨⟨(R Z616 u80 80),Z4745,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1494 93),Z5432,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2511 113),(R Z6448 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3645,(R (R Z7437 u16 16) u80 80),Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38391 ok38391)
