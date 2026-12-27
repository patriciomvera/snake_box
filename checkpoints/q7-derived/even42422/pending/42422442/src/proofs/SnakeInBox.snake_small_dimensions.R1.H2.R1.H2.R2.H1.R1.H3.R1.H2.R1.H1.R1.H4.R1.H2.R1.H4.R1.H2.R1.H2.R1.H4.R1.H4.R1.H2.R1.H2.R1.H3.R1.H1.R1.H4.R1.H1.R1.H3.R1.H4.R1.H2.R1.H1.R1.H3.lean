import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s40018 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 8560181054193896308774) (lf 57349)) (node (lf 92919941079177) (lf 117658683932758) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044949476249747592) (lf 1144013269855338548) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 109412288176133265261412394) (lf 1130538760359821392) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 11342520455) (lf 3416479) (lf 8781713142954398154832) (lf 11342520455)) (node (lf 368681) (lf 9150404801462079504412) (lf 368681) (lf 368681)) (node (lf 16443482329) (lf 1144026463994871884) (lf 16443482329) (lf 16443482329)) (node (lf 68727597867061) (lf 747672309497905160) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 1008898681950724136) (lf 14161191059) (lf 14161191059)) (node (lf 136352328237236) (lf 900812292772921384) (lf 136352328237236) (lf 136352328237236)) (node (lf 1810587) (lf 698139315632504846) (lf 1810587) (lf 1810587)) (node (lf 141303956283609) (lf 1153051256375050252) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 19193643022) (lf 963870381587324982) (lf 19193643022) (lf 19193643022)) (node (lf 1581245) (lf 9371756733043346669614) (lf 1581245) (lf 1581245)) (node (lf 1990891) (lf 140754334023716) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 8781397859094644441110) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3490135) (lf 936857579513495620) (lf 1335443)) (node (lf 11611234443) (lf 139648916504700) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 9371864823832450269238) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792429645) (lf 1130537662458789992) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 42334217674763) (lf 774708756574732316) (lf 1153052362329145452) (lf 42334217674763)) (node (lf 64324987297813) (lf 8265060165114212745244) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 698140414741495816) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440279127) (lf 8707754990291166740488) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 12147990677) (lf 963864884029186092) (lf 12147990677) (lf 12147990677)) (node (lf 1564851) (lf 783720901484331052) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 1130534357884059662) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 9076536752677232869390) (lf 2056427) (lf 2056427))) (node (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 5839069255) (lf 8265042160611307880494) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 1107976778201088038) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 9076770944255903072278) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 140753058463812) (lf 11074084997)) (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449665551) (lf 8265060184905422045248) (lf 7449665551) (lf 7449665551)) (node (lf 7449960495) (lf 1130538762373087342) (lf 7449960495) (lf 7449960495))) (node (node (lf 13758603405) (lf 918841536836894748) (lf 13758603405) (lf 13758603405)) (node (lf 9002857884217955877012) (lf 6715389554328785485864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076770979996205891734) (lf 1130533257969762312) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310421719) (lf 9003074032256896827400) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100065692762246) (lf 963865983540813870) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094074925) (lf 7527136367765052981292) (lf 4094074925) (lf 4094074925)) (node (lf 193520556802128) (lf 1130534358286712852) (lf 193520556802128) (lf 193520556802128)) (node (lf 9445881521099733975230) (lf 8560262105793049591822) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368103) (lf 1144021520621748288) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 1116988373421981742) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 134150821412932) (lf 6912794663) (lf 6912794663)) (node (lf 3522857) (lf 7674737337554715590692) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 8781695123058330501190) (lf 9597689991)) (node (lf 96218744414351) (lf 9150368772665060474908) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556937) (lf 963880279742267464) (lf 123709085556937) (lf 123709085556937)) (node (lf 7315726417) (lf 7674512142180183867400) (lf 7315726417) (lf 7315726417))) (node (node (lf 1171597) (lf 1144021518205829148) (lf 1171597) (lf 1171597)) (node (lf 135801968418983) (lf 7527082322370501181480) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509769) (lf 85221546950668) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295513) (lf 972854491232108556) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269899) (lf 963869287243235380) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 9150548925446248644652) (lf 4228309039) (lf 4228309039)) (node (lf 942181) (lf 747687708499165220) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7969930269934786052116) (lf 3219847) (lf 3219847))) (node (node (lf 8486285992611741450374) (lf 963882481382768716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 8265042163909842763828) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500509225) (lf 1098987171132375110) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375425) (lf 1153040262869221412) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 7969930279830390702118) (lf 1106053)) (node (lf 128104447402121) (lf 1144031966183538774) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1130531064315183192) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490266249) (lf 3539325) (lf 1153055658985029712) (lf 13490266249)) (node (lf 1466419) (lf 7527136358968959959068) (lf 1466419) (lf 1466419)) (node (lf 120960776290452) (lf 1117010363654537302) (lf 120960776290452) (lf 120960776290452)) (node (lf 136905641320629) (lf 8707610875103090622472) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1220629) (lf 107213659013160) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 918826691282436136) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 1130494775464869902) (lf 1826971) (lf 1826971)) (node (lf 16712114393) (lf 7969669057857863204878) (lf 16712114393) (lf 16712114393))) (node (node (lf 15101075613) (lf 1008906378532118582) (lf 15101075613) (lf 15101075613)) (node (lf 565315) (lf 8264961095818015064110) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1130512369261789222) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 7674737329858134196246) (lf 3244301) (lf 3244301)))) (node (node (node (lf 872488965) (lf 3391835) (lf 140750776483908) (lf 872488965)) (node (lf 1417261) (lf 6420223628153316507676) (lf 1417261) (lf 1417261)) (node (lf 130306155323533) (lf 9150593966940080570422) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307833233612) (lf 140754334580840) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 9887652997285959254020) (lf 810737553593761820) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148170917) (lf 8265105201110486532124) (lf 12148170917) (lf 12148170917)) (node (lf 12618104419557713690646) (lf 1130494775062216712) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 69826975031351) (lf 8560226073697495678984) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 188435) (lf 1008913530458210348) (lf 188435) (lf 188435)) (node (lf 1466539) (lf 7527082324569524437036) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 738675560972320788) (lf 15101304989) (lf 15101304989)) (node (lf 114852565098911132447113276) (lf 1153012773601722382) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 1008911876090232867) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 7896125293534955274286) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676901) (lf 108862053597252) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 1153049058022850582) (lf 3522847) (lf 3522847)))) (node (node (node (lf 738671712145571973) (lf 3342691) (lf 8560226107782356140102) (lf 738671712145571973)) (node (lf 1062952877763674252) (lf 7895981168451274506268) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1504262754050555918) (lf 8265105220901695832128) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 139654017663206) (lf 140754334695542) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112711552966797) (lf 1008892084880695324) (lf 112711552966797) (lf 112711552966797)) (node (lf 65424633159703) (lf 7895981175048344272936) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 1130537656016338952) (lf 53332287348809) (lf 53332287348809)) (node (lf 140204310323383) (lf 1153052355618258952) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 117659959222406) (lf 1008913530592428078) (lf 117659959222406) (lf 117659959222406)) (node (lf 8389107757) (lf 864785694777147436) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 137998776172566) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 9076861011850404134926) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 88858040197222780681601030) (lf 963880284506996808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 7527091336166825705524) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 17181139012) (lf 15638257831) (lf 15638257831)) (node (lf 3375413) (lf 8781541981979301953572) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10134610055) (lf 3277175) (lf 9076861042636729712710) (lf 10134610055)) (node (lf 855780147877691534) (lf 7084360458003596869660) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123159329734856) (lf 9371954905720602493000) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657385143260479568) (lf 6124994647185017716744) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1712271) (lf 783718705078321192) (lf 1712271) (lf 1712271)) (node (lf 9076653868811560468630) (lf 8264961092519480180776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 972862741059141644) (lf 16711885001) (lf 16711885001)) (node (lf 1693419988264484952) (lf 8560181039900245147660) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1279072875734867988) (lf 1008905279020490804) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 8523341871) (lf 1008900882853265452) (lf 8523341871) (lf 8523341871)) (node (lf 843811) (lf 1130512369127571492) (lf 843811) (lf 843811)) (node (lf 3326211) (lf 8707836061681529323540) (lf 3326211) (lf 3326211))) (node (node (lf 2751782949) (lf 1008918473160097859) (lf 2751782949) (lf 2751782949)) (node (lf 119311039013063) (lf 7896125296833490157620) (lf 119311039013063) (lf 119311039013063)) (node (lf 136904835899593) (lf 140750777180230) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522881) (lf 9076861023945032040484) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 9002947947960004640806) (lf 1597573)) (node (lf 15637749897) (lf 123156242071648) (lf 15637749897) (lf 15637749897)) (node (lf 13758980235) (lf 7896107283534492270646) (lf 13758980235) (lf 13758980235)) (node (lf 8389501035) (lf 1108004265991782488) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033271307) (lf 3473791) (lf 9076861052532334362712) (lf 5033271307)) (node (lf 16308936883) (lf 864776898684125212) (lf 16308936883) (lf 16308936883)) (node (lf 134155184308372) (lf 9372063005305799114848) (lf 134155184308372) (lf 134155184308372)) (node (lf 16443547829) (lf 936823494653018120) (lf 16443547829) (lf 16443547829))) (node (node (lf 3557007381) (lf 810742501865848876) (lf 3557007381) (lf 3557007381)) (node (lf 516139) (lf 9371909852132142661672) (lf 516139) (lf 516139)) (node (lf 2056395) (lf 1130512367651176462) (lf 2056395) (lf 2056395)) (node (lf 16712016089) (lf 738668408778031118) (lf 16712016089) (lf 16712016089))) (node (node (lf 303139) (lf 100063880175670) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 7379562416274619760686) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1130522264866586662) (lf 7047258181) (lf 7047258181)) (node (lf 3522841) (lf 8560226081394077073430) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1071971067906097220) (lf 1409392645)) (node (lf 4094009381) (lf 7527028272577902870556) (lf 4094009381) (lf 4094009381)) (node (lf 8707854109071898132620) (lf 1144014369366966326) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1067481769849749676) (lf 1130537662727225452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11610988683) (lf 878301993364799516) (lf 11610988683) (lf 11610988683)) (node (lf 12685058197) (lf 9150593952646429409308) (lf 12685058197) (lf 12685058197)) (node (lf 122610110881943) (lf 1130512367248523272) (lf 122610110881943) (lf 122610110881943)) (node (lf 113039213249465437307715638) (lf 9076734907762302648328) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 5838659591) (lf 107213927448620) (lf 5838659591) (lf 5838659591)) (node (lf 2056363) (lf 810742499248603180) (lf 2056363) (lf 2056363)) (node (lf 15101321431) (lf 891797948303196180) (lf 15101321431) (lf 15101321431)) (node (lf 1720444884832075838) (lf 1044913185855406094) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 99517145063557) (lf 1116998271643877440) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789314) (lf 9371864819434403758126) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7986815079) (lf 118757658394692) (lf 7986815079) (lf 7986815079)) (node (lf 3309861) (lf 1153052356557783062) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3342697) (lf 9076734941847163109446) (lf 2617319431)) (node (lf 3154468903) (lf 9371720694350722990108) (lf 3154468903) (lf 3154468903)) (node (lf 6510223437) (lf 9150593972437638709312) (lf 6510223437) (lf 6510223437)) (node (lf 139654017630382) (lf 6051171642093026263048) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 122891) (lf 1116982328255512604) (lf 122891) (lf 122891)) (node (lf 11437512784544503480342) (lf 6715398561528040243240) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901719) (lf 140754333794312) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957968363702) (lf 7969669056758351577100) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 5972860937) (lf 819754091852234787) (lf 5972860937) (lf 5972860937)) (node (lf 12685058221) (lf 900814491796176940) (lf 12685058221) (lf 12685058221)) (node (lf 15101305041) (lf 1044920335768289302) (lf 15101305041) (lf 15101305041)) (node (lf 141304291852480) (lf 6051207677487115059220) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 100617059377319) (lf 1117002669690388552) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852101) (lf 7379562419573154644020) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577781959) (lf 972886381565771846) (lf 16577781959) (lf 16577781959)) (node (lf 3408183) (lf 8560226089090658467876) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 8707836094666878156880) (lf 13355901063)) (node (lf 1071961176664227982) (lf 9150395794262824747036) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12470512451469747699730) (lf 9150548943038434689100) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7986896979) (lf 6125057697579801018376) (lf 7986896979) (lf 7986896979))) (node (node (lf 1712265) (lf 819747502097350696) (lf 1712265) (lf 1712265)) (node (lf 12953510057) (lf 7896071247040891846696) (lf 12953510057) (lf 12953510057)) (node (lf 761931) (lf 1130533258238197772) (lf 761931) (lf 761931)) (node (lf 16712130805) (lf 8560226075896518934540) (lf 16712130805) (lf 16712130805))) (node (node (lf 12684861589) (lf 98964368547892) (lf 12684861589) (lf 12684861589)) (node (lf 17114341567) (lf 1144008871808827436) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 1044925283906158628) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 7674584207470803320854) (lf 3482023) (lf 3482023))) (node (node (lf 7046766631) (lf 112161125793868) (lf 7046766631) (lf 7046766631)) (node (lf 119310502125705) (lf 8265105214304626065460) (lf 119310502125705) (lf 119310502125705)) (node (lf 1117020816129425608) (lf 1044949473161969744) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3227973) (lf 936839987327434790) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1153049059096592422) (lf 1597575)) (node (lf 3020251147) (lf 1144037463741677664) (lf 3020251147) (lf 3020251147)) (node (lf 59928551710733) (lf 7896125297933001785398) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 1130533264412213352) (lf 7315693645) (lf 7315693645))) (node (node (lf 7453250302387237781643) (lf 112163272884259) (lf 9076861061328427384936) (lf 7453250302387237781643)) (node (lf 8929043885775664726162) (lf 8265042150715703230492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 698136016694919176) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440377399) (lf 140746615717896) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 10537312403) (lf 900827139401121836) (lf 10537312403) (lf 10537312403)) (node (lf 1548467) (lf 1144006672785571880) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 1044920335231418382) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 8560027918612425900046) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 900825483422752832) (lf 1351843) (lf 1351843)) (node (lf 97926681079912863791333380) (lf 9150449847353957941294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 1130533259983028262) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 1153035863883120662) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1062968266563715140) (lf 4630683653)) (node (lf 59926403915789) (lf 756690507627036700) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436399631) (lf 9150485886046581620800) (lf 5436399631) (lf 5436399631)) (node (lf 1040495) (lf 140754334613612) (lf 1040495) (lf 1040495))) (node (node (lf 10537246853) (lf 900805692213452828) (lf 10537246853) (lf 10537246853)) (node (lf 16443154581) (lf 9372062967922403770396) (lf 16443154581) (lf 16443154581)) (node (lf 135804116066455) (lf 1130522262853320712) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672215) (lf 1153040260990173192) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 47832446984211) (lf 900815587818102830) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362575925) (lf 7896026213243641315372) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 1044920335634071572) (lf 1843297) (lf 1843297)) (node (lf 141304358887615) (lf 8560181040999756775438) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113757855906) (lf 105561438314560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575395639430) (lf 9371909855430677545006) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927751) (lf 129752774836292) (lf 7449927751) (lf 7449927751)) (node (lf 3227943) (lf 936838887815807012) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3408241) (lf 8781623065464292442182) (lf 4764852231)) (node (lf 7449468943) (lf 7379481341585722294300) (lf 7449468943) (lf 7449468943)) (node (lf 794705) (lf 9372062987713613070400) (lf 794705) (lf 794705)) (node (lf 909421) (lf 1152999579059339272) (lf 909421) (lf 909421))) (node (node (lf 11745222795) (lf 85770229014556) (lf 11745222795) (lf 11745222795)) (node (lf 12282290327) (lf 7895990182247599030312) (lf 12282290327) (lf 12282290327)) (node (lf 12691900407449987498056) (lf 738675560435449868) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 9372058511608756486326) (lf 7969732107153134878732) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 153937533648904) (lf 900827139937992756) (lf 153937533648904) (lf 153937533648904)) (node (lf 4362592311) (lf 9150503889449974857772) (lf 4362592311) (lf 4362592311)) (node (lf 17248821465) (lf 1130534358420930582) (lf 17248821465) (lf 17248821465)) (node (lf 141303889002688) (lf 7674593213570546450452) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 127005875364007) (lf 109959484866627) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 864790092823658548) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032805) (lf 1062958374113345606) (lf 8121032805) (lf 8121032805)) (node (lf 3391803) (lf 9076734923155465437220) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2751537159) (lf 3187075) (lf 8707908152260916215888) (lf 2751537159)) (node (lf 4362461225) (lf 7379517370382741323804) (lf 4362461225) (lf 4362461225)) (node (lf 16309215443) (lf 1008918475039309900) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 8707601867903835865096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 918841537642201128) (lf 3422724115) (lf 3422724115)) (node (lf 16711688373) (lf 7527172394363048755240) (lf 16711688373) (lf 16711688373)) (node (lf 1827037) (lf 1130537656284774412) (lf 1827037) (lf 1827037)) (node (lf 136905775456473) (lf 1153040261258608652) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117414155484147122316) (lf 864791194952532022) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 7896017207143898185774) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1071946881670430756) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 1153011674626949142) (lf 3178761) (lf 3178761))) (node (node (lf 57727112224777) (lf 1144026468625399884) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 9150593965840568942644) (lf 128107132035209) (lf 128107132035209)) (node (lf 1117020816129196200) (lf 1071971070926241872) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162439) (lf 1071947978161815590) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3408201) (lf 8707755006783841157158) (lf 90119)) (node (lf 128104447402149) (lf 117656066375747) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044953874296258696) (lf 7379562420672666271798) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16040960235) (lf 140751448268880) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490004103) (lf 3441021) (lf 9076861048134287851600) (lf 13490004103)) (node (lf 532525) (lf 819740902410338332) (lf 532525) (lf 532525)) (node (lf 14832836757) (lf 9150593984532266614870) (lf 14832836757) (lf 14832836757)) (node (lf 68727329300533) (lf 7305658325498614562824) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12013723795) (lf 1008913530189774888) (lf 12013723795) (lf 12013723795)) (node (lf 136351657132200) (lf 9371846801737359360040) (lf 136351657132200) (lf 136351657132200)) (node (lf 1827027) (lf 698140415144149006) (lf 1827027) (lf 1827027)) (node (lf 17249018101) (lf 6051207674188580175886) (lf 17249018101) (lf 17249018101))) (node (node (lf 157234323701774) (lf 963877534855512118) (lf 157234323701774) (lf 157234323701774)) (node (lf 17248559293) (lf 7084369475098456277038) (lf 17248559293) (lf 17248559293)) (node (lf 1925315) (lf 91269867536422) (lf 1925315) (lf 1925315)) (node (lf 3457291) (lf 1153012774138593302) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1597587) (lf 3539287) (lf 972886377069330500) (lf 1597587)) (node (lf 15772000427) (lf 139646433460291) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 8265105215404137693238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792233005) (lf 1108013062084804712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957888517) (lf 878296495806578716) (lf 9076897092324469669996) (lf 24740957888517)) (node (lf 11363464594523139899412) (lf 9150503880653881835548) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 12618104419557713788998) (lf 1130485978969063432) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 66528440148023) (lf 9002902895471056437256) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147925125) (lf 963877534184423468) (lf 12147925125) (lf 12147925125)) (node (lf 1564843) (lf 6715425585324827770924) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 1107970730014720014) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347516) (lf 1153011674090078222) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 29140078370853) (lf 963875884313002048) (lf 29140078370853) (lf 29140078370853)) (node (lf 6912925767) (lf 9150485876150976970798) (lf 6912925767) (lf 6912925767)) (node (lf 16443580645) (lf 1130538757541249062) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1153040261929697302) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3195235) (lf 1108015258624950340) (lf 10000375941)) (node (lf 846771849111306380) (lf 7084324429206577840156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1504262754050588742) (lf 9150503900445091135552) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 8523735087) (lf 140754334629998) (lf 8523735087) (lf 8523735087))) (node (node (lf 13758734477) (lf 963859940924637212) (lf 13758734477) (lf 13758734477)) (node (lf 1499191) (lf 7084324435803647606824) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 1071941932593037320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310421687) (lf 9076861008551869251592) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117657878806662) (lf 963877534318641198) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094074909) (lf 7896071249239915102252) (lf 4094074909) (lf 4094074909)) (node (lf 193520556769360) (lf 738675561106538518) (lf 193520556769360) (lf 193520556769360)) (node (lf 9445881521099197104318) (lf 8781623034677966864398) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 30239724216359) (lf 918844280247222339) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 9372062977818008420398) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 138005084799044) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 7969885242734605287460) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 9076843028238220197958) (lf 10134560903)) (node (lf 131403384971431) (lf 783712105391308828) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432137) (lf 9371909869724328706120) (lf 14027432137) (lf 14027432137)) (node (lf 893033) (lf 8707529810309797806088) (lf 893033) (lf 893033))) (node (node (lf 14026924173) (lf 774711505823563816) (lf 14026924173) (lf 14026924173)) (node (lf 135801968418967) (lf 8264952085320225423400) (lf 135801968418967) (lf 135801968418967)) (node (lf 136904298930391) (lf 891797947766325260) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528306077785) (lf 140746884153356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 963869282075697204) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 963864886579478572) (lf 516151) (lf 516151)) (node (lf 827459) (lf 1130494776941264932) (lf 827459) (lf 827459)) (node (lf 3260675) (lf 8560226080294565445652) (lf 3260675) (lf 3260675))) (node (node (lf 8486322021408760414342) (lf 963882476215304259) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333745161) (lf 9150485879449511854132) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751456828358694338600) (lf 1130537660177088582) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408193) (lf 8781695104366632828964) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 8560226090190170095654) (lf 1138821)) (node (lf 11342749833) (lf 1117015863829921888) (lf 11342749833) (lf 11342749833)) (node (lf 630859) (lf 9150449851752004452406) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 1062968269717995608) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812293645844612) (lf 3359103) (lf 8781695132953935151192) (lf 900812293645844612)) (node (lf 3691421747) (lf 7896071240443822080028) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854691476) (lf 9372062999808240975958) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662517) (lf 9002758780282980319240) (lf 16443662517) (lf 16443662517))) (node (node (lf 1946329107) (lf 1144006675268616232) (lf 1946329107) (lf 1946329107)) (node (lf 499763) (lf 8265105207707556298792) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 85221681168398) (lf 1728715) (lf 1728715)) (node (lf 141303956185305) (lf 8781325797102559870990) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1843393) (lf 1008913531129298998) (lf 1843393) (lf 1843393)) (node (lf 581699) (lf 9150404811357684154414) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 936839992360697894) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 7969885235038023893014) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 972891874627551300) (lf 1409359877)) (node (lf 3020251173) (lf 6715371533333206204444) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472298815690) (lf 1008906380411404342) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307833233580) (lf 1071986464089030764) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9887797112474035109892) (lf 810733699330375708) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12148170901) (lf 9150548916650155622428) (lf 12148170901) (lf 12148170901)) (node (lf 119311441748167) (lf 85221278515208) (lf 119311441748167) (lf 119311441748167)) (node (lf 113039213253971786519593046) (lf 8707800026287440527368) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 188423) (lf 1116987276527599660) (lf 188423) (lf 188423)) (node (lf 1466523) (lf 7896017206044386557996) (lf 1466523) (lf 1466523)) (node (lf 1810637) (lf 747682760227078164) (lf 1810637) (lf 1810637)) (node (lf 2089087) (lf 891790796243107854) (lf 2089087) (lf 2089087))) (node (node (lf 99517413531813) (lf 1008911880586788928) (lf 99517413531813) (lf 99517413531813)) (node (lf 118210990497927) (lf 8265060175009817395246) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 138001997414468) (lf 16443547813) (lf 16443547813)) (node (lf 3178789) (lf 9003074039953478221846) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3178857) (lf 8707800060372300988486) (lf 1105927)) (node (lf 8707709974640019669132) (lf 8264916049926136627228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262753647902734) (lf 9150548936441364922432) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 1144045712696983726) (lf 630578719186059272) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 7527046286980775231620) (lf 1008895937198424092) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11437260579116744491030) (lf 8264916056523206393896) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769431) (lf 1107970729612066824) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204310192311) (lf 6051171644292049518604) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1543675913) (lf 95668451377198) (lf 1543675913) (lf 1543675913)) (node (lf 8389107741) (lf 9371810775139363586092) (lf 8389107741) (lf 8389107741)) (node (lf 123709890961617) (lf 891797948437413910) (lf 123709890961617) (lf 123709890961617)) (node (lf 141304358772929) (lf 1153051256509267982) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 88859811084653856798556166) (lf 1008916274136809507) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745223) (lf 7896026217641687826484) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577847527) (lf 17181925444) (lf 16577847527) (lf 16577847527)) (node (lf 3391797) (lf 9002902910864219226148) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208351879) (lf 3309943) (lf 1153051260267364422) (lf 11208351879)) (node (lf 1071961176664260774) (lf 7527082315773431414812) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1117002667073142856) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 7305586267904576503816) (lf 1990771) (lf 1990771))) (node (node (lf 1155209) (lf 878297596123529256) (lf 1155209) (lf 1155209)) (node (lf 12953510069) (lf 819747499480105000) (lf 12953510069) (lf 12953510069)) (node (lf 136904298930377) (lf 1044920335097200652) (lf 136904298930377) (lf 136904298930377)) (node (lf 1693419988130267224) (lf 8707754992490189996044) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279072875734867980) (lf 1008913530995081268) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1040447) (lf 9371954890327439704108) (lf 1040447) (lf 1040447)) (node (lf 942115) (lf 936838892849070116) (lf 942115) (lf 942115)) (node (lf 3350935) (lf 1153040261795479572) (lf 3350935) (lf 3350935))) (node (node (lf 22542605918217) (lf 1008918479804039244) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 8265060178308352278580) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835899561) (lf 140754334302278) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 1153051257985663012) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3457359) (lf 1153035864956862502) (lf 1138823)) (node (lf 1044928033423917192) (lf 123153624596547) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772246155) (lf 8265042165009354391606) (lf 15772246155) (lf 15772246155)) (node (lf 7315742797) (lf 140751985139800) (lf 7315742797) (lf 7315742797))) (node (node (lf 9814001136676590682123) (lf 3506559) (lf 1153051261475323992) (lf 9814001136676590682123)) (node (lf 12282388627) (lf 9371810766343270563868) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1144037459111149664) (lf 1761367) (lf 1761367)) (node (lf 1117027414004498612) (lf 972852292208853000) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 3556941829) (lf 819749701120606252) (lf 3556941829) (lf 3556941829)) (node (lf 1007679) (lf 9150593959243499175976) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 936833944174329870) (lf 1663131) (lf 1663131)) (node (lf 9445854497302812360920) (lf 7305649321597894688782) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 319523) (lf 107214598537270) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 7527136368864564609070) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1044926383417786406) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 8707800033984021921814) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 1107999865461932100) (lf 2483134469)) (node (lf 3020201997) (lf 7895963154052764991516) (lf 3020201997) (lf 3020201997)) (node (lf 1062970472097464460) (lf 7527172407557188288576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 130307430383788) (lf 1108015261108060268) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 13758472331) (lf 864780749122306076) (lf 13758472331) (lf 13758472331)) (node (lf 16443220149) (lf 1008892086760243228) (lf 16443220149) (lf 16443220149)) (node (lf 135804250415303) (lf 936833943771676680) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672243) (lf 1153035862943596552) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 5838921751) (lf 810743593928343587) (lf 5838921751) (lf 5838921751)) (node (lf 2056347) (lf 9371756731943835041836) (lf 2056347) (lf 2056347)) (node (lf 17114603743) (lf 1130512368053829652) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953199) (lf 140747018371086) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 99517413499013) (lf 1116998268757762112) (lf 99517413499013) (lf 99517413499013)) (node (lf 963880284776317062) (lf 8265105211006091182126) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274567) (lf 138003205521476) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 7674593222366639472676) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3359083) (lf 1153035867104346182) (lf 4764803079)) (node (lf 3154468879) (lf 6641611578635998052380) (lf 3154468879) (lf 3154468879)) (node (lf 663629) (lf 1008911877969543232) (lf 663629) (lf 663629)) (node (lf 1144045712696983726) (lf 639585918440816648) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3154239499) (lf 1116978477548462108) (lf 3154239499) (lf 3154239499)) (node (lf 12282388647) (lf 7084333443002902364200) (lf 12282388647) (lf 12282388647)) (node (lf 6510288969) (lf 698136016963354636) (lf 6510288969) (lf 6510288969)) (node (lf 9372063017957968232630) (lf 1153003977374351372) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 153933104447496) (lf 819754099167117364) (lf 153933104447496) (lf 153933104447496)) (node (lf 12685058205) (lf 9371846803936382615596) (lf 12685058205) (lf 12685058205)) (node (lf 17248821469) (lf 1130531059885998102) (lf 17248821469) (lf 17248821469)) (node (lf 1157564758855778496) (lf 7969669061156398088212) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 96218610196615) (lf 1117002666804314179) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874309) (lf 7527136372163099492404) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781927) (lf 1130522267014070342) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 8707800041680603316260) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3424633) (lf 8781623070961850581072) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 810733703155580956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761491) (lf 963882478765523020) (lf 1761491) (lf 1761491)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691))) (node (node (lf 114358739894408) (lf 864783498371137576) (lf 114358739894408) (lf 114358739894408)) (node (lf 16711688375) (lf 8265006128515753967656) (lf 16711688375) (lf 16711688375)) (node (lf 1007709) (lf 1071941932861472780) (lf 1007709) (lf 1007709)) (node (lf 141303956300009) (lf 8707800028486463782924) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14832345237) (lf 107214464319540) (lf 14832345237) (lf 14832345237)) (node (lf 12819292335) (lf 6715425586424339398702) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1130531060825522212) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 7969732112650693017622) (lf 3514795) (lf 3514795))) (node (node (lf 57727112241161) (lf 112158508154947) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 9150548929844295155764) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425576) (lf 1130531063778312272) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260741) (lf 972868784883269670) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 9076861025044543668262) (lf 1204363)) (node (lf 7181017131) (lf 136350381604984) (lf 7181017131) (lf 7181017131)) (node (lf 59928820162629) (lf 8265060179407863906358) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389501005) (lf 1071984265065775208) (lf 8389501005) (lf 8389501005))) (node (node (lf 1155085) (lf 117660831105059) (lf 1153051262549065832) (lf 1155085)) (node (lf 1482805) (lf 900805695703154716) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 1130481580922486792) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827109511271) (lf 7674737322161552801800) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12147925139) (lf 918828892922937388) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 6641611587432091074604) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 1130531059349127182) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 8707601871202370748430) (lf 1007723) (lf 1007723))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 11953940559313576148996) (lf 864786794288775214) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852564549) (lf 1071947981182058534) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 8560262110191096102934) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 1071975465952673860) (lf 4630814725)) (node (lf 95119232770189) (lf 9371702679952213475356) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747471) (lf 900825486912454720) (lf 7449747471) (lf 7449747471)) (node (lf 8523735087) (lf 1099009161364930670) (lf 8523735087) (lf 8523735087))) (node (node (lf 11610988677) (lf 900827138327379996) (lf 11610988677) (lf 11610988677)) (node (lf 103915996881045) (lf 1144000075715805212) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002144061571270) (lf 1044920334828765192) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204444672183) (lf 8707908112678497615880) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5838921751) (lf 900827139535339566) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 8264961094718503436332) (lf 4362575917) (lf 4362575917)) (node (lf 1585320401323098192) (lf 1130531059751780372) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 140204310388959) (lf 7969930266636251168782) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8412490009117514285188) (lf 107215269625920) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646665) (lf 9150593962542034059310) (lf 1646665) (lf 1646665)) (node (lf 7449927719) (lf 138004547862596) (lf 7449927719) (lf 7449927719)) (node (lf 3260711) (lf 972867685371641892) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 9076770970644182138950) (lf 2617434119)) (node (lf 25841409253391) (lf 7527055294175667142684) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 1144019866925105216) (lf 5436448841) (lf 5436448841)) (node (lf 7449944145) (lf 6051198663690790535176) (lf 7449944145) (lf 7449944145))) (node (node (lf 11745222791) (lf 107212853706780) (lf 11745222791) (lf 11745222791)) (node (lf 16577388711) (lf 8264925063722461151272) (lf 16577388711) (lf 16577388711)) (node (lf 15101272279) (lf 1130493675819008012) (lf 15101272279) (lf 15101272279)) (node (lf 2039929) (lf 9002749775282748817420) (lf 2039929) (lf 2039929))) (node (node (lf 153937533632520) (lf 918833290969448500) (lf 153937533632520) (lf 153937533632520)) (node (lf 4362592303) (lf 918828890305691692) (lf 4362592303) (lf 4362592303)) (node (lf 17248821457) (lf 140747891458070) (lf 17248821457) (lf 17248821457)) (node (lf 3162371) (lf 936830091722784788) (lf 3162371) (lf 3162371))) (node (node (lf 127005338427527) (lf 109964250021960) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 9371810779537410097204) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121032777) (lf 1130533262130511942) (lf 8121032777) (lf 8121032777)) (node (lf 3473723) (lf 1153035864822644772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4899020807) (lf 3219847) (lf 8781695128555888640080) (lf 4899020807)) (node (lf 385065) (lf 7527091322972686172188) (lf 385065) (lf 385065)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 8781388844198808289288) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 963877533915988008) (lf 5570207763) (lf 5570207763)) (node (lf 16711590057) (lf 7896107275837910876200) (lf 16711590057) (lf 16711590057)) (node (lf 1810643) (lf 1107970729880502284) (lf 1810643) (lf 1810643)) (node (lf 16712130793) (lf 1153049057351761932) (lf 16712130793) (lf 16712130793))) (node (node (lf 157234323701774) (lf 864791188510081078) (lf 157234323701774) (lf 157234323701774)) (node (lf 175926223028284) (lf 8264952088618760306734) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 1098968479434702884) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 7305658333195195957270) (lf 3211529) (lf 3211529))) (node (node (lf 7046766601) (lf 1008923970718318659) (lf 7046766601) (lf 7046766601)) (node (lf 128107668906121) (lf 1008905280899776564) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020815994978472) (lf 1130534362313244752) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3211591) (lf 140748628983846) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548871) (lf 3457353) (lf 8781541983078813581350) (lf 548871)) (node (lf 11342766217) (lf 117660831416406) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443769480) (lf 7527136373262611120182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 140754334384208) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520453) (lf 3473789) (lf 1153051260938453072) (lf 11342520453)) (node (lf 532521) (lf 9371765730346996776988) (lf 532521) (lf 532521)) (node (lf 16443449493) (lf 1008923972597448790) (lf 16443449493) (lf 16443449493)) (node (lf 13724918087124272316468) (lf 7674593206973476683784) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14161207443) (lf 1116985077504344104) (lf 14161207443) (lf 14161207443)) (node (lf 136352328237224) (lf 7896125290236420390952) (lf 136352328237224) (lf 136352328237224)) (node (lf 1827019) (lf 738675560569667598) (lf 1827019) (lf 1827019)) (node (lf 136905641238745) (lf 6124994650483552600078) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1581213) (lf 1008906378532012067) (lf 1581213) (lf 1581213)) (node (lf 2105537) (lf 7527091332868290822190) (lf 2105537) (lf 2105537)) (node (lf 1925283) (lf 137999849914406) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 936831191234412566) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 1044943972181000260) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 139651063988348) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114947084) (lf 963870384137617462) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 1130538761970434152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42333143932933) (lf 783715955829489692) (lf 1153056760375722092) (lf 42333143932933)) (node (lf 11363716799950764785700) (lf 918820094212669468) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12617969311018801217558) (lf 738675560167014408) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 69826975260759) (lf 1153030365385375752) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 810733704834072708) (lf 1008900885470511148) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564827) (lf 7084360466799689891884) (lf 1564827) (lf 1564827)) (node (lf 1843421) (lf 140747891392526) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675216444) (lf 7674593210272011567118) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88255274378863047984037892) (lf 963875879145463872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5839052807) (lf 900815591307804718) (lf 5839052807) (lf 5839052807)) (node (lf 15638241445) (lf 140748629696550) (lf 15638241445) (lf 15638241445)) (node (lf 3473695) (lf 8707908120375079010326) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3260771) (lf 140753326932036) (lf 11074117765)) (node (lf 1062952877763674276) (lf 7379472334386467536924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1504246260973486094) (lf 918839885421969472) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 140203773485231) (lf 140753864188020) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95118293049477) (lf 963856087936163868) (lf 95118293049477) (lf 95118293049477)) (node (lf 30239992635415) (lf 7379472340983537303592) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 1130534357481406472) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805995245751) (lf 1153051256106614792) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 117659959222418) (lf 1008901984982138926) (lf 117659959222418) (lf 117659959222418)) (node (lf 8389107765) (lf 8265006130714777223212) (lf 8389107765) (lf 8389107765)) (node (lf 15101321433) (lf 747682760361295894) (lf 15101321433) (lf 15101321433)) (node (lf 9408965512754617893054) (lf 1153040261392826382) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239321546759) (lf 918844288233209928) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933703852103) (lf 1144009971320455214) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577798375) (lf 135250333057092) (lf 16577798375) (lf 16577798375)) (node (lf 3211569) (lf 8560181053094384680996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208302727) (lf 3162487) (lf 1153049061244076102) (lf 11208302727)) (node (lf 131404458746023) (lf 9371729701549977747484) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206733) (lf 9150593976835685220424) (lf 15101206733) (lf 15101206733)) (node (lf 893009) (lf 8781316786604770230280) (lf 893009) (lf 893009))) (node (node (lf 1171593) (lf 878296496611885096) (lf 1171593) (lf 1171593)) (node (lf 135802505322663) (lf 810740300225347624) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272265) (lf 1130512367516958732) (lf 15101272265) (lf 15101272265)) (node (lf 1693419988264583272) (lf 7674737324360576057356) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1279055281468375052) (lf 1008905279020367907) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 8523341879) (lf 9371909854331165917228) (lf 8523341879) (lf 8523341879)) (node (lf 827427) (lf 90170355908644) (lf 827427) (lf 827427)) (node (lf 3293443) (lf 8707800032884510294036) (lf 3293443) (lf 3293443))) (node (node (lf 8486322024707295297670) (lf 963882483530252364) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99135754527527676485877828) (lf 900818889842688052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835915977) (lf 1107994370387132486) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440961) (lf 1153049058962374692) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 8707800042780114944038) (lf 1204357)) (node (lf 15637749925) (lf 1117015860944044099) (lf 15637749925) (lf 15637749925)) (node (lf 614411) (lf 864791192335286326) (lf 614411) (lf 614411)) (node (lf 9224444023324234301610) (lf 1071975468972752984) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3383707) (lf 1153049062452035672) (lf 1006739467)) (node (lf 12282405043) (lf 8265006121918684200988) (lf 12282405043) (lf 12282405043)) (node (lf 134154915823764) (lf 1144031961553010774) (lf 134154915823764) (lf 134154915823764)) (node (lf 16712114405) (lf 1153012773199069192) (lf 16712114405) (lf 16712114405))) (node (node (lf 3556941843) (lf 783720904101576748) (lf 3556941843) (lf 3556941843)) (node (lf 1007677) (lf 9150548923247225389096) (lf 1007677) (lf 1007677)) (node (lf 2056403) (lf 137998239301646) (lf 2056403) (lf 2056403)) (node (lf 17249018089) (lf 1153003977508569102) (lf 17249018089) (lf 17249018089))) (node (node (lf 15033958556) (lf 1116992774085738550) (lf 15033958556) (lf 15033958556)) (node (lf 614467) (lf 819750798014988334) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 1130517866820010022) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 1153030366324899862) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 1044949469739221060) (lf 2483101701)) (node (lf 3020251149) (lf 7084306414808068325404) (lf 3020251149) (lf 3020251149)) (node (lf 990906280989769868) (lf 9371954895824997842998) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1067481769849749676) (lf 1130534364192292972) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9887797121270128132100) (lf 819744752848519196) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 99517816152213) (lf 963856090486456348) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748119) (lf 137997836648456) (lf 119311441748119) (lf 119311441748119)) (node (lf 113039213253971786519593014) (lf 8781587002582412951560) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 450583) (lf 94568939749420) (lf 450583) (lf 450583)) (node (lf 2056371) (lf 8264952087519248678956) (lf 2056371) (lf 2056371)) (node (lf 1810589) (lf 85222083821588) (lf 1810589) (lf 1810589)) (node (lf 1720444884832141422) (lf 936826793187901454) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 95119098552453) (lf 1008911876090257472) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007083520135) (lf 9150503890549486485550) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892455) (lf 114359611818052) (lf 1892455) (lf 1892455)) (node (lf 3195173) (lf 9076861016248450646038) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 8781587036667273412678) (lf 1006706695)) (node (lf 1062952877763625100) (lf 9150359765465805717532) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712209) (lf 963875881695756352) (lf 1712209) (lf 1712209)) (node (lf 131407344877742) (lf 7674476113383164837896) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1171471) (lf 1008892084880957468) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578646) (lf 774711503206318120) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288983) (lf 1130538755527983112) (lf 6510288983) (lf 6510288983)) (node (lf 135805189939383) (lf 1152999579327774732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 5972877333) (lf 95665833664558) (lf 5972877333) (lf 5972877333)) (node (lf 12953559221) (lf 7527172396562072010796) (lf 12953559221) (lf 12953559221)) (node (lf 141302345474265) (lf 936833944711200790) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303956119745) (lf 1153052356020912142) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88859811120682653817520134) (lf 1008916274136809539) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933166964745) (lf 8264961099116549947444) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911047) (lf 936857584546742342) (lf 16040911047) (lf 16040911047)) (node (lf 3424565) (lf 1153030367264423972) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355835527) (lf 3342711) (lf 1153052359779008582) (lf 13355835527)) (node (lf 1071952929991475342) (lf 7896017197248293535772) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 7718232147) (lf 9372062992111659581512) (lf 7718232147) (lf 7718232147)) (node (lf 7986913395) (lf 8707538817509052563464) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026907785) (lf 810740302842593320) (lf 14026907785) (lf 14026907785)) (node (lf 12282405033) (lf 7379562412976084877352) (lf 12282405033) (lf 12282405033)) (node (lf 1117015867454570696) (lf 1130531059214909452) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141303956300021) (lf 1153030365653811212) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 10478164998020038557708) (lf 98964368424995) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 12953575607) (lf 1116987273910353964) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 1130517866685792292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 1153049057888632852) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241189) (lf 1117004865827602499) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 9150503893848021368884) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108474212521) (lf 972891879123910736) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178821) (lf 1153052357497307172) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 8560262118987189125158) (lf 1204359)) (node (lf 1400875) (lf 123158389555296) (lf 1400875) (lf 1400875)) (node (lf 1053954476615417994) (lf 900819989354315830) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478797) (lf 140754334449752) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3539327) (lf 1153056759033544792) (lf 9597722763)) (node (lf 16308953267) (lf 7527172387765978988572) (lf 16308953267) (lf 16308953267)) (node (lf 48934106587207) (lf 1144050653250683000) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023543) (lf 1044909887320522760) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465157) (lf 864785697394393132) (lf 29139004465157) (lf 29139004465157)) (node (lf 11585104751533025017898) (lf 1008898683830009896) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 9224371956932425629850) (lf 1130517865209397262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2056315) (lf 7674584203072756809742) (lf 2056315) (lf 2056315))) (node (node (lf 352291) (lf 900825483422728227) (lf 352291) (lf 352291)) (node (lf 1728707) (lf 7896071250339426730030) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1130531060959739942) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 8781587010278994346006) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 140751447654468) (lf 4630618117)) (node (lf 7315234853) (lf 8264898035527627112476) (lf 7315234853) (lf 7315234853)) (node (lf 1062970472298815628) (lf 7896107289032050409536) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1957999) (lf 1108015258960576620) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049483) (lf 864776894858919964) (lf 95118293049483) (lf 95118293049483)) (node (lf 12148056213) (lf 9371954881531346681884) (lf 12148056213) (lf 12148056213)) (node (lf 119311441649815) (lf 1130517864806744072) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775538391) (lf 8560262102494514708488) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 3691175955) (lf 900815587817930787) (lf 3691175955) (lf 3691175955)) (node (lf 9224227824150015983770) (lf 7084369473998944649260) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 936833944576983060) (lf 17114587351) (lf 17114587351)) (node (lf 141304358953183) (lf 7674737325460087685134) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 125906229502117) (lf 105561438289955) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035937878814244998) (lf 9150548926545760272430) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274535) (lf 127553751547972) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 7969741127546529169444) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3457387) (lf 8560262136579375169606) (lf 1543626759)) (node (lf 3154436111) (lf 6715398554930970476572) (lf 3154436111) (lf 3154436111)) (node (lf 6510223433) (lf 9371954901322555981888) (lf 6510223433) (lf 6510223433)) (node (lf 7449976937) (lf 7674485120582419595272) (lf 7449976937) (lf 7449976937))) (node (node (lf 122887) (lf 1116999920441557020) (lf 122887) (lf 122887)) (node (lf 12819292327) (lf 7379481348182792060968) (lf 12819292327) (lf 12819292327)) (node (lf 8120967257) (lf 1130481581190922252) (lf 8120967257) (lf 8120967257)) (node (lf 9150697582724241866934) (lf 7305649320498383061004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1261056275651919880) (lf 864790095440904244) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 12684992669) (lf 7896125292435443646508) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441489) (lf 1062934734277804054) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304291655872) (lf 1153003977911222292) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 127004935774343) (lf 1117002671837872200) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120437257) (lf 7896071253637961613364) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 1044943975603830854) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 8781587017975575740452) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 9076770976141740277840) (lf 7305658333200028598407)) (node (lf 4362461229) (lf 9371756723147742019612) (lf 4362461229) (lf 4362461229)) (node (lf 1990867) (lf 9371909871923351961676) (lf 1990867) (lf 1990867)) (node (lf 16577880275) (lf 7674584199774221926408) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 900812295390167080) (lf 1204243) (lf 1204243)) (node (lf 16711606441) (lf 9150449844055423057960) (lf 16711606441) (lf 16711606441)) (node (lf 680011) (lf 1130534357749841932) (lf 680011) (lf 680011)) (node (lf 141303956299993) (lf 1153035863212032012) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12684861581) (lf 1144013272338382900) (lf 12684861581) (lf 12684861581)) (node (lf 17114325175) (lf 7084360467899201519662) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1062939682415673380) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 8707601875600417259542) (lf 3547567) (lf 3547567))) (node (node (lf 2751766537) (lf 112163273277516) (lf 2751766537) (lf 2751766537)) (node (lf 128107668971721) (lf 963869284625989684) (lf 128107668971721) (lf 128107668971721)) (node (lf 1049465172316979368) (lf 1062963871671484496) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3293509) (lf 1044926379994939430) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1153051258119880742) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 136347764326467) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 9150503894947532996662) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 1130534363923857512) (lf 8389500973) (lf 8389500973))) (node (node (lf 24740957888523) (lf 756694358065217564) (lf 1153052362060709992) (lf 24740957888523)) (node (lf 64324987412501) (lf 9371846795140289593372) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 698139315229851656) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827109511255) (lf 7969885227341442498568) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99516339626117) (lf 918841537910636588) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 6715398563727063498796) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 1062934733740933134) (lf 6510321693) (lf 6510321693)) (node (lf 2089211) (lf 8781388847497343172622) (lf 2089211) (lf 2089211))) (node (node (lf 1400995) (lf 918839888039215168) (lf 1400995) (lf 1400995)) (node (lf 11953940561512599404548) (lf 9371810776238875213870) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 1130534359494672422) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 8707836062781040951318) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 140751984590916) (lf 9463472261)) (node (lf 130303739125925) (lf 6420241642551826022428) (lf 130303739125925) (lf 130303739125925)) (node (lf 5033746447) (lf 9371846814931498893376) (lf 5033746447) (lf 5033746447)) (node (lf 909359) (lf 1130537662861443182) (lf 909359) (lf 909359))) (node (node (lf 13758472325) (lf 918823944650850332) (lf 13758472325) (lf 13758472325)) (node (lf 134702859460757) (lf 6420241649148895789096) (lf 134702859460757) (lf 134702859460757)) (node (lf 8191327264458147414166) (lf 1130531058946473992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775440087) (lf 1153049057083326472) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118209782145171) (lf 918829992434565166) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362575901) (lf 819749698503360556) (lf 4362575901) (lf 4362575901)) (node (lf 1585320401323098192) (lf 1062934734143586324) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 9445881521099734106334) (lf 8560226076996030562318) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8412526037914533249156) (lf 1144019869408149568) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120453701) (lf 1008901982364893230) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798663) (lf 130852286480452) (lf 7986798663) (lf 7986798663)) (node (lf 3309863) (lf 1044925280483311652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3482023) (lf 1153040265150922822) (lf 4764917767)) (node (lf 34637770711055) (lf 7895990175650529263644) (lf 34637770711055) (lf 34637770711055)) (node (lf 6510223437) (lf 8265105225299742343240) (lf 6510223437) (lf 6510223437)) (node (lf 909417) (lf 6124985639985762959368) (lf 909417) (lf 909417))) (node (node (lf 95667109314694) (lf 1144003926019784732) (lf 95667109314694) (lf 95667109314694)) (node (lf 16577388695) (lf 9150368779262130241576) (lf 16577388695) (lf 16577388695)) (node (lf 14564384969) (lf 747682759690207244) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393833) (lf 1153011673955860492) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1286299) (lf 918833285130903604) (lf 1286299) (lf 1286299)) (node (lf 532543) (lf 9371864818334892130348) (lf 532543) (lf 532543)) (node (lf 9445746397716005191888) (lf 140747555692566) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3187075) (lf 7674737328758622568468) (lf 3187075) (lf 3187075))) (node (node (lf 6715398561535624495238) (lf 1144024267454660680) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333810761) (lf 7527172400960118521908) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121032745) (lf 1071965573368102982) (lf 8121032745) (lf 8121032745)) (node (lf 3506491) (lf 8560262117887677497380) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899282953) (lf 3375485) (lf 9076843033735778336848) (lf 4899282953)) (node (lf 532527) (lf 7896026204447548293148) (lf 532527) (lf 532527)) (node (lf 16443449555) (lf 1117004866096398412) (lf 16443449555) (lf 16443449555)) (node (lf 68727597867123) (lf 9002749773083725561864) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 1008898681950502947) (lf 10134659219) (lf 10134659219)) (node (lf 16711688361) (lf 8265042157312772997160) (lf 16711688361) (lf 16711688361)) (node (lf 1810635) (lf 1130538755796418572) (lf 1810635) (lf 1810635)) (node (lf 16712130777) (lf 9003074034455920082956) (lf 16712130777) (lf 16712130777))) (node (node (lf 19193315342) (lf 878307492667850806) (lf 19193315342) (lf 19193315342)) (node (lf 1581247) (lf 9150395804158429397038) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1107975678689460260) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 7674593214670058078230) (lf 3227913) (lf 3227913))) (node (node (lf 10920940888539839889416) (lf 1008923977362178134) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1044953874766045382) (lf 9371954894725486215220) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1925227) (lf 1130537660848177232) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 7674737338654227218470) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 1153030367398641702) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 1144031961552699459) (lf 15637749927) (lf 15637749927)) (node (lf 1044953874766045320) (lf 7896071254737473241142) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15906726059) (lf 1044953871208480856) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490004101) (lf 3506557) (lf 1153052360450097232) (lf 13490004101)) (node (lf 1369129474180087848) (lf 7379562406379015110684) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 134155184308434) (lf 9371954913417183887446) (lf 134155184308434) (lf 134155184308434)) (node (lf 16712114419) (lf 7969741112153366380552) (lf 16712114419) (lf 16712114419))) (node (node (lf 7748434236364146507923) (lf 92369916493864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328220840) (lf 8265060171711282511912) (lf 136352328220840) (lf 136352328220840)) (node (lf 2056415) (lf 747682759824424974) (lf 2056415) (lf 2056415)) (node (lf 16712114409) (lf 7305586271203111387150) (lf 16712114409) (lf 16712114409))) (node (node (lf 1843357) (lf 1008906383028650038) (lf 1843357) (lf 1843357)) (node (lf 1597507) (lf 7896026214343152943150) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 891803996086911014) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 140747555242006) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1089541) (lf 3359067) (lf 1062958370958917700) (lf 1089541)) (node (lf 15772016811) (lf 6346436651858344083484) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 9371909859828724056118) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 140753058881640) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 42334217805837) (lf 878297595318222876) (lf 1153056760509939822) (lf 42334217805837)) (node (lf 11363716799950764785684) (lf 9371864809538799108124) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12618104419557713788950) (lf 747682759421771784) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 65428660084791) (lf 7969930263337716285448) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1237015) (lf 1008900880973979692) (lf 1237015) (lf 1237015)) (node (lf 2056383) (lf 7379508371979579588652) (lf 2056383) (lf 2056383)) (node (lf 15101305037) (lf 140754333843470) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050138345532) (lf 8781397854696597929998) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 88255274414891845003001860) (lf 963877535526600768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821732469624815622) (lf 9371846805035894243374) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 140754334040102) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 8781695096670051434518) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 7969930297422576746566) (lf 11074183301)) (node (lf 1062944631225090188) (lf 7527046286976412385308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1504262754050588686) (lf 9371864829330008408128) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 140203773452463) (lf 140754334679156) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835717) (lf 963877533110681628) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 7527046293573482151976) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 1098963530357309448) (lf 1777753) (lf 1777753)) (node (lf 140204310323415) (lf 9003083039456151584776) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963870385950048390) (lf 1008901980485607470) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 9150449846254446313516) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 85222218039318) (lf 15101321425) (lf 15101321425)) (node (lf 141304358969569) (lf 1153049057485979662) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 56627600613383) (lf 963880277192015939) (lf 56627600613383) (lf 56627600613383)) (node (lf 57729796874311) (lf 7084369478396991160372) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 138005219033156) (lf 15638257863) (lf 15638257863)) (node (lf 3244337) (lf 8707755005684329529380) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 8781713137456840015942) (lf 13355786375)) (node (lf 131403384938639) (lf 6715425576528734748700) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206729) (lf 1008916276016054344) (lf 15101206729) (lf 15101206729)) (node (lf 860241) (lf 1153002877594271752) (lf 860241) (lf 860241))) (node (node (lf 14026924169) (lf 783718697226534947) (lf 14026924169) (lf 14026924169)) (node (lf 135801968320663) (lf 7379517376979811090472) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711950553) (lf 936833944040112140) (lf 16711950553) (lf 16711950553)) (node (lf 1693419988264583256) (lf 7969885229540465754124) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1279072873654419468) (lf 1008905283517022260) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 516143) (lf 9150593961442522431532) (lf 516143) (lf 516143)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 1153035863748902932) (lf 3318163) (lf 3318163))) (node (node (lf 1384489) (lf 1008918477656555596) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 9371846808334429126708) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 128108608430249) (lf 1130538759688732742) (lf 128108608430249) (lf 128108608430249)) (node (lf 3506497) (lf 9003074047650059616292) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 8781587019075087368230) (lf 1335429)) (node (lf 128104447385737) (lf 1117015865977405536) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 9371810780636921724982) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1130534362850115672) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3408255) (lf 9003074076237361938520) (lf 2885787659)) (node (lf 12148170899) (lf 9150449837458353291292) (lf 12148170899) (lf 12148170899)) (node (lf 134155184259220) (lf 1117015861212676192) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114357) (lf 891787497708224520) (lf 16712114357) (lf 16712114357))) (node (node (lf 1946329093) (lf 878297596391964716) (lf 1946329093) (lf 1946329093)) (node (lf 516147) (lf 963862687556223016) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 891797947900542990) (lf 1728667) (lf 1728667)) (node (lf 17249018073) (lf 6125057700878335901710) (lf 17249018073) (lf 17249018073))) (node (node (lf 1335331) (lf 100066497888310) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 9371765740242601426990) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 972868789379727398) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 7969930271034297679894) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 1062963868517138500) (lf 4630585349)) (node (lf 59926403964965) (lf 7379454319987958022172) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697804) (lf 1116992771468492854) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130307833036972) (lf 1099008061853302892) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 10537246859) (lf 819740898585133084) (lf 10537246859) (lf 10537246859)) (node (lf 12685058213) (lf 9371909845535072895004) (lf 12685058213) (lf 12685058213)) (node (lf 122610110881991) (lf 891797947497889800) (lf 122610110881991) (lf 122610110881991)) (node (lf 113038991888536552793096246) (lf 9002947931467330224136) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 712727) (lf 94566322036780) (lf 712727) (lf 712727)) (node (lf 1400987) (lf 9150395803058917769260) (lf 1400987) (lf 1400987)) (node (lf 14832738461) (lf 137998641954836) (lf 14832738461) (lf 14832738461)) (node (lf 1720444884832141374) (lf 972855590743736334) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 125905692598437) (lf 1008913531800387648) (lf 125905692598437) (lf 125905692598437)) (node (lf 127008023044231) (lf 918829989817319470) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449944167) (lf 138002668585028) (lf 7449944167) (lf 7449944167)) (node (lf 3227941) (lf 1153051257046138902) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 9002947965552190685254) (lf 1543577607)) (node (lf 1433647) (lf 774704906136551452) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 9371909865326282195008) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663150) (lf 1152998479547695112) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3154239499) (lf 1008913529384468508) (lf 3154239499) (lf 3154239499)) (node (lf 11437512780695877238806) (lf 9371720700947792756776) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5973401673) (lf 140747891343368) (lf 5973401673) (lf 5973401673)) (node (lf 9372063017957968363734) (lf 7305586270103599759372) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5972877321) (lf 107214061666350) (lf 5972877321) (lf 5972877321)) (node (lf 12953559213) (lf 7896107278036934131756) (lf 12953559213) (lf 12953559213)) (node (lf 15101305049) (lf 972862741730230294) (lf 15101305049) (lf 15101305049)) (node (lf 141304291852512) (lf 1153056754067488782) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 88859811120685952352403462) (lf 1008916280780783688) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259986953) (lf 819754096549871668) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911015) (lf 1130517868967493702) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 7969930278730879074340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3375481) (lf 8560262142076933308496) (lf 11208417415)) (node (lf 1071961176664260750) (lf 8264952078723155656732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5839151123) (lf 1144024264971616328) (lf 5839151123) (lf 5839151123)) (node (lf 7852679251) (lf 1153003977105915912) (lf 7852679251) (lf 7852679251))) (node (node (lf 1712269) (lf 819747494782369827) (lf 1712269) (lf 1712269)) (node (lf 16711606453) (lf 7527136365566029725736) (lf 16711606453) (lf 16711606453)) (node (lf 761939) (lf 1062934733606715404) (lf 761939) (lf 761939)) (node (lf 136905775554793) (lf 7969930265536739541004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537312397) (lf 98966986260532) (lf 10537312397) (lf 10537312397)) (node (lf 12953575599) (lf 9372062976718496792620) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 972867689868099620) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 9076861015148939018260) (lf 3449251) (lf 3449251))) (node (node (lf 2751782921) (lf 1117004870861127756) (lf 2751782921) (lf 2751782921)) (node (lf 128107668906183) (lf 918833288352202804) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835670185) (lf 1130522267685158992) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195205) (lf 891803990382641190) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 8707836071577133973542) (lf 1335431)) (node (lf 3154485291) (lf 1144037459110920259) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 9371846809433940754486) (lf 1679437) (lf 1679437)) (node (lf 68726792478765) (lf 1062977065811017832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 13624254603) (lf 109964249595939) (lf 8781713156148537688168) (lf 13624254603)) (node (lf 16308920467) (lf 7896107269240841109532) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 698134917183275016) (lf 65426915254343) (lf 65426915254343)) (node (lf 66528440377431) (lf 1062924286098440200) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 99516339626131) (lf 900814488306286627) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564861) (lf 9371954888128416448552) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 972862741193359374) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 7969732108252646506510) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 900825489529700416) (lf 417827) (lf 417827)) (node (lf 11953832472922519257092) (lf 8265006131814288850990) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315693637) (lf 1062940781927301158) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 9076734915458884042774) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 1044953867785797700) (lf 2483200005)) (node (lf 7315234829) (lf 9150341751067296202780) (lf 7315234829) (lf 7315234829)) (node (lf 7449747527) (lf 8265042170506912530496) (lf 7449747527) (lf 7449747527)) (node (lf 909415) (lf 1130538762238869612) (lf 909415) (lf 909415))) (node (node (lf 112711552835723) (lf 878307490923020316) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443154597) (lf 1116978477817331740) (lf 16443154597) (lf 16443154597)) (node (lf 135804250415255) (lf 972862740790706184) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204444672231) (lf 8707836055084459556872) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5838659603) (lf 900815593925050414) (lf 5838659603) (lf 5838659603)) (node (lf 1548349) (lf 7527091331768779194412) (lf 1548349) (lf 1548349)) (node (lf 139653010940118) (lf 1130517865612050452) (lf 139653010940118) (lf 139653010940118)) (node (lf 141304358887647) (lf 7969885230639977381902) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6641602578041397330052) (lf 105564056027200) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8486466154191170060422) (lf 963865986091106350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 138004279394372) (lf 7986864231) (lf 7986864231)) (node (lf 3211559) (lf 1153012775078117412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 8707836089169320017990) (lf 2617368583)) (node (lf 7449468967) (lf 7084333436405832597532) (lf 7449468967) (lf 7449468967)) (node (lf 663625) (lf 1116998269026631744) (lf 663625) (lf 663625)) (node (lf 7449976913) (lf 8707502788712033533960) (lf 7449976913) (lf 7449976913))) (node (node (lf 385039) (lf 89620667662364) (lf 385039) (lf 385039)) (node (lf 12819292311) (lf 7527055300772736909352) (lf 12819292311) (lf 12819292311)) (node (lf 8120901705) (lf 698139315498287116) (lf 8120901705) (lf 8120901705)) (node (lf 9372063017957162926262) (lf 7674584201973245181964) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 153937533648916) (lf 878307492533633076) (lf 153937533648916) (lf 153937533648916)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 1071941933532561430) (lf 15101272273) (lf 15101272273)) (node (lf 1157564758855778496) (lf 7674584206371291693076) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 100617059360903) (lf 109962102538312) (lf 100617059360903) (lf 100617059360903)) (node (lf 57730333745221) (lf 8265006135112823734324) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1130531063107223622) (lf 1908841) (lf 1908841)) (node (lf 3359035) (lf 9002947946860493013028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3539321) (lf 1153040265822011472) (lf 1122313)) (node (lf 385069) (lf 7084369465202851627036) (lf 385069) (lf 385069)) (node (lf 1728659) (lf 9150593979034708475980) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 7969732104954111623176) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 900827139132686376) (lf 1543675923) (lf 1543675923)) (node (lf 12953493673) (lf 864783495753891880) (lf 12953493673) (lf 12953493673)) (node (lf 1558312547454173258) (lf 1098963530625744908) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 17249018103) (lf 8707836057283482812428) (lf 17249018103) (lf 17249018103))) (node (node (lf 14832345229) (lf 1144021519816441908) (lf 14832345229) (lf 14832345229)) (node (lf 17114325167) (lf 7527082325669036064814) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 1130533259848810532) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 9076536757075279380502) (lf 3383707) (lf 3383707))) (node (node (lf 7046766629) (lf 1144026463994478659) (lf 7046766629) (lf 7046766629)) (node (lf 119311039013001) (lf 9371909858729212428340) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150634525732254580904) (lf 1130533262801600592) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3342661) (lf 1062940778772856870) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 1153052357631524902) (lf 1597579)) (node (lf 11745468587) (lf 136352529088632) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162573) (lf 918834387863830582) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315497005) (lf 1099005862830047336) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143932939) (lf 878294296783290396) (lf 9076870070726705397868) (lf 42333143932939)) (node (lf 64325524299813) (lf 7896125283639350624284) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426781003799) (lf 1130484879457419272) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 8560181037701221892104) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10537312389) (lf 963864889196724268) (lf 10537312389) (lf 10537312389)) (node (lf 2056381) (lf 8264925065921484406828) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 1071941932995690510) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 9002749776382260445198) (lf 2056435) (lf 2056435))) (node (node (lf 1466531) (lf 918839882200670272) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 7896107279136445759534) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1130537658029604902) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 8781623039076013375510) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 1071984262045827140) (lf 10000343173)) (node (lf 130304812884133) (lf 6641602571436743295004) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698319) (lf 7896125303430559924288) (lf 7449698319) (lf 7449698319)) (node (lf 8523735147) (lf 1108016360619688046) (lf 8523735147) (lf 8523735147))) (node (node (lf 11611119757) (lf 918820090991370268) (lf 11611119757) (lf 11611119757)) (node (lf 134702322458773) (lf 6641602578033813061672) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061571222) (lf 1062934733338279944) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775308983) (lf 8781713103371979554824) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145159) (lf 918841538044854318) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389140541) (lf 7379562415175108132908) (lf 8389140541) (lf 8389140541)) (node (lf 193520556802136) (lf 1071941933398343700) (lf 193520556802136) (lf 193520556802136)) (node (lf 9445881521099734106302) (lf 1153035863346249742) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8412526040113556504708) (lf 1144019866924638272) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 9371954891426951331886) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986798631) (lf 138004682096708) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 140748494766116) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 8707908146763358076998) (lf 4765048839)) (node (lf 61026049777679) (lf 8264925057125391384604) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 9150548940839411433544) (lf 6510223433) (lf 6510223433)) (node (lf 909393) (lf 7305577260705321746440) (lf 909393) (lf 909393))) (node (node (lf 9597722761) (lf 1144000075715338268) (lf 9597722761) (lf 9597722761)) (node (lf 100617327796375) (lf 9371729708147047514152) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 1130494775330652172) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393817) (lf 936825693676273676) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1269907) (lf 918841538447507508) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 8265105209906579554348) (lf 8523358271) (lf 8523358271)) (node (lf 843877) (lf 140754333909014) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 1153030366190682132) (lf 3195139) (lf 3195139))) (node (node (lf 8486322024707362447522) (lf 1144024269602144328) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933703852041) (lf 7896107282434980642868) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047028777) (lf 1130534361642156102) (lf 7047028777) (lf 7047028777)) (node (lf 3350935) (lf 8707836070477622345764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152082650513412) (lf 3391869) (lf 1153049061915164752) (lf 9740205152082650513412)) (node (lf 4362444841) (lf 8264961085922410414108) (lf 4362444841) (lf 4362444841)) (node (lf 14564352149) (lf 9372062994310682837068) (lf 14564352149) (lf 14564352149)) (node (lf 68727329415221) (lf 1153011673687425032) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12013707411) (lf 1008898686447255592) (lf 12013707411) (lf 12013707411)) (node (lf 105565331554472) (lf 9150485872852442087464) (lf 105565331554472) (lf 105565331554472)) (node (lf 2056413) (lf 140754333827084) (lf 2056413) (lf 2056413)) (node (lf 141303956283625) (lf 9076861010750892507148) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 19193643030) (lf 963870386754863158) (lf 19193643030) (lf 19193643030)) (node (lf 17248559295) (lf 810743598760230958) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 140748495478820) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 8707610882799672016918) (lf 3293449) (lf 3293449))) (node (node (lf 11342766245) (lf 1117010368419266646) (lf 11342766245) (lf 11342766245)) (node (lf 972891882211819656) (lf 1116991671956865076) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7449976939) (lf 1107999867945271376) (lf 7449976939) (lf 7449976939)) (node (lf 3293511) (lf 7969885243834116915238) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p40018 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fc7d9924505ba490e0a89242a48f093c06e52418b82064c1c5877b0f021dfc43d87df1062210c40087bd074e072c249824f24821b52922cfc10b82064c7e780531fb248e43ff88310f7a073416182c902a23dc4921d1371ead49062c0866b0c9a15b42ff8fd4a47f3f3c2e4923da2ee48ee0a78f70a4730e2c2de8497074d48de3798fdaa46b19b43575223a44613b2919c1511ead48c609983a6a45f0e6c916d1150ff548ae3ef8800a45320c43de52278e1e3f6a912c5050855488e2ac8fdaa44300bc1cc521f8b961b642c08652895b12c42568514a43b469c425521b88823f5290cc2dd0281485e12b81caa42b0e242cd839aa42705c431944c38e663f6a260c4c10a06130a908c0732279483e23984bea41b0b248fc520b8776178c904c5911f71481e01680291dad48162de84a1074d480e418877ea403018c04551ff8b461c142fb51fd8b461c1c2fb51fb80aa023400351f9832647c28fbc4b5076d47d60068009028147ce0048142a3e316d402d81cca3df19cc37886d487630e441d851ed80da0ed28f5c71906d61cbc8f4d0b702fd444e0399112a3cf12cc1d8414982922f641a48b2482930cfc19c833b166105160a48015028947960cc8045036d18ce07e81248c5f18cc2b8862ea3c711842938434a3c316cc2f151df8ce61a4a8eec0fd028506960c880330472069236bc71d0ea51b4e369857b0dad07962e981e4a3b70dbc89647d390ea1f4a8ecc5cb0e661b428ebc6d10d9e0b9c25e51d588ea19e28e9c2ab024947460ce82210049473e127864ca39b005c2c551cb8716017c1d351c980a2017c751486190ae21828e3c28d0669471618e832f0485470e0cd85cf0b1547063288778a36f0f248db51bf840a173c03281e0a37b01fc3d6c7ad10cf21ec3bd47c790ce1f1a8ddc651109546de8d991b700fd46e603f87f9236f21e43bc51b5843e09a233ac58b0e3e19d428a51b38716064c3da87f9039a1a8c1d351b18b8617ca43fc191221606a23b6c87f0eda20d429f51af86b60dea439c33d06f51dbe3b78872a35b0cfc39151ab87120e628d4c7ab234f21e43fc51a58a02144c21651a383220692391c7170e454686134864ca33f1c5c1a28722a33b170c2f8519b871216441e98398a3331e243d751978c9a087c19a51958b220f5c2f151938a5610b28c8c71d0a6a1b2c3a0518f86c604b40bf518d86ce035c0c0518b8692188c3935189907620f43f35187894e461640e87a28ec3066402085ab056e082c0de475f800e1d843af51838c1210528bec07122f946062a0873122ff222c419478f90ea1e3a8bec391097217441dc517b86ee1d128bcc5a5040617d28bbc19b05b2081c0f151758b2606928abc39122ad45ce1ba873ea2e312cc1db516f8d5e15842f1510d8b4617ca002c005000244328b6c295066945ae1c883eb0b8e0eda8b4c4b50771459e43c884aa2cb03f40a347458e3a1d121d9c3910765458e239851490c7087c12147678ece218a8b0cd211a3e14528afc8310fe9457643d87ac876712d41f483b2a2b70fac8acc5c722a5455e25a83e9076d1ece07f83348ed71dac3d9409982c20262886c5910bc644141cd479fa21a1e7a8aac3910765454e1c883b4a2a317348a7c5d504d545360cd914ca27b0e4489e514d83c617242ea8402a297148c28e8b68a26744cc3cf51498c6a09ba8a3c445228b1dc43d247778eee1e7a862c01b0281204e8628812a287180c3245141a22e21f289fc71d03ca173c2e98744a27b17541da513b8336079289cc103028144de07e8140a26b11ac244480f901e44ce4468832a263047c08c8024a25f1604349512d843e09ba895c52b091144a61c883b8a24f443c2a051258722448e2ea83b8a243066c2ea81e4a23f149c230842ca23b1d1c3a48c52a23711cc24751198fe21e264338788a22f2234407511590f61fba889c5d503c520664468818a2231e5441a47718ee2204a3bbc77710661502887d0c110694436446887c904320f4410481d8ede20723eac821107a1f52885c7f510621ec2884c34f21d120963f7887b1049441e3e688750f2d1cfe38e873ea20b1fbc43d884ca2071a041a28724a20343dc87fc6030c5543f610f826aa1f717142f845fb843e189c0d782448bf317e42b785faa1f315ec2c08648a1ef15bc2b88648a1eb1dcc44350f3813643c630790e8a1df172c368485b8ee2216a86ac34721a943b6445887c8e5b1c6431c872ca1c70d0c87150eb833a067c19a50b38e320d7c31c90b306f543a610f8248a16742cc39850e78f6a21e43f650e588221452863c717218d438e38b85230d021c92870d0c906f51f0e3f1879591021e523aec351043e06ac86f8429048908763ae87c30439437e0d590dd86a2090a3e5c8810f95436e1c983950a294366084867b0915435e03883b4a1ab148c30e8726a1a70a3486750d1867e0cf454d50cf843e0d4419a50cd8a4605a2865c10902ad432686087e2a18f148c39247e98f56194643c87b48c9f193c2bc86508eeb1dd43f448418eba21042b650c590ba2242861c47309154306440887ea1771c6485d50bf8fc242f6446879ea17718e41b587312173060485bc8930f4f20f43d3488b911a222a85ac351048942ce445888d0fc11dce3b9879aa16311642a050af8a3a0cf40b450ad86ba05fa855c40f085542a6306832f0a29) (ReplayFast.packedGroup 6 0x4a661dd83b4a52f0eec8f35295a4a603d41dd91591fa14a4e03983b4a5134a1c2fa52539f8203d47e892530e224a22948c20901154a3e2cd8684a4a7494c7e052899f9e0efc7dc52539fa2494c10880f5077617e47e8525381ea39d41e18fb8a47b064c92581cb0586093c0a0801b01b947ee0a58f708faf00fc04542ab911a1f5c18a40f59fa203d48fd82aaa4371c4491f51fb80da3c540338e7500e23dc40398fb30096006491f83ef0b8e07bc929877f10621ef492685bf23ce3f62155c0f500963f447e082ab00c601947b88fb323f6170436d87110df61c1c7e78fd91fae126491c866d059248f28fdc0651f66018478a82550096018c7b885c1032608441c591fb1f9e12641d387fb0ffe21ec41887ef0f7a073c16183031f7205347ab82b91fae485401a80eb1dad47ee0328fb300c23c5412a804b00c63dc42e08193042203ac76b91fb1eae49e494481cf05860c141c28fdaa3f703dc01891fa85573f4407a8fc105563ecc2e08e75243601a478a804b03de49343da88790ef2494a926c19303de493290dce751ee249441558fc11f66012c0f7807f0b820e2c3c0877f0fbe20c440087bd074e04cc92542ab9cea01bc7b8923f00d63c540378f71040e17247e0804b002e4944388814b1eae0aac1c582db1fb2496490242ab9ada35ac181830503be0aac158836f066a098c90d52598ff621ec3f79258a51b16849225259a4f24962172c14d1ee103d61728e751fa203d4932c3910b8e0fcc1da44918336444a07acfd124ca03d2246c48d09f61242945c34f048548ae35f84c081eb3f041728e751fa248ac7b8925b1f664a2c1fd8fcf1f7203ac76b803501e94a2e9158f7124b63ecc108808b1f72009c10885c100be064c8fa80e505863c5412a81cf22e216342fb85c3243548ae108922b07f63f3c7dc814d1eae03ac76b803501ca3c549458fb3025247ea945c05d071635b46b5819b0b92078c0f082db05aa0b4c7ec92050ff621ec3f792151fae110415c8fd5060e098c1c08334a4570174108838b0116003c013803f007a3ee47ab8ed701ee039478a91fb1f6617240f185f705b616347ec922f240903d62e0805f03260e2c0728f15011a09549458141028a03d42498007074e48ac3b4528b8b82064c16182dd039e3f643df922b247147ee2e0805f03260e2c12a91fb0ed21d943ef883110021ef41d3813b039d4a261c587b710f61fbc92c80351f714a1e2b8864ca50b142c28284baa5070ca4134528181ca3c5291ec7ff247a1aba93cc48524f149fe1588306a4fb12dc927527b85720c1a93bc2dd060949be15882ab066947de2e3839107de47da935c4770a2949762be857f004949261c582c9240a492c914d2290ffd45c61c587b710f61fbc1cd45fd872217141f7917085cb3f442fe926505ca49ac17281e70b1a45de2e485f285cb499417246a78d66162a2b1c05324710b962b2855f24ee158c17292770ac6171c93742e59f66014492e42e185c20b9419a45638aca157c7e080530ac617242e18fb31faa494403f877f10621ef490b45639f821a9c029927724a201fc2b192491f65158e7ec80530ac6494403f87810fbe200490291771ee1495e2ac87588d4f1a9c7e052498aca157c3bf88310f7a072c12792568d4f014c928807f0f021dfc3ef883110021ef43538fb3249219cc93ccfd70b363ee293bcfd30b2e3ee291bc07f029e054401392071ee23d5c0b782b90c6517f67e892370bf949d643d88430ad949c62de838b240a12843ff86b1247b20c443547f58336078a3b3c7670fe9219643c8864a46f49ac91b923d248248de7e081e7246e49ae0f78fb2a46f014c1c5819b0b9245dc0f18f7105b63f6490287fb10f61fbc91b523f829e3f3a91bc38b24a249622fecfd1247e17f493285c7246e3f649378fb3032601442df925da4a61dfc41887bd0396093c2e3925784ae19047ea52458c0618b291bd26b0b8e1a9e0cd82070cd70b6c0f145fd9fa249c47d985fd24ba48dc92246418c0619322fecfc124a217040c98053071601fc3bd87810efe21ec3ef8831108620043de83a72496072c127866b1fb21a9c2b685fd0c82495a335c5c10326072c127838b0cd549ce24982c3028d49c67e885c924e21c448bb923b1f9d49c67e885c9247e49be2d0926c8cd7171492485810cd615b4320864d1fa949b610385f2a4cf12dc8b2523f9fa248fc933926b9f660144929877b10f61fbc7dc9269871200bc1cd5267a48248f67e785c7247949963868fdaa4c71e543d0486790ce1fba930c02f2429497e0c985bf05920732920c5c707220fbc1da523f9fa63f447e09241247d492e0c985c10399130e2618fd4a483014c928807f0f021f7c400838b24823ecc9258fd9240a496c7b8525d8e163f6a92dc5c922ed49661cd8fb8a497014c928807f0f021f7c9208fb310021be416d85c91fb6492c92c85b91faa1ccc87c525987160e9c24986d30e6619647ea524180a6494403f92411fb217040c9838b0ef61e043bf887b0fbe20c442188010f7a0e9c0e681cb0d4e093c2b685fd0bfe495e7ea92558b861932920c5c10326014c37c92530efe490441882c30f7a0732929c07f24a300bc7dc52418b8a4902927c2dd0289493612a81caa4970e2c36a91d909263f542dc83a6a4930e2c0c985c1039a0e9c16184930da948fe7e7923b1f9e)) (q (ReplayFast.packedGroup 6 0x130e91081e30db603d425b82dd0da61974261522181ea3f048df8f7124423d5c0a68fcf2462495a910cfc101ea46fc7b892211f6648c67e080f503e2492493b8fd8a443078c36d83b9040a4a5c9108fd8a2cf16cc927916723c1078e07a8fc1237e0ee490481e3032603d47e085b303e2478442588790f6a072c12a92808ff3064c2d9838b23c2212c43c87b50ff248c40e650d386e6434a0f1c0f51f82078c8dfc3c11f711e6e3cd8315107a1f720f1c3b91f6603d47e085b303c63d5c94b929f1fb21ffc418886b24763f3c24b91bf07724a5c7ec820500ca066c07a8fdb0e063f5c33686af0cba0b0c9218fd4a37f0ee410280f51ada35ac8df8fdaa4770ee410280f51ada35ac7ed870f237f0b949528265840a01940cd91bf0b9e098c132923a85cb0e0c93f41e387723ecc032819b01ea081492b8fcf05ca078c2e792a4a4af3ecc7ed870f07720814032819b01ea35b46b5865d1faa46fc2e7826304ca078c16983350706495a94fc3b9252e3f6407a8fc10b660e2c1d3920509264a7a904d20901e94a5e03282050cd549de07a865d1faa172c91f52738fbe1efa933c3b901ea018c2428fd70dba3f6416e9266a49f064c1c587b50ff2073493983a6a487173c0f1523b83c648de1698334a44f489c07a46ab81ca0ee2173c5cb05cd0b9616c82e48ac31584355520b8a6a45ea8b8c03922e146ee8dd85e2a3f7066c16d85d303bd19ae0cd866aa3cf17448f3439b871216441cd516f871647ea73ac19304be072a436c389073512b60c981cc85cf1ccc36741e580de066c17381e4877339d407a81fb095a0f8c1dc849324163f0491b927724763ecc0a78f7100e212e47ec86e102a23d5c43682c3226d21b62da8193039a1efc3ef885110da45ba91dc77f247548de73a84ad0772124c9058fc101ea175c1098073029e3dc416c9242a46703d436d86e31fae3f6c3399227a3b24a92905c0f507c607ec1c585b300a60e9c3ff87f9106221e44278779222648dc7eb512382de0492889c58f0dc647821dcc0f51cea12b40fd920b224649dc0a78f7100e21dfc7d985b507721efc3ef885102a23d5c8b282dd1fb21b8486bd1951f711dfe0cd9112877303d42da839103f61dfc86b83b8a247482c1c880f50bae084c0399122a41703d473a84ad098e175c7e084052416084c07a81fb07c62bec24b8fd90932493c7b852178a4a1572905d233029e3dc403782d922c947ee24c83a6895b3f3c91384aca1af17542e68fb31faa3f460c99216895b39d407a84ad07b63ee23bfc0f500e601b47d992791e2912b686b8fcf1cea1dfc7ab84ad096a47ea256ce751f9e12b486b877f1eae49dc01580f503f6052c7b8922324163f647e8807ea4ef0144953819b1f653f463bd8fd10f01482e03885d124ee0b741c08303028e47bc08182c09fa321ec3ef87ef10a23f423bfd0d71f9e12b473a80f503f61dfc25984b51fb23dc42d8804f24422bfc94b920aa44303d436e8fd71fb60ae41c283068eff3f3c86b84ad1cea03d40fd877f1ee201c407e814705860b6416e8fb31fb2064c2da8051039a1edc3df887b0fbe1fbc4288fd115fe121436e8fd69fa303d40fd8fd11f72105c1c4859124411dfe07a804f24a63ecc3bf92518b9a4a923bfc0f503f649443bf807ea52f4a5c7dc477f81ea16d43bf88310f7a486c95452a780a2013c7d98f7122270b6488952798b6a493290dc06d2251435e7e78e7501ea07ec7e083cf24361bf43848fd91fae4a9c42788310efe435c36d9278a553493478a527980a603d41e781fb24f23ee494b91e0a54f163c36e91e0a54b19747ea521b9f8239d4029921a8cd7174c335529f89623dc291fc0f50cc619747e98fdb1faa481e30187330c9145a63028514895b489c25650d7a53e3d5a256c0f50bae084c91f8f7100de12b41c885d522d112b607a85d7247e3dc41098e751f8212b426e84b185b20512256c05301ea0f3c2d9838b05b201bc0cd814509260e9c3fc88790ef24a7c7ab80fd0962014c6b68d6b090612b486d90d7004e481c04b8024a53f014c07a83cf03f600ac03f523f81ea175c109923f00e617548a9925309c23f6c94dc3850eb14a5e01780f503f64a4e427925990621dfc03f525380e6449291fce75009e486e07a85d70802488c92880f51f8216cc1c583cf09260e9c3fc88790ef207ec03f50d781ea16cc1c583cf2446124c92c83a69fa303d42d8920b0dba198c32e8fd71fa63f54421c5a70f77180c31440f5a4a603d41dd8fd10b8e0e4486b8fd110861c1c7eb86fb1fb219b494985bf0e223f3c36d819324a603d41dd805b09360b24357886910ae1eec0e681e7029a3d5c90d8e7500ce1f5a90dcfd12436210e7e892530b8e0e4407a83bb10864a6c73a4843a52607bc7e892530b8e0e4407a83bb21ae210c94982c9247e3f6294ac7bf0ada1f7c42451f780e247da421c0f51fa24a7c7dc83890b423f4c2d18fd70b1a4a4c028819324a6171c1dd929500da3c5412a81c90f6e1efc43d87df108621b494b8fd90b7e19b42b685ff1faa0ec424986b10e5643da951c47f0a294a5e7dc80f507b24a5c7e752a18b8e4a661c89298a1af435c7b8529f81ea0eec7e892530b8e17c291fd297247d4a761c8807109720eda94bcfd124a6171c1c8929701e94a4e7e892530b8e0e4407a83bb25263eca94dc0670769) (q (ReplayFast.packedGroup 6 0x7840de90d30375499e1918248a4cb019c932525b808206da92bc6672105494601d886c886b16d40f981ca86ff1d643a7837f0e8910be21784fd08693f5e3998fd6872f00e41cb524f84ce173c89d4fcf84ce3f3a926c483254545be02e916ea49719b490a86af105a1fca78fc53f1e3b1f6c41a4f1b844e162a78cc5790c511ff63fe80011e3e199c332865f1e323c6c791924b1e393f6e2e58fda8ffb000421c87fca3e31a3c243511982521d7a7e0c597011a00d411b8ecb815a44648d547fd80021ff478f8ecb23e23f043328fc71f9a492e386922c9d970fcc03386671d95492629c818ca46b43dc8d8522d8b86488e2d085f2a3df0dd419a518b85721c0c183518380c647728abc5cd22513f8e15c84869e4320543c94f1f81121ff2789c52509113c4633986ed05cd3c0e293842a9d9710ec89485cd1fc51ff6000918b22ae1ff40328fb323de3c0c789805d040a022c013803d007e3c44765841d24463c642e4918323fe3c7c94b859b1e420e749168846a447017491184a10cd63c828c1c5c9041247f424650c7a22a0e727e9d11507353c5e08d81069e1f00d486347fda2ae462c000918323da47bc7818f0f1e263f4c2e1821123fa3c7c3fe92331e2d1ff62e0805b09320e9c3fe882d0bf21b6c37d8f21059248d28f7c0010872460c8f682111f9a1c342fc5183800247bc8c1524382660e9a8f7d1ef000210e47e0523f825e2bea91dc255039548ce38885f8a463171437d85f6a45f0a4c08352278abe46aa911c0350b66431c910d22d074d484e295920989124816285842ca3e310ec21c8fc8a3df019c8aa51ed80ce22328ebc411013135a66b38d690a29475619482e8a3a71d943de51bfa22a0e5a8ddc41d2355462e8c5800d236f018c0a1519b8b4217d28c8c10b0ebd462e031918b0422022a8c5c06322aa00047e084392307199c78c5179909a45d688a886ca2af115c000513fa17a05fa890c05704aa16d40e55113831613b2881d2291dad435e38584eca1ab16842f850c7883a466a854c5eb0df21c1433c858a815f02bc0124fdba1f21b3a7ecd0f723393f5e87c82e69fab170c8a14fd3887210dc78e4fcf8b9e07827e0c6671f893ee616181449f6717541db488d8b8e0eda440c5bf236d21ee2e991d690f301848a9487580ba49c2434c19b227d217639090a890af0f2c8894855809a49e2429c0512499212602f9248908f0e2c902484581fe474a41ec19122e920ee38b918a8e531c5c39441a9832206a20d3c191034d0e5e1c48396873b0e241ce41cf8326073a0e4c19303910e9e1c583a68397064c0e5472f8e321cba418c71721a920be38b91028e4b1c5c39247278e2e1c9a398c7190e611fae1eb8fd28f831fac3e047a98fd61ea23cec7eb0f391e463f587908fbb20f43ee480d907a20ea3efc83d10191da63ef87688f031f7c3c0476590621d923ffc8310ffd20ae42e882a81272174049480b90ba202a402c85d10091f3643a87cc8fb722043ed476391021d8a404c881101118064468600902b223440a47cf911a1f3a3ecc8570fb120b642b88688f0f21ec3c3475b90f21d6a300c8530c0120ae42a86008adb21242b64829908e15b2413c8450ad913de41784f6902f20ac27b4815904e13da3eec82d09ed1f6e41484f688e3205c23847d9902a11c218ac7dd06291e0e3ed83148ec71f6418a40938f06024a003c763000d1d6e3ad80068ecb1d9400347698ed2001a7b8c5810c553c562e683b09daf017c9254563879a158a6b6c39123d935ae38f91d4834b16640d248438726460a1d9c07107651fbe03891568f7f17248bc410782be041a33cc71f0cf11cf638e873c8e831c743a047438e3a1d0a0f0c19b03c1077e0cd81de882b0e4c20a417982ba05e20dfc199037d06f60cc81bc837306640dc41bb833206ea0eec19b03b91836390860c876f0e441db4299833e0a620dbc199036d1ed61a590c68d57174494e43b980de496a1dac3752321078e0399120800300047e081e300b21aaa15ec0250afa0782126c473097500061dc87bf00021b6c4218fcf07e235aa000c3b90f7e214400040f5857a484a000cfb301ea07c407a83b9076a3ee41f88fcf07763ecc2da8193232a2134425887b10f21fbc3da824d000200d40e58ed704aa037c78a43b587220ee43df80631ada0ed2355c6ab1e2935ae25a922290a308143bf48438f7e03d437086e31fb23f5c25c85d105ba47ba126c39b01e907362da819323760732123c247063609323dfc3b91ee21efc02a92808f7f35ac7b880f51f66064c02d88431f9e07c47ea91f10f7e1f7c42880f503e2078c2da8fb9232a1b847ec8d6d247d3f5607a805b03e2210c7e785b503260b0c1648fd90d563c5412a81cb0f7e1f7c42880f52466435a7abc5d122a535b692880f49087016c4214d6b81ea0ee410288431f9e3dc46b68d6b029a3d5c01f865d1fb63f541c2826505620b940b881250e0606340808553090d46ce03391529fa700e41cd48438772078c07a92a507e2130e03383998b9a454a0f1c0f51f8246fc91081e30db603d41cc8fcf0dc21b8c7ec8fd71fb60b743399226873348840f192671eae482407a8fc10b660e2c2618fd90dba3f5c7dc8039245e3ecc0f8865d23663f5443c87ed0732198c20b88431fa548be91081e324ce3d5c7dc803924123f041c5922f253d) (ReplayFast.packedGroup 6 0x544848923d896a4b023fccecb1d8648f47b7802b0ff242642d2909f01a61f5480d8051255e410c96d9313213d48f63fc931521311fe684f80d30faa406c2e08f491d963b0c02892af0ff24a8c15a8fad1ede48f47658ec30056427c06987d5203601449579171a4b21ef23fcd09f01a61f5480d85c11d963b0c02892af0ff23eb493f8f6f02a2424497490a30e120c0c1619043095a16448b852e99f5a427c06987d5203617047658ec300a24abc2c792e9037a47d482182c322e212b2974c58f1d963b0c2e08051255e427c2b78571208645c4966d1cf039549fe7a4819901a6011c07e930d037a06dc2ba802523a2025412447f99d963b0c84f80d30faa406c02892af02963dbc02387f89e933b2c761909f01a61f5480d8051255e0024036806920d23eb47a49099079e4a8c3fcc1bd0b1a1fe436d8307070a42927e7c02f07353d2606980691f5a00242d292a303791f560358fce81a73b2c761927f2036034c7a481eb0faa011c7f44f49a1063b2c7618f49009a410c017807f0ef2194493f901b2476420c7658ec31e920134821802f00fe1dec88a855f10d94b1604681c9026a1d7a841d0431d963b0c1e1906907b2424484f83db2132170c1dd83d521060ec425787110be2155c2b890f70c9a0ddc94d8740a5771de432888548fab034c93f901b1d963b0c0f581f31fd24ba484c425d80560f6443640d381a63dba07cd0911d96054476140d39d963b0c9668ecb1d86052c7a492bb21323b2c761802b009a49fc80d81f3258a01fc3bc8651086a064c2da84c7095a09740699069213e17347d68071096a44a2069c02b009a01fc3bc91a70ef60e2c1d380d30ebe03dc07d80f9059a1f5425352c59d963b0c84f83e1079e420c83485cd0fde4b0295dcecb1d8600ac93f901b1e9201349828fe903d64b1483485c124761ef490192bb00fd4c1610685a5213e170c7658ec3005649fc80d8f49009a07bc962815120d242442e0871110a617dc976c7bd0776496293fcecb1d864c1484c83b91f5a49fc98290991d963b0c98a8fe903ea4bb48215315808e4ba2976d3052132081c9758ecb1d863d2402692ed0f62480c03f83bb07b217e43889090a5db427c9829099262a428c2ce92eb1d963b0c7a4804d256a3bfc97692d8a62f167c92853158b46081c989c70723614c4610181bca61f01bc16c87f4a61b011c15d81b706aa18ca985c0470b560afc0de53059d963b0c821802f213e173c982906900e64a642c88f49009a07ec96c53099036128a982d0431d963b0c1e781fb1e92013498253078b264ad2982c02f2607164496c5175a2ea1dea980c09710854bfe36d8306a5fb00a497dc04d00fd4be60ff877ea5ef12bc2558514a5e7105c8d552d1a55e3b2c03f8ec2a13f427c968865d21314bbe15a8124a5a3427c968906925de10dc0749082a5e310944058816a5a33b2c76192d12503013c02892811f594b4696892ef2592420c7658ec325e64bc497ac02f20854bce7658ec307aa410a978d09f25de4b24841806d255e3b2c761807f0ef61de488a86511fa2406c97992f11dfd4bce97980471fd246ec82152f39c6e38cc82191bb1fd249de10192769fa316ec7e852f181c24bbe84f8ecb1d863d24977865125ca406c21d8441210641a4039915aa5df4bac7658ec3009a4abc84f87790f5601fc9778f6f258a110483452efa5da3bfc1dd8ecb1d86410c1e183d920d2424424290a30b364ad48ac8fe900124ba2976d0431d963b0c1ea80ef21054bae7658ec3004e00b40158fe91ede4ba610685a525cf0ad40de52e58b76214a971c5a30dfe17c2970c07122b14b7e20b92dd8b3e46aa964c5c725914b3e2dd8029259d46ee2cf91ba8c1b103c30652dba146166c96cc86d25af1fdc3c0807ea5ab0eec93c52d380da4562968d2c51edd4b3e12f92bf80fe47040e552afa55e4afc84c8ecb1d8607bc0fa901b1fd20ee4023927f1f594b360a89090a5971c441fa85f8a5930fac6b652c78b8e1c441f785f6a58b3b2c761814b02a23eb48fb9090a5871c442f952c182963eb2951cecb25463b0a95fcecb03f63b0a95ec5d503c14abe7658ec3255e07d47f452bb8786410a957cecb1d864abc0f7901aa55f079c7658ec303f642642d283b9037a3eb4951c2b524ff052c7b74ecb81d63b2c0f38205203649fc7d6805b042242642da820b1fd23bfc0198233107a1eac328923b25753b2e9518eff24fe3eb48218389006a107476580e51e92023402a92bd00ce4aba95ed27f1f5a3bfc3eb808b1ede010407b8fe9032208cc952c75b253b1e140564ecb9d960fec952527f9d964a741fb83fb24fd4a7677f92bd208648040208fe9048e4a7411992a3089a10742178ac6a57b079c1058211040a3fa484c901b0b264ad43d5865122424aee7a480e724ad4ad6019823323454a9e2d581bc9d974a9c76583ed256a49fa959c56f22a53b2e953806725663b2c7f492b98082022a95bc35121d14ad693292a6a5673b2c1058fe8a563019404552af887241a2956c20f0082019493b52ab8b8617d2954c5a503754a9e951906901ca10e47a452a58cce4262765d0430076167c84880e501e203ac7a490831dfe0f44119841d011a3b2a951c0f121054a7e02f85c11fa14a760fb81e921324a061dc901aa4ff495c84c52798b3e468c885886ca4ef17242d292718fea)))) (q (q (ReplayFast.packedGroup 6 0x365c1c88dd900be17046dc80350aea05840dd81bf03ce4e4c70b820f197e0f0c03f8779273b19449cdd23b2733072c9238d1ca727079c6cb83911bb236e401a83c10b224e4c9cc915f10d94e663de91210cce34740738df4a72736e41c88dd90782079c6cb805f006a32fc15b807f1c5e1dec88a9214a717144c0af850102c2066c012857508664e4c6779399271635d29cccdb9006a15d42e78233123a10746fa93971c2e4e440f381f50bea0fe465f53919b72167c1198035072237644728209197e0f0c9c85397872237646dc83c103ee20f448c88e50f6202249018cbf00a601fa9c9c5010a2610cc9c9938ca72b198c67553938a02144c2198235123a186c498539180a642629c6c575271a08dc48e84211aca06ec101938f8cc636d29c6ccd9271707fc0dd490f82be0584487890d00494e2611a8cd8a70f04bc0be5385856e06e29c1c0a702d54e061ca839109794dfe2288519014e05ac765936ca6fb169c243537b8a36438439346098e42182428a5379833a066c13453778a3a406a9bac7190a3a1f6a9b9c47309894dc623984dd09114d5615f9354a6df0e4c215536d8a324cba9b5cf6f22fe14fa9b4c40707fe171c8945367a22214fa9b2d1110a814d8e8998542a6c3142c28284bea6bf06049aed1330a7d4d6e8168ea9078641229a9c71726a54d664459326a6af0c6c18b81d325014d562d581bea1470ddc138c6b90a6a1d02136c271064609b241dc519214620ea9a9d3230e4d4d462998747269f0ddc3a1534d8b5606ea9a5c5d303bd4d2628d882ea68f11ec083534589f612fa9a1c63b26830dac398533f8b5206ea99ec51f0e4d4cee15c8692a29303348a4533980de077299bc5a903711f463b187d105954cd60e8826a854b0a2c15253338c46147c39453318a3e20ea997c40b08494cb63b288288e5f0d7c397532b8c361c9a992c0bb26494ca610f837704dd4c9e1b5927ea64b02c401253238fba221a990c48b2633142c21853138c36102c39387df8fbe108a97ac40b08454bae3e987a2a5d3173c0ef52d180d609ba957c1d72503036c134527f8c721cc292cc69d0e5d060e06b8182a4af090c91ec5a9037947b623984bca14b102c22350a3910e203429d509f84164ae2841d145088d41a626585429027204c221501b822205a27f4c2c1065209127d6c36f04dd11f623e85149ef71aa43974f6f86ca1a7c3974eff8b92077a765c80b0f31208641088928fbf1f7c4434ec38b5606e2741c8831cd71dbc3754e69882a145271bc8851016109271ac243044618a23fcc047036d1e0e0e88268881b0bc417985f8870716940dc42c780e24552162c2c5058e017c02e8e68858f0b14741805b1cd50b16027805100a63dea118c59f256904e62d280f9808206ea069c3f323d902562d192588127427c06987f901f23dbc7a4906901261704103901a812748f48418e37214a427c0698f6f1e9241a41c180f90ff24abc0668ecb1d8638d404a8fad2132081c80d807f03220e2c3bd877922ba19448d391a31dae0e9c118822b058e0b1409c87830ebe10340494095a13e034c7b78f4920d23fa43bc8651214601a491e90831c6e42941c192af1d963b0c84c8eff012a03727f4d083214a3fa291ed27f1c6f03e471b87f8a14b4bac07c50a387064abc069909f049e099c80d90438b82072a7f4c38325a13dbe7658ec3255e0e0c1dd9043005e3dbc7f4859f2132428c77f5099a37a4ad27b7c0f9041a1fe271bc20d1fd10e0e07c8ecb25023b0a07ccecb1d86495c7f480f9009e01440298fad20364be483440f9a5ea41a41c18f6f213e1734069806d1d963b0c894923d070603e47b74383a5ea41a484f85cd01a601b494c8ecb1d860e0c71b8eff0052426490192d0a1334264821859125ea41a41c1909f0b9a034c036929924ae3fa43fc92af109e4c4a71bd04324ae3fa402381990722034c0368095004a03f47d6909f2132173494c8ecb1d8600bc2c892e92406213c98c43838db64bd4834909f0b9a034c0369299255e3b2c76183832406410c305c02f00fd0e0e84c87f924ae3fa40ff901b0b6a0ad497a9069255e3b2c76187bd086a12b412782c30602427c2e68e371c66193c32690a50e7216043058383066a4c7e07f8298a633495c7f49099213e1734069806d25321fe495793138bc616d498952f59d963b0c97a8ecb1d8642641e785b325a21de432891a726320e9a98ec06b249d4c6e0348142a633124c92b8fe90ff24c647d681ff255e406c7dccfb91dad4c663fc92af02663b5c989c1ff20354b060998ed6a4af4264960906924ae3bfc7658ec3255e014c1e7930d805a46f49835257a132034c0719256a583034c96080e11dfd4c1613380dca5d34abc7658ec325b7013c03f52c1a132427c2e680d300da4a647658ec3005a06843fc92af260e084c3d8924f24060b6403f804f1f594a8e028807e8ff3420c7658ec3213e034c3ea901b00a24abc3fc8fe9005a01fc3bd915d21463bfc95a927f8b3e410a92cc5c30dfe17ca851c0e101a5424629987409e9301b41cc47f9a13e3b2c7618f490ff20eec1cc9069079e42642e185a50be91fe67a4909f0ff241a42e683992252137492c8f6f2616428c7658ec3213e034c3ea901b262a42642c785b5255e424437185e3109a44549309042a4b33d243fc9069213e17348948ecb1d86) (q (ReplayFast.packedGroup 6 0x165c21085e1278e199469a53c788421404289843307ee0e645a68d31078234e42e18cf725ad1786042808727662d34020803f25ae05745238027158e0444594839d0d1e1fdc5ac876b0bc206a46b853b3807e4b5c2e193b2a77b325c01f866319d6170c96b939507f64ece10891fea72b1404287848899ef168c38285f08007000c9ca800319ee338c8ad8003276533de00181b1014a4f4c669866319d6170c9e38cf70786338267bc0270cc633ac029807f0ef61de488a915d0ca24ef467b820319ba170491d53bd99b216649e74cf7804e011c6708cd70b2e46ac12e9215274a33a49de8cf6a78f33ac18e832f0492079c0f781f519ba33649e387f4a7a7009c0748ce707924e3a9e7d389234633629c7c05302c203741338cdd03de10c62e093ac800706c40528027000610c49c78053279e198c68c93b104ce364c0f785c1275a4f461e18db4a79f198c6da83c31f814e3e9c786631ba94e3e2e6915307764e3c07493cea71f3f049c753cf8cc63462218c431000601dc0d880a5004e058407986651be237340fd8f49077603741338d8b275301442da93ac9af70eec1f08f491ba910c628985010862000c11b8077063a0cbc124839f275235ec1e4840116994ea620f8d7b8cc637c2001c1b1014a009c6bd859903ea4f3c001805321320f0c3d7c3c91b59000e03b802700060eec0798f492751000e0fa8599256a1ebc3c482372132000c9d280aca79f35ec0fa8599256a1ec490181b1014a009c0b0915b279e426497e805300a2343c9828d86a79f0eec9d483c3079a36c42808513086637242aa8468a75307d42cc92b50f62457c01393a8a7971c2c6f453a9a75236a29d1cdd107b236a26bdc1b1014a4e8c9e5820d1af54f360ae8111148d4b5e280850f091d35ee11b8027063a0cbc1248d6100a24b5c6bd93cd00ee144c280843316b635fc3868b590d0201240918b28a5af079c2d18707279a170c2f88d650776165c96b91aaa79b10846b253cba74608dc03b831d065e09249e5939f0a261404566861b08662b1a9e5c0a5063a0cbc12485010a1e011c2d29385091d4f260b09304a747081c0d885c3063a0cbc12487f527464f1e2d28383276f0bbc2f94fc188423f029d1c7d500ee0ee46a180f32596053c6b7485d8656143c33593c6836302940078011063a0cbc12485130a120c94280832b0a1e21740d8826b2746079c9db81f503f619646bc8e1b0b4a1724335858b278f4e1433c53b7865e0c940d8826f0cb24eda9e2c0e504dd4ede0728cc2a7470cbc052831d04924e8c32c93b68f8b45743e253bb995601046b253b78a2614046798cc3046e10cc9db8dbca7470cbc19281b104de029401393bb2746166433186590cca386c6798df925923774029909927870f0c6de53bb865e0c940d8826b063a09242898501086619649dd53c19a5a052c6a393bf85b247d29dec3f523fd4eee6798dbd046e10840ff8ac6a74719646bc41b1814a0c741978249036219649d153b78842021456353a3a712144c2808cf31af24edc2198dbd08422b1c0fb81e927454ede2cc8cf303ce06943d8915f276d4ee606e9160a76f33cc0138dbd275310841ce41b1814a0c7419782490a2605742808041008e10cc32c8dbd19e6330c69f8421046e291c9d481b102222ca29d4cac703de07ec9d1cd9b1c364e362e481e0a717457c1ce40a5863a0cbc124815f02c24e2c0528199274200949c693a3046e196467953a38a02144c219832f02ba0c946778e2b274609ac6cb8257127e029c45353a384064e4632e8e16a71b0c7419782490a02144c219938b064a246c9c68cef1c5636e420e8df52722243c9cbc0e904dd4e4612c80e91a394e3618e832f04921404289816102be02942198199004a06849c58325271a09ac9d140a5a7160c74197824902be0c940b093b92712246c9db826f04d6066c01293a9271205744518cef1aea36e4052841d272e37d470b80e7272207d465f53b7a712057c0b0890f276e4e8c7158d7504ae00cc6cb819b004a15f49cb81e11c2e079c9c853a3921e058406e815f02c24ed40cd93a300494ede487816119e6096406e8cd2a7134edc9c48ceea773144c2808432a76f08cc11b8d74a76b4ed412c82551b354ed628985090a02143c683825722c14ec60b080dca757360c12a8d0aa743057c0b093aaa72707a4000538ba7260c7419782492716057c0b093a1046a08dc66c8199004a15d40dd81e727624ece3328ce6a76308dc1c88ce319c233749d8805f0b82039c64b802f07864eb29d8c5830afa4ebe197832523414eb60b080dd049e4afa9d5c1bb033215d401253a1863a0cbc124938b2726140428984332742246c9d4c0e927494e9e1ae837a9237057c0b0891b123a00929d2d3a5083e106c67053a599ce10846d653a1865e057c192816104d2243c9d180252742246a9d1c91d2743035c685842119a54e7e9cf81e903ea329a9cfcd6103de32929ced39d03ee07c46b0539d9ae207a46c9539b865e0c9432680e904d14e4e18e832f04924e2c0af8161272600946dc831d065e09246cb81991aea07a4677823311c615fc2898501046210cc3d5891b0ca210746fa939b1bb2454c8ad808904254e6e0b085c100be4e6a9c9c31d065e09249c58d9719de05841c88db91bb200d42e0805f272635d4119859f03d2468c9ce87aaa727) (ReplayFast.packedGroup 6 0x374499d83989faf36c49cc8da88e03000c3018de10ac24fbc92793f5005216a40fd85b300a601fc3bd87790efa480c3c391a70f8e213c982849327ee36c47eb858f1b8237240b085550e0218ac31487590452105c1bc93cf050e491c6854fd78b66057c2f186db1b923f5c6e288470286351a9fbcde10ac24fbc9fa81fb00524fda9facce919c21974679802f27324fd4671524fa7de37842b0865d249e33a466c8cf3005a4e646718ce127eb014c0fd9302a49f19749f78de103f6158401493f5249e014c986807f0ef644549fec39b1ac94fd60fd85130a12140428793f5273235e4986804d01d245829fad3f51add4fbe9f7866719cd4fde0299302a7df144c28093ef085a000c2d487bb27ed4fee12793b0a7ef199c32e8df8a7df37840fd856127ee493c9fd93070cba4fd43d892030cce4fbc6fc53fb8cce00029fccf4901e54fde01481fb02c216cc029930d000210dc21c8d791a0a4eb406e82671ac1493e0fd85130a1214042878d69261a1974028804d009e37746c38d0f1a960b6492753f583f64c3432e8051009a38346c793c91a2d4fce69693dda7ba052c6a353ef80524bf403f8051009e4f746a293c91a0537866f093ed8cba330a7e7c0e9196537860018ccf1956158465b8c970b5e180c0b09399195e16cc6f08ccb1f9e4fbc06e8c9900b24fb29f7d3ed00be0164653826719314fb60af8847074e32849f5c49302853f3e01a85910ff644548ae91ab10ca105c6528f118b5218a26f0c5cb240d356e3a0864890cb07dc98345af8cce32ca2b0c5af1956000c0fd8d5b19c2378432e86671b7a36b46e486031f9e1de48d388651e2236a42e69129240e19242498dc50e5616c42b093e09e2316cc2b18857260a37146e084931e214cee0cc815f0a02143c0b093e32547009402384889f9f4bf40748d0a9bc300a40fd884d109e4574901930700fe35940a7805300a2351c6d492f91b05356e26380030db61b8c37085010a1e37046f08dc48b5f131c00185af0db61b8c3708fcf03f6356a7e7c5010a1e331c6658de18b4e19cc99d84889ab7000c2d786e10dc61b6c263802f27d63f3c3f691a70cba4fbc9518d5b1bc213449824de1a7da37829f8d3f10b9e172c6d053f19c7e174c6cd4d5b9ab617342e88e3ea7df000c2d793eb0cba1b8436d84c70a02143c2d685b30b6a121c6ad93ed8a12143c6ee8de51bd2361c399867310f54fae017859122e94c1602983a68b5f4fac0fd93050ef6480c88a884f0b5e4652982d3eb03f616447e79115109a19748ca93e123c216b42da8d5b19c637746f28d8725fa0b6c98e8d0e9ab705846ad8da11c7e33ec98292fd1a45356e8be8d5b240e053c6ab4d5b829e356a9f5cc97006a4fac0f381f703e2329465393ed0fd6485464e930b198d4fb63358ccb0b62131c284850f0fda469c32e8cc30b9e4c3c65084bf22de44a465753eba7d616c42da8ccb194e19ac0ff8ca5260e1ec48af85aea7d700d42c891790bc516be2d885af0b5a16449348cc327d3332c9038ccea7cf180c8e153e581e20ff29f1c39108053f8e0af815d0a02143c7f18124a7c316c437085e2a7bf15e431653dd82be12d40a153db8366090a9ecc55927af0e140c653d58b4218a29e9c20d0be54f36216862ca78f1684315525d82be058492e53bd88c617d29dbc6ff090d4ece13580dca723131c244538b80fe46fc3bd50a98b420fd42f84e2f8c0617c485485f49c57057c0a1487f835221e69c587b0814b0eec9e6887f2355000e052831d065e09242898501000633bc2198db91c5e32fc020938910f2021c6ec8e2b1a3a039c6fa841d077a2d32715c0f11bb210e46fa4879800602947178cbf10f2021c1cc4879800638ac9c88003014a38bc65f80411aea36e46778879004e4a849d94879865e0c940f381e903ee365c70b85c903c20fcc43c826ea76708c43d8915f23764ea60788df49c5f000c18e832f049202946dc8cef004e4ecc6ba80471c5e385c0fd83db276e4ea432e8e2aa7534ec413393a91b2d4ede001831d065e09240528db9004e33bc9d98d75008e38bc70b83db03f6164468e917525f94e661f483989c5f36e49d98d75273238bc1dd83c322b237629ccc5a503ce07bc0dc8d970b924edc3fa4e2f9b724ecc6ba85a51a7a4ef43bd8779222a194490a8e2f278e4f4c6ec93991b2e080c9c2539982c217044299398a7a716942e393950e0a0fbc10685f6a78f014c028804f1bb2365c6aa85c704064c3a9dec151029601fc7058d5500a647dc6ec53b383ea08c43d89203277a385c9d98dd900a60f0c03f53bd83ea08c43d8920307b64bf403f865d1a3a014471593b104ce365a9d9c1f504621ec48af920325424bf48dd8d1d259237d29d2c1511c15000e05293a50006143c28081b1807e1222001c0a50362000c9de93b3084232aa9d9c0030362029418e832f04924ef49d293b3073232bc65b8237278e32aa9e7c08d01594f1e2898501077e10cc5a653b3877602940d88003277a4eec0748c991f8232aa9d2c31d065e092405281b100064e949d993bb8cca32ca9d9c003063a0cbc12480a503624e949de8237004e4ecc2cb842101d2326404680ad0f121fc41ce53b3863a0cbc12480a50362000c65593a5a77a144c2808433278e4eec0788237274a021456381f7010e4ecc6da53c78a02144c219803f046e))) (q (ReplayFast.packedGroup 6 0x24ec708877d1b2607bc0288fd10f6e1ef48ae920300fe0eec3808d191c5649740238db510ea35c23bec39102be05840cd85d5004a011c6da8d7103ea08c43d892030efa38ae94c92fc9c2315840248cbb12760cbc2b583251c221c041378e2b19d6346470d8d391b6a46e489e8d92a3730e24046804d0052064c9678fd107b21edc703875f076603dc6a84e2b83ce07bc95e8d929c2334e41f481511c0d24ee2b080491276375267dc15f02ba011c9774adfa77e354249dc561009215ac70d84410efb03a468c40498ad6000c197831d064a168402482431276325c6618adf19f632bc3be820304d611049d88c988efb330c2dc8cab006a0cbc19285f50be60fd42208cb719324ec413587f505861df437d8cca8efb17cc36d85f50776125c925877d198d2b7e92e81ad008e4e541fa93cb0bf124ee49d80e9065e15ac192826f0df2144c28485010a1e46e42d685c90b8e17149da91891c561d140f78e1115be18e48b051b981d20cbc2b5832504de05840af831d0092090c0cc80030b4214042878cfb1c56078495193b511d607bc8c4cd9b1b0e44be2208d069c570cbc18e8049041a090a713d189216133ee0cc815f02c20e441f58025035a17d249dc31d065e012471382428eaf09ac9d846f9805200bc67040498ad60cbc192939719f61d5c9d8856b08c61be449d93b5009124ee0f3939f0bf20be41c146f98b920b1610381e08093000c37c87570ad6118c232915b276238ac1628711127642a4024925c92771424388840d215213b489b85c526e50b1600185a102be05846a7893b126e2b5401282fd21f60b12715c15f0a1e05840cc8e271a9e24ec01280472255389e10692ca99f71d5c0ae8465031933a6897862a8f8f0fd4243477d8e0e49b23abc62f00050b1628785090976009c0af815d040e08349da818d02860de4162807f0ef61df48ae87c7050e33ec7138ce90eae338a713c2331af234149678d6099f733ec6e288751af9384602688530f7a480c8ad8d4f00fd1be62b58cc3065e0c9437c826b27623264220915b195d1be62b580030b42325c317862b0af21be423185f502c2057c00185a10c5616142c180250b02080c0248ccf0dfe048c3494de1a33202b237cc6f9040e4ef237cccab198e166c661832f064a329c13593b11932015c37c8ca7194a4e7c95a87e91fa11be610693bc8ad7000c301856b278e1be26a7d3a3079a0f0c6d848fb805a00a466c487583ea08c237cc0030ad615846758cbb1b6a00a437c88751ae208c42cf87b1240623ec84c92fd00a234649e48d9291f70eec1e183991ba921d665d85a91bc216a492286f910ea23ec02693c91a3123ee2d49245082e1be46da807f0ef644548d5859b1c3e23ec1cb8d3891f7011c9aa48759b26118c028839900fe37543bc80e90b82217632888531a311be630181e703de07d46c98d710336173c2d493a110ba00442c5456b80061584197831d0452090c2d48de111f61be4675856b1c0e21d40f381ef1b26173c987814f1aa121d611485a91bc215ac01488750b96481c71348759c0e16a43018e230eae37549fa83988eaf014c8dc85628ad700a46da93991baa014c2b585ad24ba173c0238d931a7207bc0a5807f1aa21de471591a709264c122b5d3991baa014c1c480290c061d5c7118d4f03ce07bc6c987d50fea4c3c68c82c31aa2023442387fb0c921cac09488750ad61d7a6a7c5bd00a6057c03f8779234e211c98293eb1aa11d5e9cc8dd50dfa38446a783791c4e1ccc2aa87569c23079c0f7866b1b25353e029802900fe19043be824f0f8e0a1a37cc8fb0ac2000c18e832f048616a46f085c3276e353c9cd86f92151353e8ad85c3000616a43018509064a4fe43a08d4f0e1642a26a7c5c319d23744708802900a616f4a00807f0ef219448d38847239e353c0e583b91b1d50060f393ff8e1a17ca9fcc5c30c914ede2e180030c060c7419782430a120c94263939b27f2356c28784c70a024eda9fcc5c30b52180c2f893f588c618a29cdc5c300060c7419782430b524fd42f982030c06170c9cd53f58a02143c3778486a7db1acc32448fb8ac2000c18e832f048605840af81990a02143c65d93ed2546456c00893ed196e32bc2e185a90a12143c10685f3037a1bec66584bb092e23ec14282f9134d4fb62e193cb215137861dd83991bc232bc6558cbb077e170c2f88cb727971c2c6674de1877637841e183d91baa37442e193cb0be137861dd8da91b6a0f342e185f11b621c2c6e445618ac237849f683bb07324fbc1f183db079e3f5a9f7ccaf078232aa9f6cde10ac20eec9f68cb3078e4fe465753ed8ac237841dd83e1079e4fe46e6514fa29e0f6c1f08daca29f32cc1e98caa9bc315849f683db14b319746de4701865e0c940b080dd229e35b22b0c5611bc207ec9f793f500521c0452c92472677014c03f877b222a19741cd8dbc94b31c042b093ef26760e44226832f02ba1424192816107d2479c8a987450baa09ac06e93b50aae2e9c5d08a590e3218e41b5851d23014cee32e8e0ca49f01340278d170fde340a923c65d1bb91c062b093ef249e1c047eb8de127ea00a400185a903f6491c9cc933b0b5a173c6c38051275a01fc95d8d0ea677164430180290c9a4cec3bd911523564fde20b8628a67700a497e807f1a1e01441338d86a48f158492787010bae) (q (ReplayFast.packedGroup 6 0x346412a8d92921b358412a8d048e03180c92a4431a3760c941978269063a35f4121815d0862243445280a7234a24f2218c39723760c941978269121e0c746be82430092144c0af850102c210b438084310776009448d939d254608cc6b283d31ae14a8e0428abc9237144c28485010a1e246c8ac92ce8e030e5c8dd8325065e09a4487831d1afa090c024851302be1424280850f02c210b4218802525464e7438083f3259f4b3c6c34701a73a144c28485010a1e456438092cf83d235a2951c087010a2b528ddc325065e09a44878d7d072e01246718cdd19a633640f482550722057c0b0891b24ba00948a9808911d1246e2898501085a021c0428ad5089e2b5a487c39711ca246c4874ae1810a009248dc32f11ca144c18e8d7d04860e5c0248501237610b4570841d12364a8c11980871699246e48d8233254710e468251bb877a2b823abc32f064a1d5a71dc2331ac935f61cb80490006144c197815f064a14040b08199008210b492e802508622394134890f1afa19049da4d7d927e1074570c4391a15243e21c8cd291cb03940244431872201246718da9083a03941c88d87065e0c941348d0f04aa24fa1cbc04902be05841cb8dcd072210c40cc8041004910c66c58ce700920cbc18e83250486000411981e901ca09a46898255157a021448743979b160124280850f072e10c40f881e91be20004446d3150ec2123a218cce7009210c4001456182be058447188e5004910c62e0805f02c20374689923b0f6e11048ae8df90c0619342e1925d1be201049838000872f0cbc19280e504d10126197832502c201242188d7d00922b84659839719ce1584446832f063a46ec1218207000208cc6e68e3b0a12143c1dc866b098a35346ff84a1159146ee0248561072e22345708cb31b9a1be471d8053040636b41e1807f0ef2469c1dc866b1a9a211c6ff4e3b83ea000498a83b91a6a052c6a6443180922b8465980030ac20e5c44685a10862079c0f781f51b1638ec0004431a376000c301856100920e5c44685c30c9a2b846598dcd00a61be41978325254609a42188d8aa547000c301856100920e5c44685c30c9a099c07951bb80920e5c5708dcd19660f0c6d64ae188a62b826adcd5b19c52b86001856100920e5c44685130a022b8421691bb254316843dd51bf886e330a6bed3b301e534c62d090fe95c30e5c57083c907aa36a2570c39715c234c46714d5b886e33ca698c6f90cbe33cc21c938f19a52b862b08049072e22340018513065e0c74280802915c2068449d8243085a36a49468bdd886e36f2570c0490ac20e5c44680030a260cbc18e85090a02143c57082431ad210dc6bc91a525192b866be80490ac20e5c44685130a0210b46ad820d02c2057c0cc815d17ba2b1c51888f9004a011c0d98d3102222b825eec1ef17ba361a6adc0490ac20e5c4468003041a46fc2848325086e10e495086030b8648b438686fb1ab54a86289832f0a120c94280850f02c209ac9dc51bf8b4238ee2e487bf0be61c441ff4d7d805201240018561072e22342d085130a0208a411991bf0ef61de488a91a71afa10b4946820d0cbe36f490a93851c7535f628985090a02143c6b480532542081c1dc866b1a86211c6be52a180a64e7c6b084390b824eb468251bf809215841cb888d237e014c028804f1b0e0ee46a551bf80520a0403f4bdd87724c546a5814b1a612a566bc93151a7d2236289815f0a0205846758cbb1be2375401483c900a6114c44682331ae2066421684011b6a271401280471a7246fc3bd807f03de052c56f8d92911b33ac65d8df11baa114c1e4851302be05742808161111a35c40cc842d08022a545a689c5004a011c0d98d3902222f72446c45300a60f24014816103ea10dc03f90991c361dec2af8787279e34649d680dd04ce364a1cbc561009222346f88cbb19d605840af8391072e066c01280271b6a24ec6b880471a724a640b0815f0722066c012802719d637c449d92f91ae14a660a58d5092770f5449d8874a4db066c103913c911b000c2d083970092142428782070efe4b1c33584bf26d22232925d24b1b620f546f6524b87b20f7c6d6477d840617ca2b5c2430c5d0e5e024856b0b8e0e44289815f0a02143c0b0839724960664012842d008e1df41f78488a497000c2b583970c0601242d08513065e0c74280824327990e5e1cb8049239f32cc8ddc65f198544f62d0832b0a1e180c916858b0e0e1bec33c4397800615ac2d0839703ce07bc9cf9315258e34ac0a88d8e872f01242b580030b42144c280839719ba014489e842d0df201fc3bc86511fa21eec67951b980fe47047e8513d872e012467383d519c10e5e2b592a1072d38ae6fc83d51b791df600185a1065e057c18e81610c0618b42fa8243035a06640124397809215ac00185a10a26140421687bb00520e440af81610efa066401280471c56014403f877b0ef244543288fd11bf236f469f841d072d38ae3be816102be0e440cc8025008e3846695814b02a235148fb8d8e8efb00a43be8d8b1b063584118893ba21646ea3bec02900a201fc3bd877922ba19447e88d79046236f2380cd8b1b06358420e8233169915ae024856119d632ec6f88d931b6a01440f78029083a0f5403f877b0ef2445432891ab0abe214c0e593fb1a3101262b0856b009233ac70d8cbb0052) (ReplayFast.packedGroup 6 0xbc12a81ef0cce01fc70b87790b4a171c32881cb0b7e38cc37d93d28acf159c9c2806726a94e168c88cef008a06640af8161004a0e449aacdb9077a376295ed2bd00d601cc983d2cf1a394bbe98a814b1a794b3e21c8dd8a57b464467780450332057c0b0802507224a8e6ec925d0872347292ed19101c233ba8c8c09b24ba347495192bd232232fc0f79191197e497468e809b000600a4028807f0ef2469c328806d00d237646aa92438b82490c76b52bd9b2e01ac02452a3a322159e2b38cbea323497468e809b2321497604d925d197e10e46ec806700054976066844d013601dc0795255829e3552922c3b90b92142428780730cd6454c89483ef097d159e1ea8db8826b064c32881cb0392159c09a875aa39f036c02451bb9b2e07cc70b519180c2000a6bdc3c91af544f66fc8fd11b153f3e6ab814f1c193c3e291834b0e4d38ee0f78da49c5f0cf4703d18d1afb42fc1bd4d5b87b60f8c6d84d2b81ae2b52663c5650876327621c8ddc992f01cc95e4bdd8a461c9a2b2c5130a1214042878d1322c210dc687448583de07ec6c941db9ede42dc8c740ab815632640ed80e9277632fa0edc485009202ac64c806d195e01ac65385c100d23284025832f064a16842b28cc304d6095c32f81db1966333c2e286f30be617c485481e7077632dc7e8922922dd159624280490156159464c4ae18b8a1bec2f9493d802e00642e1913c8acb170c2b245e18b42005c00c832b0a1e170c71745658c06036c32644858156326465d86671f9d076e6508ca7195e1424192832b0a1e332c17484c509420b245c340ab809202ac6578073064a0334197826900e2142428781db0b8e159465f80f307d619646618ccf0c9a193c1d885710e6612142f84565815632bc0ed85c7009201cc19280cd065e09a42b283eb0c82473a2b2c1db0b4202ac65785c7009201c42f885c70a12143c1d88ccf0de6121638584be83b701240558caf00e60c94066832f04d232ec3318cbf0cba330c0aac5cd0c8102ae06b8c97195600d40248c970bc232dc055806f1942121419780cd064a09bc48d804b03b60554231856482ab32ac2ab846907760fd47e08cbb197e164449e87ed02a924f68d3884727d115966558049192e0e7c055806f194212140e9804b02520e2c04680090a26140420b843315c22f749e787850eb615940c891ab127a32925eec22917b92b863f687f10eb61e240c880ad194a08a499f493d8f7e4fbc65d491b819a03ca242c0cd01e6178465b855702ba063402480ab00de32842208cc30b9e325c197831d0c82092465f82370cc604b465d8b1d07ea10320aaccab10da0e741dd841708d102ae2f08cb7073e0e2c64b808d019a0124025832f02ba0c94653826900ea064c2e08255024e03cc22685570882330c327891b028a0b0c0e787b7222a05541d080ab193a12146558cc7006a4852055c78700621d7c08580a9015608a411b8233082e32fc65285a92489055652e8bb30a3a14f441b878f02aa00c48c8491b82ba155c0c68509064a12dc1c287408bc3012449e8ca700de328426385090a1e0e7c25e85e103ae246c24c8c97065e0c741248cbf046e04b459c491b865e0334192826f0092074c0378c9700960024570891b17bb08cc99f8ca4923732ac1df8ca10932131c284850f073e12f45a7891b251a100a570c32f019a0c941378603009201bc6508499192e012c18e8229048616a4314891b882e32ac01a83bf279e1e143c491a70fe2489c1d345e18bc2110466145e18b9e325c48d85e0927b131c02480090a02143c0e0893d03ce4e7c0f88cbb0b4a4c540de82b7091524f6066804903820c9419782690b82012c91d87bd08821ffc661891b2472332c3278733199d246e1df8caa8eff1ae425d45e1995619047e08cbe8ac3057c0ae802b11f64bbc66b4397829a34aa0f0c03b0b3e178411840a58aea15dc0124049810a03c402440858006144c280842d010a02940f092a11be1078602480030a02143c0f083970b5201040de8761056a123a1cbc0a5010a078402480030c06144c280842d065e0c742878243123600040fb8561007e18b42d3848e83c301241028396814b01241cb819b02be05840f080a503ce0824100877f07222b823bfc6671b6a35c46ea841d006a08cc2cf91a3077a178688591aa814b199c00183970a261404024819b085a021495087d503c20cbc0af831d02c236d420e80350efe0e440128041007e090c6b88d390466167c05285e1169a0f44703477f9a3210e46ea41e1810a000c30185130a0210b433393d519d502162898049072e14040cd842d03c20c7419782010486000c0428d7c83c324f40f08df90cba37c20f0c049072e0cbc192877f008249740f0477f80920e5c49e877f0a2614040cd842d00060cbc18e82431afa2f742ea808722a52f762898501085a356c5ee841d010e2d341de83d31ba92f765ee8da89afb057c0b080250aea160c316477f845235f43bf891a9afb01049d04ce799d608cc6b8477f8a12143c67384310baa1dfc335912922a60fc425f4ce7873e356c119865f1af124f60248397065e0c9410485c903c34f140f0491b99ce243e119800091cb38ec670439791ca0e5a218c5130a1214042878ce3046635a21cbc32f1afa0e5c001832504d246ec21893b50e02243448788650f62457c78793aa921f))))) (q (q (q (ReplayFast.packedGroup 6 0x23ec569807f0ef61de48ae91a711ca0e2c0ea826903ae01bc0e98ad71ae233ac68c8d5103224264046875f0abe04dc1d34ad787160124025839711f601fc3bc91a70b660e9c56b8d0519b2350c0468137027623bc3ad4ad78092012c2c98397261a497467048e59baa10c441e8d6683ab0124472807704260754025839719ba2b4c56b8ce715824c3467dc65d19e5339e320800295af0124025839711f63374569807f0ef645746b88ceb046236d2569ca291baa2af61ed8da891cb471466e839711ca28a42188d0f01ae2af2514c3cf27a123961cb8cdd11ca144c284807701e647140ae85010a1e28a45698ac11ad128a65148abd15aa119c231834715ad2b4e024804b11f601fc3bd915d0c7a09dc41e8e1a958334142208d7891cb01dc66e80f3238a18d41cb815d158228a455e83470862239414183c315a62b540c5846315af2b6c9bf8ad6958311348e2827d04ee2b0c1b3818b15960574513851d0a12143c2a08833217a222c8c7817f26822b04093812f159e2b2436584c499bb01dc024807319f6084c192806d065e09a40258397000605546738d931ac233746a38d8299cf01240258ce71c3635e46798dbd1a8f0f6c9864ce791f64714024804b1fa21ef4901807f1b72097c55e88e507b6339a67dc325009201b4197807304d201c40258009000605541cb8cfb1a8e347c32e8d189a8f15843bc86511a7221549728e1a9a73364c32e8d9a99f734e41ed8d4719f6052c6964db99a320f6c6854d7580da03ca69ccd5119f6052c69c456180fe4bf42b04ccfa24e1c9a49ed0b1221e1c9a242c5cd0c990e5e00181df83ce077c1cb893d0b5234740248009037a0ad4242806f03f64a6469c493d83f607d46b8439783be0e5c0f380ab197634740fb8ca483bf079c6678d1d072e02ac0ef85c9127a4c1c71d493d999e079c2d08d1d009200240de82b7262a143c280848a83bf333c0f38d1d009200242d081bd072e02ac6aa893d0be60bbc71d832f064a01ac13781de9a3b011468e4ccf872e079c9cf85c91aea35546674d75872e4e7c0f381f50b9235fc6aac5a127fd19ae197832523f64b4433547678ece4a3a382c3f50e0a17e20f9c1f31b2607ac6b841f383e607e46b04d1d8b5209040dd4cef8106021265fc0df00910e5e280850f072e021403280631a8a07c40f48d51111a350a1cbc397001200f402440a582be058405243f782be05842c1858500490e5e1fb80f1024e079c28483250656143c042806100ca019c9ce85a1072e0fec388923105d213148898304872f049c284850f097a3f8c1cb81e90ff9021607880eb01090fde0f385a907ee06f22b3c5cb0c990fde15a876125ad0e5e1cb8d8e8007159c6fa8cef1a3a35d40018cbf07f2385c0fb8cef0ace37d40018cbf07da37641fc8e170b660fdc7058db91a3a35d42cf83bb02be46ec3f69115234e21348b793e11aaa38cc90cc063243146ee6778db91a3a35d42cf803b1b2f0eec43640039b7234746ba859f007633bc1dd9175000637640298db91a3a35d401d8cef1a7b0eec0fa807e800736e468e8d75007633bc1dd85671bea0fac70b81f9000601fc68e8d7519de36e42cf803b077645d2001d1bb1a7a0e4402580511b2e46440218002a377159c6fa91bb19dd347667785671bea49540208047197e34f468e8dd923770fa49d24d1da4aa010465f8cef0776159c6fa8d1d1c160fd470b85b323761de48d39305092649540238d3d008232fc004815f258d46ee67785671bea347470583f524aa010465f8053008e34f401383bb00fe46ec0a593bf1aa94b1e0a581431aa9347692a8041197e011c68e5255a4aa385c98a8cef24aa385c2b38df507ea382c1fc8d1d197d495667785671bea14042879255197e0fdc24392550ec232fa92ac19919de159c6fa815f02c24b1c6ec839107d20094705807124a94b1e0fd8cef00a636e401783bb26054976029802f25b134760a88d3c99df36e492e8cef00ca01bc65f8d551a3a07ec0fa8e1725de35d268ed25d19de019465f802f00e63764963804b00120cbc18e815d02c201fc3bd911522ba34742af85b32356385c20b87bf1aea09148d180cb2711347692e8cef00e637649638065197e00bc025807f0ef2469c0378d550ace37d4289850122de382c2ab846901de10ca677d2c724ba012c6cb9355197e00bc0f78cef1bb217049c285671bea049c074807499df365c9aa8cbf03de00bc963925d0096159c6fa806d00e234746aa825500fe1de40778135011a33ba9c2cd5500d23474967d17110a54b1e9aa8cbf07b60f0c01783d91c2e376470592c71aea167c92e8019001246446cb8d7503d601c46aa806d1a3a012c12a92cf19de023495a81350f554b1e2d2820d258d4d562b393a8a59f159c0778df4a57b1fa48d1525d8ace37d4922c0ef009146460af8161033601cc0124567a4ba347496785671aea36e42cf803b089a1404289842b24ba34748c88cef257a32fc1ea804d248a4b62983c15d27b14af6197831d02ba058401e8245019549160f385671aea07ac0fc8d97248a385a951c59f007646f68de91a28acf4644677815f02c2066402292bd1b2e159c95180251b720e446ec805f0b824c1c06f8cbf005e07bc9d65307a32233bc0b0804502be4a8c0cc802507224c1a951d2a30096159c95e8d9700ce01b465f8d1d1b72) (q (ReplayFast.packedGroup 6 0x17046ee4abd804e01fa429c009121a01223d7c1d50012012400181370b420e5c3d7856110aa070401380090eae159402881c100fe1de43288fd1193a44f22b0c009009216842b047af801201242d0825d0ac310a438890a90af202ec316425d84ba0f0c1ea8dcc84bb1ebc6d441d58012012409b800310a615849208051008a010c013800900060e5c92581d504ba34a403f92a30ef61de411491150ca24b747e88417251a34fa12ed24b00a201140138397000601fc3bd8779222a19447e88abd04ba46ac6b78e0d082e4a8c114928c957b0114001859f1af224362d088558c0618a4063862a83ab0754696466b8a1e00242e38011000614243354853826e0024429800310aa171c00885090a1e19ae10383b924da19ac25f912490bb00248ac485580124902429c137001201240218e108ac3171c00485a102be142428783eb22d6466c2f886fb05ea1c440a084be83ab05449ee8db0826f01dc001813703aa15841e783e107b6453c6ad88e51b52214c004804327e5214e1c88397000605740b091910196360c0718229048216d46858d6510a600b43f4883c8ac3075409b8db507aa03bc6f841d5872e15846da802f121a364c55e8dd510aa1704028807f03aa21743bc48558ac224346c98051026e36d401783970006215403f8d710ef616a412081bf222a0adc90a8e1e957b15844868d9300a204dc6da802f072e000c0ae8161157a002403688551a3201fc6b8877b0ef2090488a8651019648ec66ec417244d2af61c88561026e057c0b08abd1ae22b7e0cc804500492af648685611b260e5c0288db5005e01fc3bd91150b3e21b2486c561026e2af41c89191121a013c56f490d8ac204dc6da8abd072246440228d710b3e243255ec00302ba05846ea8abd1ae2090402280cb085237c40708cd38872346255ecdb50b3e014c486c02f072e4b6242acdb50b3e00bc1cb815d02c201fc951877b0452445497980ca8ac304dc0018561004e00bc016802b157915863338561026e000c42a890d19a633ec4868391073e46440218dad1a5a05447eb4cd3826e158442a839119a6464402193c0921b0e5c025807300da01fc6c192bb1a1521563338561026e0e5c001832f02ba0c940b08cdd19c20024025806d04d221542148155019608a4120807f25462434675485590aa362a670ccdd0cce158409b800319c233ee6808d8b00a233ea680c32f064a0554071826899f716d467d48559a2645c442a4cfb872e000c197832502aa4eb41344ce199ba334e3338137072e33849da8cd3009a01fc675c7790ca210d469c4ce1819a334a66ec1370ac20e448c88045008601cc3338397000633746948d350cba10a469f93c91a02013495182290c5d33761cb8561026e164433391750baa01cc03f804d02a233749e48cd38cba334a66ec04d249e344a669c5130a121404287916101c637e255ecd651a5a16a412082b5037d158609b8561157a009c017802d0cce000c0ae816111ca032c1208d64957b199c55e83970006334c029807f0ef6445466e84171452239266ec39700a601fc3bd915d222a000c0ae8161019608a4120883d27f9334e1cb800302ba05846e6842901c6032c6878229048201346b3807f0f5a20f2569c04d01c2343a55ec0030c0602ec05e804500860e5c55e877b00fe014c028804f1b0e4efc6a54abd872e000c8ae8fd31a5a35942c981a70c5a0a842d38dc08ac3158492383972675296611480ca91cb10a46d64561805e29621cdc241019507560288009004e4eb209bc049026e01ac0ea8d39072e012409b806b03aa3374569839b0ac200a467d45618092012c1cb807f0ef2194421a863d0092012c1cb85b500fe1de432884ad0586469c19280690a1237746ab8fcf10920e9c71f84930dfa1b4c9838742873701240258ceb1b26386c01491b883ab04dc07480030c06012409b806900d633741cb81d5239e0e6c6ea8d931aa221242b38e228737337409b81d50092012c1cb839b0f7a480c37c807e87370e5c66e813703aa473c0018603009201a403585670736361c6a5920d1bc90e6e024813700d201ac1cb86671b1635344248dfe83ab35ec6f883cf1b9904de66e813707363754687839719c6000c55e92fd0ef219448908d870ef61e1c014808d0b52012400481d5248d0e6e00181370b523374024804b00120e5c47283cf1a0a0e6c014807f0ef61de488a8787234e334c2b0865d1a3d15860378d030c6a1582669c04900de000c2d48009011a11042b08d5703ab180c2e7864d03a606ec11481d48ac3012c423856103824fc40018dbd1b8a481c6e44561800616a400480190656143c2c891ab082e07fc0de82b70ac219e49f38e3e8ac31eec335439b879e0e5c66985610ef6445437c839b19c1341637c8077009201d42d983cf00960e5c03f87790ca2469c1d384931a0a3ee46834cd99a46172c66c8d249a0b0f3c024804b072e01fc3bc86510ef644541cb83cf000644848c486030c52360c20b8a298b2246aa472c04900960e5c6758d19005228a403f87790ca223946a8806f1b26339e2e0885291cb34646758049026e337403b812711ca01d266cc6030e66192a472c003001228a42208e1b0b9e180c02585a911ca08a40dd8ad783a61932472c0030c060234014839700fe1dec3c381d5a7ee02b209bccdd0092012c1cb832f064a) (ReplayFast.packedGroup 6 0x4dc0018155073632ec2148cb3015632642b48d310a2515a68fb8ca100aa000c655803b0b3e0e441cb82290176468c8c887ab194e194491d8fd10b7e330c66585e10bf90e6e09b80ab073603bc8a7439b826e02ac0aa8003073632ec070885d193202ac0778cb307220cbc0af832502c24644653826904aa24dc01285e10a2710ec661439b826e02ac07785ae82ab04dc1cd80ab01de0e6c09b85af02a90e6e04280f102aa0e6c3338dcc87370e5c0aa80f1064a0194197806104d21424289806300061404287839b1a26341c68183c7086e212466c916087370e5c1cd815501e20c94032832f00c209a42b483c1078e36b22b4c0811a5505560aa8137197603c40aa8dd5026e32ec6f8856901090e6e677839a8ad3018466945658076214a1cdc137015632bc2b0839b1965158609b842981de02aa1cdc43901c232620eac4391931055609b81d507f60fd4001839b02aa180c2e18429275d10c62e0805f0ca24b32214c13707f60fae07080aa8737000c2d0825d8b92081c96141d58006168409b81d50b9217d42f882092795075600185a104ba0754004804b07360204919439b826e0e5c001815d02c202ac6618ca71fa232ac0aa87b708524574065822904823294195c03b0b3e468a0eac137000601240ea803d0ac205520eac0030092168409b83f70c5210a40ea8048858b057c0b088e911d600920eac0eb02ab32bc8df8cb2826f000c0aa813703aa17241dd85a114b10756001813702aa0b146a783bb0b42075412ec5c30e2217c20eac155058a353c0aa82c504ba05541628003026e0754195839707360fac1e18d8700a23f443db878707761d5c07480ef082e343c3888ce3279e17e4106843087d703a46d484411a150cae9e18ddc858b04dc0aa82c5009201c400185a10b8e0eec2f885090a1e1c4437d84bf07610b160708003072207548c88137065e0c94134885502aa03bc9258e2b058a0f5421d8d0a858b4c1c701415583aa000c09b85a1072e0cbc0af832502c215a41cd82c50722171c8c883eb259209a42f88155276a24dc012804b00e203bc192832f04d24ed449a893900fe1dec3bc865106563f443868da48657144c28485010a1e33cc6cd9161258a355a162c003026e07542b4839b0aca16841cb8da9058a0124025807f0ef61de488a8651065601ac6c38fd11bba180c2e1864d049e18a466e81ca865714242b285010a26143c001813703aa15a46d482c519c60e6c1cb8049009601fc3bd915d10ea35a43bc865107120cbc1928d0f065602346ee826f1fa209646c3820300de239c88c8d4a858b0e5c001815d02c210a407180cb1a1e090402682c51acd15a637c8565000604dc2b48a95121a359c0ea83971b522b4c1624a958ad2000c09b88fb0df215946c380510ad2000c09b83971ace00b403f87790ca23f446ee86030b8603849d742c5805a01fc3bd911502ba058495182c525b91be62b480e1072207548c886f900a2013468346f9864a0e440ea9191065e09a40b0815f152a00940cc83f70ad204dc2e383970c9a1be254ac569026e000c1c881d523220e5c1978325009601b413488550df223ee1068d1c91cb00bc9c548558b8e190237cc6f90cbe36b489e802f22e11be60ae81611af236f401692a300fe08a43bd80cb222a4b7a2b4c077009235d41cb8565009246940258003026e168403b8ce3005201fc3bc865101e601ac6c38fd10f7637722b2c1370aca00a4015856911f64c5466b4569800607542b2839b005a00bc37c856900011be600181d50aca00bc0ae81610482032c472856988720384685439b805a00bc0ae81610df23594214839a8acb014c0ea8397000605740b0856910aa159421480e3019608a41208ac12546342c2208dbc8acb21542b4839f01c2159466384411bf124361018d1c90ab15a400181370b42180c31480c30c551a2600c91cc8ad30124001813703aa15a4195806900d6170c3018053072e01fc3bc91a70ca21934324824f208635144238da10e663692195c5c30c060cbc19291a10092005c2d085c30032180c2c5832b0a1e2154916890d0cf21a2498891c50c55243600b85a10b86006430193ed0b1521562e1860315ae01222b4c85500a60e5c03f87790ca21dec024838b026e144c28485010a1e2af4486806f193a157c2b485b919e645846ab9099011a1d7c07b8a94993b014c03f8779234e144c28485010a1e0e9c64e91611aae10e424c8df907ea383264ec4370882344c68183f50932345a55ec05300fe1de48d38651009201ac0348abd074e327421b8fd11b1635141fa84991b1d3276029807f0ef2469c024806b157a0e9c03486511b364b046ab4abd8b7217046cd485580a60e5c03f87790ca2012409b80770006215455e80f300d601a489e8437234e19440298d9b2486355a55ec003026e012442a8053072e01fc3bc86510b4203a448685c914b3081c2fa490d873e46249da904290ab005c00c85a10c06170c2c585f10c921424192832b0a1e1acc3a092e30cf1214e8d5910b23451d5e2ab8468858b105c52c41d5801204dc197832503aa17243ab885304de0b12429c0090f5f03840244757826e0024024890d000507563d781d50012012400181370b4221540048d871b361d5c89747af83aa002409b83970006070402887af1a9e214c3ab93b5157a1de43288fd10396))) (q (ReplayFast.packedGroup 6 0xb7c13452c3843e43a41228045258316940de52bb808206f294cc21f21e6223c3d08d8aa51b17cc943c5a3091949fe2d185f30af61a4a93cc5a5048d49b6307842ea4c31e7444490e28d1b1a343438d22a4bb148c66e52558b9201aa927c7e31b7143ce1a585230f2a43048794d8b86d6362a925c60f0489342e1b18d0aa48f21f441750f3902e43cc393524386ca49fa3e6c7970f9a0a8a920c7cd0f4548ee2d18692a20f441c1535231910e1dcc66e52278d1a162a70dc5230696386c40b5221808a4a9a905c395090d3f5e7eb87e0a40f0d7c93f4d238c8a348a8fdc5cf0c9147a61b5817ea3cf0dac0c04123824644aa8e7c52b0866142c24751cd8776334a8e2c57b0be546fe85f918ea377133c624422f845e1c8a8d2c10902f1468631a80cd04d946463c787a2a3131374239912aa30f169c31551818ba61b5244ac8950e6145e629a8744a2eb4bac16550b9a6820dac85c5171a1ee06ea6e0cdc1231d45be2d4862aa2d711cc26e91638a56121a8acc5a10be6453e2bc862aa29344f40378268a27b09bc13485cf0fe944be2959162a24b1e8c890c78f02ad444e4f389eb00494266347852d213142de43e8726828f01c40a3509982423f3a394c51f0c361ca2821c7a70629406e3d1878f02a53f8e44987a711cd3f5e445872c9fa716a487f4fcf89be430a7dcd0c90f693ece3b988929c371e7470d4f7b8a1a13fc2444e0d8b86383278dc7c306f53c26030806504d1385e1a882a91c2d399e2be85830c9138fe1a590cc9c770dac8f493409c673af40fb8e7e9c570f0474d4dd986d63762711ce8d03e23af26f2c09b1bc9361e1a585231b0d387e0a68e669c3722243944e17847a0cd2708c063028138362e287449c170ca41214d058a5a34126ffc5f32362171439f4cd786d6335c09d91e89beb0da492c4df1855a0cd26f2c773102d376610f826921fa033431a8dc103013756974934b0e7d374613782690b9e371603287f49b8342dc9a042cd825a0b32692c52d1a4936f628f841f0e4d36e61ac837a8d9304243644da1821236826dac52b264136c619482c09b530cfc3924da58d961d126d0c09b02c9366e0d582469b27191c8bd48959a2e22526c7c19f1aa1362e9a091490301361e39390f5102d360e3908223066935360648d4c9af7057c14790ce8ecf148c1a5816921ea1ed208ec66d0dba1d9a08bc117023a00926bcd0bf02f535d6295842a9ae30d746be88e69adf42fc0c04d698ade4a1a6b3c13302ad351e194831b065e351a611c12f184519e614886788ecf1d9c6614d65808e06ea494c9251252162a6b0c61d16ad356e28f85231541355e35c920a9aa30a3c0124d078a56341c2434d4d8a5e05e2364c67b05811b0e36486c29a9709ac035826e9a8f43ac78d83349a7f0d6c69f406b80d61fd26a2d2eb059d350e0d582129a7f0d645c44d398ae615bc36a4cf399e60b02695c3511a5521a603788689a6b35f48c7485390a6433a696c40707fa019c8944d2b848a34a615483349a4b04840bc4d238c8e162a361c6c30b151836111860c9a3f13a42464d1986b2438268bc77506f5344e3da81090cf61232687c35d0301342e09d817e9a0f142c2154d0586a2048406481789a07186c99e4d0189d204842464cfb843e42d2679c329049533be10f824499d71c648c04a958a5a2a52168c3c105a1338e19f937a8b3b0d1c9bf43eb8b1e0faa0eac59d03a924ee016893a99c311449b64cdd8686406a66cc03b24f11c6e02b923a8c031c6c30047d9871e1f62238c38f08e120ae38d882a843b065410e4ad3868e2b4a66bc3651ef5205e1a5881699a700ec96e4ccb80be410a663c3d924c1330e01c9214997f0d249994cbb83e24482653c39123cd211e02e88468eaf16a43ab4ca58722464209cc20f027132860398fb299330dac85e888b19313276993917f21613266396817f0d2a049c25f4adf8a322b5e22e854095a714849c14ac18a420dec3e19382957b14741a184d50a7e44449bb4a959a3a16a40de8a59823e05e249cc53306ea1d0249bc35102ba02fc86984ff02f1243609690ac91f7147429f485d88b22172475d18702fd23a619183170489239e097817e90bb13342a148558e3215048c088330c6a42f48ed80cd03011e0e1b9878290a70ca418c81ab0489205e291816a8f0f125c78446a78d6e1a9a3abc045048206fa37cc5a727cd0b462d9802f0b220b448f084d1244221b2168c02f22f10b3e168830f059d19ae8a3817c8bfb0c3440b443580a210d22f0d115262d16be26b84d509a231722b4c15f02c22b7a2b2c4b30da5158630185138b9a1922214c5550e9d0fae2d886dd0bc5075615081a6826f01a406e40ab80060cbc192813708520fac64c8513196615840ea8caf0b8e02ac134843b0c82330a055c0ab026e10a42b081d5195e0e44335919083ab10a409b851319660fac0ea4561885204dc2898cb30cce32ea289c4290ac10fae09b83eb085310a40308cbe885302ac214808500ce03c4287c50f1ba237341e88da88a1f143c6d883c51b59143e1df83bd1bd910a60558397010a0cbc28483250a1e019c041806500c6020413484bd15aa48fc6a282551a0505562cf8564815702ac0aa806701090e6e0618628815704dc055815507de32ec1f485ae815704dc0558003073632ec21488fb194910a609b80ab01c2) (q (ReplayFast.packedGroup 6 0x389469d8563198638243848e20a373365402891b91c39529e38f871d0d9e1b4424982c32941529634e8e48a947156c6f754a1a206472a96fc7210e3e0e4496f549f84ae527631c8ba6a93710848d554998e421c7428954978db6465465c54959c124454663549387b636aaa48cdeb291f372c1e18cd0a91b523465c8dd3078636caa46d48d195a0f346d5548d877e0f64658548b8e421c742e68652a913172c32954878cba38b2a42cdd71b6e0f0c65e458f8b22163c6e147e98b8207a438d87e90655520e11a91a2a903004c20a4ed9846a3b62a3fc54b25ed51f622e947b8c36333aa3cc59107824782156c2ad263d51de2da85e2a40b14ac902848e85bf0ca416f54758c7633aaa39c3490c3a333a9dcc51b277151c61a790f2a5b30dc496c546f825a44948c7487f8b3e21fa910c2b72441433e1a890cf1b061932a36d46d28de3a923dcc71b279e1e243dc5467a8ce414c81483d120b951be81483d920b951b6a368eb9078640f2a36c3bf079a3a62a33d467207a0ef483b5467873e0f14a335469805251a2a35c05128d307bc03f51cb8b82472aa33d035077e414a0d4c03b035151962958432a77b4ef439754638a4a121a27ec50b09fa121aa30c525090e517e281855ca8bb03c4a2dc0eb085d51660618246a8af187c566545588ca149c912855ca8a704b41b18d6ea187149426d90c299e70d440d58cf2a8a3148c29d910f0f69513e41a926d8f2a430440b8f0f013649b28b4d37d0c521c848b452639c7e498c0bf544d99ba498c4734d179a2e20faa25c85b1071512626a8542a88f0dec9d9d3b30fcd51161bb873ea887171c1d8517fa2fe150aa20c4e90bca0ff2a1fc36b24b150f619c837aa107035c841543b899614faa09c1b7037200242b787f485a3014c1684d018d1e34026adc33d2825075628d8d5a806f00dc0ea537786864ddaa1cc32f0156183c18e8248a86f00b4000516780be459a42ac36b10a904d602a8134a6a70cfc9a9488180be2202667c51b199d50b619e942ca86b07dc0f4900a852f057c14b43b7896a0eda9ecd40927b250ce74983d31d6950c626a84cd16c150be1a3816aa8270d1ca0942bd83360af2a16cf1b02d550ae87a9330a8530d74473487386ba21caa13c8350a810ede03883b6a84b4f342a054238baa162aa10c36b19d5507e26a84d318d94ef69de8892a83b1a3c247541b83d207d4742540d83325032a0cc35f19d5505e28d85191611505628d851d1535504e1a58b489a4b0d4c6924f1788ee3c5a6b5c2911ad550461ed902a95830d1c560540f867a05aaa04d409206e0f0c82a540d833a0912a05d4091d260f0474e5409879e0f6c8115407824e1302a02c60f0155500e1b5935e9de708d41198ef2a8031a8c7d047778eee05f29fec35b129d4fee68589a2a7ef02f40124f17851e3c5a9fac5a901f14d769ae817ca7e70adc24753f18a36147428c8aa49ad71a2c6b553ef89aa13342698c5ea7db122415f848688fb120423e53eb862e1d129f4cc0d1a1631329eec79515a54f66823906f079e3a9a9eac3750e893fa61a88fe8969b10845a653d3867e0dea9e8c33d06760cfc52753cda26605fa6b7d35d02fd34a61ae8d6e855f0abc69451ef8e3a0a348f753cb89aa134c57f53c986520c6c16053c786760cfc49653c5856e12329e1c51b0a3231129e0d0bd231d4efe1a9815d1aa343ac6a88334a77b20342a053bb86ba4ee62a0913303014ede0f88ccaa76b35f40c053b3901a150a9d8c4d50dd14ebe26684d51895489e2c3857d0da9362e44590bd043e0dcc6c5425b86ce096a343c687244d4ea609784d106ce4ea29cbc36711cd4906145811124821f3c0f59396a4830a2c1a18111231e490415147cf86d604b43e74bdd86961e54860881717ba026c9bd53ad89a24eae09793a9a24a239a3e7d175231d096e85e87cf055605ec12d82caa74b11cc64c53a3a1da1c9a9d0c523246220c29cec6950c6a1cf29cdc33505a609a2611c12d18450b361b182cca73316ac34942e38a5a1222081c2e302054b4629a8742a3cb14d49a74103820619dc14c4d4d86aa3532761c12d25a129662968355018a29623fccec3266e47943fc91cea72f0d94096901ba03605fa9c2c61d27094e5619c82a6a71f0cfc393425184a20b2a33ac5d10ce90b363d187d305994e2e1b1836b18594e2610b83410ec54e163408722859b0a2c1664fe386d63f8c92c50ffa182340a6b0d0ff0c06192a0d6c1ad18f2187c5b441ad8c363582063c1ad018d4e0e12186031e214dfe35c92f2a6f7183c123536d8212123a6b3c4d11acd1e6e145879a8f9b0d0c08887cd19b94d560d78627048d031e0638242a69743cc3f1529986de0d3c94c533d86d634d299dc1d106e63762999c1d106e643f244ac35f11294c867598f6702963e6214bc71f052e0cd298bd0bd1116362a988c5ef261b13a420352d786724bba866d0cd0f6a042496b5307868a340a981cf1b19b94bf631c863d177d192e2b7864aa5e7137c90752ef86be0dea975c7e1111649628e9c38b23a54ba60978156a5cb1e540b24da586ea369296fc5c70b154b7631e8446a3a7017c8e98ccaa5b31d243a052d78cf63f3a968c363259b1f3c85e82cb02f607040668268a24344843cb52c78b7e072a930d26124b9009e013863299d3169c67452c584864aee2d492ba85bf) (ReplayFast.packedGroup 6 0x1c7432783af1a2a197c69043af8e3a193c22084391bf509ce1dd85b484bf064c8e942418482097c6e983bd1bdd097e1e883bf1b9d09066d58daf078a36ca0dbc00506620c7c0db81bd0b520922105c20b05a236dc10583bb048236140398399109d09060e0886c84170e4439083310a221c7c1998507064e13fc38e832d03320e24105859107b615940df86750b1616b42e68241009601c40368067075e328c1748273193632a46668cc50592097c0c98b87171e073c31f86a52529090610583db033215940df83bb07ae0f4c2da8ca90e3e1c841c8858b0b9a141c27f8511066619d46668cb519720014193832d0766328c17482c9198a32a4198832704d607c412045b5800a4ae22b2c20b07ae0f6c1dd85ab0b5215bc2c883891ada4acc025807100e6019c6518ca9197233046648c9b0b6a06bc66285ff04be159425a8ccc8acb064c33682c90ada49cc0e74563800a022a105c00505a2082c65e83bb00ce4ae2168c1990b4a4b7a105c3d907aa0eec0028331064e37cc70484b51c4a0ecc6a9820b0922365416481af1c3a09ac0f7824184ae2b42105c4b5064e0cb490882e8837f1c8438f8391284500160ff8004828f1c7c38e85d30d9d001610581e7028e00146548d85037e36241688d910482368c37e871d0cce36342148da684830b446c887ef1b3e0f6c12041bf87b606fc6c887ef1b3e12d46d1824184820faa25ac71f0e3a1bf430541bf87221c8428883330a0e13fc0cc84b51b4619d42d481be896b0f6c2c893e10483213488a8d3a837f198c6cc40058416090465682410416051c2b1884b0ca232ec64d81e7000a32c402f8fd1198a06fc665824f096a172c666920d194601a48d3884d222a16441e0923922ce32e407e87ef193e159466444b58e421c743294005837e090410581470ac6212c32885b503ce12d42f1948b049e32b400281ca8bc709041058cc50cba051a25ac2410416051c2b1884b0ca232ec64d806d03ce0eec7a48cc51fa2016c65185e3197212d48aa45e387ae32b22c7c4ff0a1a121a2b2c3c1198506fe2b1884b0ca2082c120814703ce1b6c0df8cc90dba1b8c6668cb90aca0b0c16e91f91945159638f871d0aca43bc658929f1989158e10582410ac632b20dfc71f037d158e1058241028e16d40f385910ac633242c794790bc632c41dd865d035e33122c7c6db0dba33342c78cd08c17174425986ce8b1f1c7c38e865d198a1d4417890ee8ac709040a385b50416079c38f82b727321fbca4b4241828e158c3db91151a92051c2b186511096182c1e781e70cc61ef4901805128d21c842c786d307d633e41208e308da7051c2b186511096079c30583cf23c21b6c028865d0cc61ef490194690ffe472c249871d1a1a33f436985cb05da521c3ab8cf499fb1c840498cfd048309048b74d0d8e421c7432494a71c81182e2b1865110961edc88a814703ce182c6a4858f1b8e34346e186e31b65371ea3b83e307b636ca6a4c71f056e4e643818dcb1a77164468648818cba37ea305c5630f7a480c0a381e71102182c1f083db1b5d182e3058d2f8cce36ba305c0510c1522063f785630f7a480c3db911500a2051c390888107760fa46d594690cc600bc5148ce51bb6105c2d482410c6122062c788811a1b0f6c93448819b5621b60d7884f8cba36fa2b1c051028e079c2b183bb07b60f3c7e88dab035e36fa3f7c71f056e1c249cc4563828e079c38f8563056e4e643818dcb005e1b5a2b1c1470fde213c901856300a2079c0a3884f2406212c8d38fd1197616d425682c3086a093c6df8d0d10da48346a48069291636ac8e5849322ca01fc0158d2e90db36fc390871d2912371a3f7c58f03ce01447e885b5095a0b0c21a824f0bc61b6c3f783eb10da00bca35877b222a49a2436c71f0e3a371c8778dbe8fdf1c743278e3c8daf164438f82b727321b6c436910528ed06fe15b9398828f1b5c0df820d041632f46ca805103ce1c8419883270e3a36dc017814704d2346c32985ad259d051e07481468f0320043c0946a8daf06fc106820b197a365402881e71c3a3f443de92031b6e158e017946a828f08346f981470cbe38720a3c20d037e051c6ca87210e3a144c2b146a9870a1b5a2b1c20d0416079c6eb86a9294e158a354c20d0416079c2e585639c4a375c2e08cbd1be6014438e8db7080200bca3588810ef231b432891a7095a1aa48e541bf841a082c65e8d9506620c9c1dd8db7290a0f541ec8df31c1206bc1358e1d04ae3654193871d065a0ecc6538d5305d238941648639171d06be3908331064e1c742e68f4904d2194a0a3c20d1b2a082c0a38d53035e36dc69d8cbc835f08341058cbd00a2079c390871f033236dc017807f0ef61de488a86511fa238740d78dd7072206fa0d7c849029e389437e8e08828f0bd417d820d1b2a082c65e81e71b6e00bc2b181af028e51ac1c8820b197a01440f387210e3e06643bd8779222a19447e88e1d037f17342c5858d24d1051e1ea83d91be6382425a87ef028e15bc00681be835f079c105820d05ea32f42b183911b6e00bc6ca80510e421c7c0cc81af0b16173470e8fd10f7a480ca358d3b87b238a43878e088ac732f46db802f1b2a375ca4285c12372158c68d871b0f7a480ca3545638b8200bc028871d00d251ac3bd8779222a19448d381cb2396093c249921f22ca)))) (q (q (ReplayFast.packedGroup 6 0x386a32bc39107be0f34810464b8a1635d22f1c7070d25165e07880eb121e3bba16ac2d5246d163e301860704dd15962b793de8ac701943eb442980a600b48de43e9a29a0dcc9c643af8692187428d872686671bb42d391de85a308cc019841f034a46649e74273883a0782105c5970e0906fe301864b0c5106de0db8b130bbe31920dbc5dd0bb62bf208ec8352161039e1a590e11e1d01860b1818c805315643524005800a00a403985d505a2047403b80e7089a484489484dd080d00a6014800505a2047407380610cc236dc6ca802f0b2e106c19991aa805306dc00282d11c32199c0734005823a01dc073844d041600a403080051b5606fc6eb8401075e376c68e8ce5083a09ca1d7c0291b5606fc6eb80e7089a047403b840104160184002841b04e707ec57c41bf823a00a46d5807701ce11341058061000a1c8438f81990b4a06dc6ed841b0cae377c2e1858b138a46c46f5870b07fd0476014811d05a2039c226820b0cca1b8c6ed411d823a00a40738dd7036e19846ed41b781ce113410586e2823b039c226820b023a06dc3718cc0836f178c0338041000a06da08ec061023a06fc6db80e51a3603ac7e08cec837f198407341b787e2022a08ec0e70cc232f2073c029023a039c30781bf036e09cc6eb83af197909ce1688cb104e604e20dbc1bf023a039c0148061000a06dc6d58dd70712165c2d293150ac634cc6f18cc30fda0fa49ff8dea87d316b42e185c50b92377c6f38d890bfe19b40c98840836f04740df842905a2526470e8db700c2001419883270ac606dc7108d9504d6014412b8fd115aa1edc1f4949488530b440f781b71b2906fe08e8029037e158c2c784291bd506fe0df811d293218fc72141bf837e04722b1c00526161b4a1d7c04100ce0fb42b141bf8caa039a0dbc0050a0e14342ea849100e64be416d915322520fa425f40e7805206dc6d58ddb000a0ebc65893f5045234746728035037e375c03086e3082e28a43f88789279e039c68843af800a34746728035037e375c03087210e3a19746ef86e323f6105c6c48a290667219ca3541bf8b5201841d781bf19620ccc6c484630f7d0cce390871d03de0144a3587790ca23f449fc8dde837f00141fc85f90e1a37aa0dbc061000a1c8438f819907220b440db8db71c3234742d48ced037e162c01a8d950b5a173470e8257066603c465e433383de014495f41b78e421c7428981b6835f48440d741b7833206dc19981bf0b5248441f686a8866707c40fd80f1195106de427839100c2001439085110666141c27f8199036e521c32e8d1d0b5233d40df8675006a367472086d707d638f20dbc84b0ca2213488a839100c2001439085110666141c27f81990cba38b468e85a919ea06fc33a80351b3a39049068d590766383c3f592150ac90476390820b0eae00a46e782d1111900a601486dd0fde21b43ff8df30ec237f45688061000a34742d481fb03e232d46c68041252e194c0db8e01023a34da568c86d005237dc3ff888d8cc637ca3b0c1fb0ec232d23ffc029041616941d785a510da1b7401487210e3e13fc28681990ffe162c2e48d8d03de223465a47ff800a00449548331063e13fc2868249262a1ffa436c7210e3a21b49fc802904161b8c56886651c312b46014820b0dc621b436e800506620c7c38e8b8f15a2026c1248c9b008245c264dc6610d512e3e3908331064e1c74324864f0b9e09a2568c6dd000a1f545688b8f03f6037c6544b8f83e21b72568c1f119bd21b632f802904161b8c3328e2c8fff4884247411d853604723f7c02904161c843ff8db70b4a1fbc3ff8db7005236bc390871d0cae4fe46df47ff805234ba3f7c6291b751b7601486dd04161c843f78f111b751fbe01486dd0cca36ba3abcf111bed1b763ab80050dba4c2c28684ff090e00a410580610e3a4c543f7841b15f213a427286610e9e38a23f7c005262a194c2d487c78cce38623abc6dd00521d5c98a8df28eaf00a410586e30cc637da382c03529351b8e3908f108dbb13fc286848f0da71fbc7bd45b581e2100a014c029098e00142da8029098e163a354c1fb19811a9638786a88ba71c7c38e85d305b61b42014c0290c7f1c741c2855b0ea900a631f80291c52390c6e586a50cc638e2352c59100c20014390871d1a3a16a4314916f19fe105c114803523561fb43f886510f124f3c69387d50c9e369c12793b68ca7011c973463f8cba00a47048e2908531c3c214460b9c521b7472344298e3a10a2014c02907ea178e2c780050b6b4c2c7bd45659c7a4c2c6a0402981d203bc00285a5255600a467a844119a900a600285a525560c9c198826f0aca0184288831f0a0e13fc286802904924aa4004938d0b6a45846df8fc11c5900a601480050b4a4aac193833104de018439085110a0e13fc28683af0bea45bc3df84170b5a08a42da8d9d22c207bc3dc45b5888234240f7825715a91596078856484e70cc418f82728acb001427f850d0aca16d43e385f88b6b13fc2868cd10e16121a2b2c00526161c147bd43af8e4218a2105c0050a2213fc2168d1d08550186030820b291a0ebc00283bb0bf21c2ca4843af875e01841059484875f01841d783cf078232b21d7c20b00c2524c658427381da0922030c0f104e6082c193833100c20194134871d0c9e0ebc6e7865f1bbd0ebe193833104d2) (q (ReplayFast.packedGroup 6 0x27f4930896b06b613e415e87a11a1635c44c582eb135d0d6e00c885f110e1dcc40b809b009201e4048848109d21a8442f88870ee6205c04d88711c7e042426e871d0726436c23e835a90e30e4c436c52b08c610b242fc07907263c3c307885f08c635d242fc0910696008c00c8011003e1d5e681911286b70044011801f00320244889834b0eae0d6c3bfc79d1112340a1adc1c70022008c00f80190122444c10588590fc649844b587ef0696160c2be85750b0e205c569809b084224a41ad89af06e21d1431a86290cd233cc2ee89028eaf14044fe871d244e1b5c4a4834b0a4635c44d78367289a0bac4b546d78a46160c2be85750b0e1d5c443877315a6337436b47578b0615f42ba8587266220bc36bc92921a625aa240c09107220e543ab87a10cc213e424089fd09764e04365812713160d8c0bf4661872a1b5a240c4930022008c00f80190122152c88987ef00f20d2c29185830afa15d41c885870902102c3148d030c362214443880b0ee6109471f8ad301360424494848d0d2619846cd85f30b6919862be8575003234b43ff93688a970e54895866f0dc9125633d87668903024403c834b0a46008c00c8011003e120423191131a06221c3b98e3f021212343478cdd12d5120604887ef0696148c38b85830aea0e443548661081618a4681861b10fa412c8388495102904c61c883950efd02463f785230a8204c40488079106a1e5486088171e1e026c307844588c610ba098c1c7026220d4105c7952182205c2108f0e82631fbc291854081231fbc29185411132071c3f780790a461c5c1c38833106a20dc88b88190f2a43043b78e3f102e1ed478780390416166c24087570fda1fc44f784c709ba1e2433e89e5021604c4056808d0122111422388150caa127437441c78a96071c3f7867500f2148c24088350a82217a372c52b2415152e0e387ef0cea01e41c88395206a40842a584e920560ff43799033092e27f425d85351432399c31c90308a97071c3f780790a46509c240c4e90ead071e3f786750a46152c47b87ef0cea152c0e3809b09021b941c8902100f2148c1c38541106a1e548608e3f0f6a3c3c4178109006219ec2ca867d0c1e10bc44c895f0eae13744f2810b07460e94436891d013a185c996486d885e36b46d7903519e623e41c283051342434c13c893e8dcb148c4f7886d085d12063f78675111a152a0e3c7ef0cea152c03c86e510e2243c04d84630eb222343f78897038e27bc41a90c10eae51cc8718481090624744af947119e624fc13d88f8921f1fbc33a854b0a4623de9b28816912f51244f7488d869651f2438c7ef0a4621b630791271e1d071e0e381091c7e1e543ce88351112150c3da84c70cf6482a0e3c395038e221c40693910a85071e1ca81c70f691b963f786750a9601e429185830aea118c31490450cc641041fa8757284d19d6372855b0aa219d2372d0351b5e36b43b0454b8a961fbc03c8391141e217c1ff83fd0eae01dc2eb878d10e21b9239ac1091c7d152e3f780790a961cd442fc34b0a46008c00c8011003e118c98991128e6b01e426e87ef0a960e442c3903520421cd44368f2d088240c4173885f206521b66d68daf00460e4c98d924d1f0a3d6c0a580e51d21217e1c8902113fa008c00c885e8e6b0e4481089fd0046006439a903310bf12840a18f848e6b15f42c387350d9d152e2a5884f8ab240d23f7c079109e11643f7844d0d511fbe3f784590dba13743d084170a46160c2be85750b0e139442088870ee6205c5698cdd013624a44b589fd0b0615d49cb89490c524ada1adc50109fe0d6a420c34b1a050d6e6dc837b13160d6c86989488d4313945074131813a185c3ad884102620e9435084a8909f13943f746a993d614ac35446e58dca042471f815302b61e7409384d1111227f43da93810cf613e490546e587220e5424684890cf613e437286eb0d2a134425d89fc8fdf11341c883fd07fe15f42ba87ef0fff02242f947ef88b211341c883fd01f611342c1857500460064008801f0cc218a488986ed0c361c3482247618a92154c86d470589aa13344ff46dd86961e548608dbd102d01e636e89cf0a461c142a08079106a1d5e3ca90c11a2638fa382c6dd139e01e422684510cc2271236bc6d7090d1bb620e841b1b0d1b8e87a8f0e8dbb01e407dc3950a4a03ec36bc4890cdf19ec084876681f70e54a31407980f203ec29282bd0f42062ca14899a88331c7429990da857b0e543ca90c11c7e1ed408481c78cf6123a03cc0fb0926131c36b89c50a461c5c4e7853f106a1e548608e3f102e2b4c3da8f0f021200c404d8419013e246430784210c4218543ed846f08da19ec44b838700460064008801f09da337436d89590d0a33cc95b885f11ee0af4045884100f21d6a07dc4c70dae271444b85230e2e0e1c01180190022007c4e484db139e14fc41a8795218238fc40b8ad30f6a3c3c08480310136106404f89190cf6183c21086210c2a1f6c33780fb0fb2209c0038cdd12b233cc95b88f7057a022c03cc079038e3a0236bc6dd089a155c36b89ce8dbb148c3548527139e513c29f454b8aaa152c33a46d78a86514441a867b0f2a430471f88171e1e042404d86d38c1e473a354c39326de10b430786a58136361a33acdc91b96151c86d466187260e5429584871aea10b433d860f0136) (ReplayFast.packedGroup 6 0x5cc2c1857507220efc36e86e50c520f9c75046dd8aea15f41dd839102e60efc1eb8e9f0be20e5424384f90da31bec25d41738afa0eec74983911d1e0f2c74a81730ceb4b8ca3643e793ca186c5024173877615d42be8e9307223a3c1e58e950bea0f9c2a98583004600441ca86e5091a121c31481731d2e03bc0928e4b053608dc269885e826314d40984553872252342a983e70cea0efc1e68cab0a9519d62a983e70722523433a8caf0a9519d62a983e7072252346a7854a8aa70e44a4685530b2e152e1c983950a95165e1c885971d263a741de8ea68b2f0e442cb83c907aa408a2cbc39120560f0c82345538722353c65b455186c65092287c3af11450af64ef8439086e42e2120c52726dd071e03c81a501f70af41c88393072a03ec1ad85590a8a153c1de8de91bd6145207dc2bd072203ec2a8850f089a156c0e383bf1bd103ee15e8391048211342ad80fb077e37aa2a8c39107260e543b094670a9715442a38514857b0e441c983950cea113415e94670aa61524120850f0a290af62ac85450a9e372c6e490da834b01e41c882bd0a9606941f385970cae0f441ee82112049195e1f3839120420f5c10890488b2f01e41f383c5077e0f2c108902c87cf195c1c88756834b152c03c83bb0afa15d41c883e7034a0f5437683bd07a6165c3688ea50eba3a7a368c3d3077a079c2c18575072203ac07286dd041e080479c8ee920ca400421d803520c21b4411482370c56417a368c25500ae15f41c885870f724f3c2df878520c6194439986f503920b0c36846dd877a0f4c36e83911f8a21647e646dd81ca03ac1e983bd03ce0e4401d859f04223ce4774808d04661aa66f092b48b2f0f9c03c81a507a60ef41ea854b07223a74105c21120a906961f3854b057a01e41c881a50416411c1e183c11d4e41bc10782090002402407285970fd23cea105c2bd00f20eec2ba8391041603ac227935b0d520f0c759870b233a3ab407084411ca91aa604d88170f3a2224787807907760af42ba839120a61c2c8ce86592099113e1ed8e2a84170af42a580790b0615f42ba83910b0e1aa4105879d11123c3c998860f084224a477283c30782091c726820f1de1082e2a5852302c633744b582f7031906960f38543106a1e54860820b1c7e205c3da8f0f0062026c2cd860f085e0e743fb876b034a000492e895f035608dc48e43e7857a113c81a8391204240ac03c83bb0aea0f9c07580e11d223cb41e7902d0e164674220903087cf0af42279035072240848158079077615f42ba83e71d220f3c3ae902c87cf113c15e807700f21b74817889707ce1e6244bc2bd089e1b74817807900ee3b7c11b854b0a46337442f854310720f9e40283e690bf160c2be85750b0e24a46cd896a87cf198c1f346dd8b0615d430786291e1e105c443880d0a861aa2227c2bd00f2160c2ba839107261b7442f902507c23a3c075844f232618a2227c2bd00f210bc227485f8dba0e4403c902310b240a236ec07907921b7474c80e508723cca36ec079078e0f2436e8e9501ca10e479846dd80f2152c36e88598aea0eec2be875d8e1617c2227c0230032004400f844f08aa444a36ec3c707923a4c10890368a9701e41dd80190022022c15e807907221b742a587578dae3a3c1e28e908daf0f441df8e9a8a970eec2be85750722152c7538e911d663a6c1e086d68a970eec2be857507221d5c1de83d31d3a3a942a58e9e8eaf0eec2be857507223a647498e8f078e152c74a46dd857a01e41dd857d0aea0e443ab86dd106a195c2a183d507920f8481490230a96409232bc3d90cad1b7603c879521821b7440b8f0f0136183c217807d11f11d5e03c807d12051b7603c83bb0afa15d41c886dd0416195c81a9021079e40ac36bd35b0a971c2c2fb42bd80f21b5c078854b12060af403e80110046007c00c911312060eec2c1857d0aea17d4314861b0bbe3aea15ec6d70a9601e429582bd10b2240c22685830aea0e4c07780e90866183c31585df0cd209ec14286351292476c4d7454b81e21b5c03c83bb0b0615f42ba801907261d5c507926112d603bc42f867b0f6a221c3b9889913d614ac2a5843319ee18ac6a1875d112d22662c1857d0aea161c20b8ad3125218a46cd489785da44ea42fc5830afa15d401180190022161c00f885f2226225c44387731c7e2b4c084892906a206ac6d890de912f160c2be85750b0e3c3c998860f1b3624a242fc393072a14ac24784330212183c371c6e31c7d1d5e36b889710be38fc3ce88890f6a19ec1a58163004600640088395003e0a6c092848f0a561d5a44bc6d70222217e17d896a8fdf50ac56946d780f20eec23486d7106a4304787860f01de1f7e1c994648daf113403c86a189a6150a330c8350a85140685e918c8903148c3ef8f0e88fb216c334435b8aae15642a2854f1c06381486d41c79bda156c70940fba946385203cc079038e139407d41c781220d6c50c81c70fde01e401180190022007c23e852b2226082c42c84810a020044011801f0032444c50c85830aea03c473386290c3618e48404501a7c6175c30d86390cd112060e380110046007c00c80910a56444c105888f0a0213fc1ad8a1900f213a435084dd1ede27f44c58df50dae252223ec09106b6286403c866109d21a8426e8fe313f90d6e04880790696120427486a109ba))) (q (ReplayFast.packedGroup 6 0x1cee0e389f500f21d7402c85830aea18a44fe84cb089a150441a879515a624c426585830afa03bc47b4395944a071c47040598b0615f4324818500f201641c3c75d02621d6202cc0790eba04c42658391072a03a407880ef00b21c1429a8cbf0975016638e81730b0615d41c88f4520ba40f475c8ef900b202347e09093070e32c43144387a07a00bc1c8905d02e60e1c01180190a6a1cec0a190951f46211c25087fb11364462265c0790eba15f42ba83911cce04c43ff81730996266c0c287b88997399c0b980790eba116426581310aea1c742c18379199222ec0ae90db196205dc4e286290eb2246484244cb80f21d74098817313aa14d439b89c9099641da664c173038e276a661c459289103261c9852f019210b23ffc3ff0ffe0ff22cec61f0b39233e29788ce997f01e43ae81310722008c00c83950e0a12f4365814093cb236c4608983867e340a4bec51d197d255e4c19428826325f46618131118f332446389e5067e0d144ab49e599f251f44f289a0918f071c28d85f7118e32de22c8cb699f30e4c060852f086610b4307844d199d25f6661802300320bbc4be413189be04c24bec14112fa0e441ca85350d72131267bc51b28a525f622c897d199326ec5028cc9130744cc42e497d8a36150441990bd231e260c1ae897c99870be46614cf5a8e6236a661c023030a00440928cf525b213e41ca8cc3091133d60088023024a1bf4378848c9307463c47389828fd3071c3f488c1067e51f2676c35512d5253e8c688a7914e071c4a74ce5838e281266ac39119aa4d6c1e08cdf879e3a4266ac3912042113c8244cc186f2063265bc4cd196e50a24f2c35d19822794666c4cd025e35ba664d42914092af655e8cc589aa14fa55ec33f1a2d287e1ae8d1692e74f7441a4871838e0cf426a8abd0a7e25cc41a883f0f2a1dd40b58cc5013621c246ac8d5038e287a662c1c7067a05ac4fa8db9014e264c498837b21a64ff2514c1211451330e0118011072a0be438486fd024a123c27c92d89983146c28c89f4997f14f465cd11126ed32de899853c9963057429790da995f14ac2474cab86ce513250ac4d528a5283e22889a093fb147428c88c0939f114c2058e36935f0014938496b817e43a249fc07d02b524a6a14812f2249233e060842c8ebb233c4d7875d127d233e3ae88cf139e160c2be85750b0e0ce419d896b129224a24e7c75d119e06144e749eb88a64cba4e7ca0f135e1d744678a15274e1f843f190bd2182340c4f580c110e2273c0b984df285227f2507c9af0eba233c507896b142a2b546554cad8eea4e9a655cd0313d6328e0608d24941f283c4d7875d119e160c2be85750b0e4e9c3f190c1194624a405f8a1507261a044178d030e46145c4f5860f0865328e4d78a0f274e1f8c86093851429327e78790ed2681326e9a18af991261e9c8c64ad5a1924e9a568d3a7219232fa514c3950a5a507250cc52f018205e24ffc3391ae10b8e1ca82e293df0ddc87e498b867e35c24a4c0bf1a4924fe0c288ce923b4bac97747c38f8605a248cd03508423bd2311c8c111b6160c2ba8011003e032c31888a32662188c44390451e02203420e8542921f0cfc6dc4903a03a07bc7624661838e27d42c185750022007c06586311262029c5698ee31e021e5420d866091f317749d848f7a1d2193245bc12f118d226607d84e50f71225e10287f490ff049c34a84c090bf049c85647e9838e22da3b0c533242d152e06b8f4c8a53083c0de44038806110421b8f248807403c21c8f2680f301e438e80190a9601e42999217080615f42ba83910e8e17c42f9808907fd0af60ae8529083101e62c1857d0c9205cc3f4885f00f2277c4e2863908a637ec15e407990be05cc20187e907220ffc3f485830afa192403c89f5144a114c31c8dfb1bf21d8203cc079031621fc2f78187116e0a1444f487f8aea15f43ff485f82e61fa412085750b0618ac293839310b3030c21647618ec2421a3f4c5830aea1fa423286288fd300643f4854ba48a152a3f4c00506620c7c0c58467048a266c141891888070e443f493e508051fa60b989db00f2061c45d47c5803249123dcc9db038e22ea376c45313890af637683910ec2421c15e906c8ddb0e446fc82bd1bb91b9630d861d123919d60fb81e92029195e29884bc8bef22dc0e389ba850f08cc143823084170dbc8da41738dda195c372820b02e60eec33a857d0aea17da32bc20b02e60eec00c8011077e0f443768657011517de108870d0bed1d760e38a148dcb1bb437245998b32520a372c39128cd19d61c88675204a0f74810467587960f14816420b84161bb43728173042219d23abc0e51e751c2e11a832a8deb03ac773420b8722408c37281730dda411c1e9820a8ddb03c40b942878f8a0a1a372c17307760064008808a8dbb03ac12346d184663bda33ac67520560f048374675878e0ef481b4173872205cc2cb83bb0aea15f42f8870d28d9165ea0483cd07c60f6481245538a6a1452264c3bf07963a521f3c03b10fd05ce1dd857d07220f9c0b9940b0cea3ad20b9c3e702e60e441dd857d077e0f5c33a8e9e87cf05cc2a985830aea0e441f38597077e132437289eb0c52285430d8ea08b2f1b941dd85970aa611a21f3c5750afa0eec36e839128163ad42f88583072a1b9424384f90c523adc36883e68dbb) (q (ReplayFast.packedGroup 6 0x2d32156c47309b6121a0e3c37122f102e600880b327ed02be00880b9015d05ce00885a927cd04c600691f281c7038c0988eef08363b82098c41f084240aa071d0711dee107481c40798fc24e9a02cc4590a8500661af84590c7233aa008c01900f20af43ae81310a5a1c740ae90db0a6a1c1402c854d08b2150c41a90c1106642f40e38011134e268447383091a0626ea008c01900f20af43ae81310a5a1c740ae90db0a6a1c1422c8543106642f4008835d030250a406680d712860a0c994892280b3006403c82bd0eba04c40e380e3133601644ea4079838e063444c807880b31c740ae82bd0a5a436c3ae853509aa01644e4854301f744cca1440e380321c740e3817301f61d740c6813102ba038a00cc01905c6136c3ae81c7098e13740c680590a8620cc445932706b50166226805905590d6e00c82e3038e136c3ae84dd098e27044ef835d08aa150c41f877506f60cfc51242e3838e05cc03c875d031a0b8c090835b138225dc4ef83390a9a27e428c8e27274d0d6e0e38079031a1d740b980190722266c2a689a1141e14641ad942087230dac171812100f21d740b983910a6e1f84419857d287a25622bec54d2162146496b895e8a6f42f444590ad10fe1cba1c9c51b067e008e68b853e8033071c00880190eee131c011875d031a14dc0ae852d21b60e4c1938331019a035c13789428047139407d89c880331ddc00c875d09ce139407d89d51fc6277a00cc0230032050c0e38539031a14dc0ae852d21b615f451488c68afb071c2be83910b0e1d4c3678deb1abe12847244777838e01e43ae818d05c60484463473f86be4f4a39dc5330e7915362318058872b0cf4977435b838e18e44e041c7830a153439d818b0eba071c2a0883311160d6c1ca934310aa229a0e3c1c70e77062c3ae851b0a3a061446d41c7830a15340c5875d0a8220cc85e83710262004446a84d528a61cfc066873b0a6a1d1436581c68e7f0d6c00891db129d1cee3bb938719ca22da376c36b11ce13349b146e589aa25f21b4c36928e918b61b790fc8b0702fc1214575825a15420e3c8b1038e264a1adc18b0eba0d6c226862d0a3a160c2ba862b038e24c49b28ad3285e27d404d87de8cc319ec375462d830a228c1ad844d031633d43ae462386d6239a2fbc3710e7d10ae28e8c9c87272814504851b28050d6e1ad852b06b6160c2ba83930c5610aa2a7c0cd28050d6e1c285830aea18b42a6835b210915360c584590eb914ee070826e8a1f1db439344cb8662132a20cc3c707c23a3a1c3d41b00010ab6228845513890906066935e834b3f940f88fb681233a642a78ea4803f4e8c9a04011803e1d7422c801080b30e4c467401f80221134733801f0a4e0904a028418803f0164272801108ae1bb4008c53b0122399c02c80110726007c0d282bd055a032c2328f02834b06940488059098e1d741c38543106a430428785f7050624c21c3c1a51cce0e1c29d80910726153429780c1086515360ae875d0e3a0d6c842852d21b614d40778d25118d143e0e3850e870f14ec0d280911cce016439b86230a9a0e1a311c71d21b6000c1ad80190726188a29dc0910a75153e1e08ebc8a77160c2ba862a855b1c74299854f0b0615d4315839321b610cc1ad8002834b061473380910e3a01642c1857500320e4c15681a50e9618ac29d90db00060d6c311d245085514ee3ae84c70a5614ec45188c11076236a29dc52b0a2e1d7426381c7126227d44b9853a86b71b94498861f13e9069604885830aea18ac0c28059098e0d6c292852b034a1d721adc35b03161d721adc091055a399c38e90db030a01642638019072649146ba81a4855b399c299875d0e6e06140488059098e06942c18e670a661d7409880590a6a13b404885750726118c3158d7481c714b486d853509d9032621887ab0e15024604880c91cce0d540ae871d0b0615f42c3864d06ee087c19a80e3017e05e4692824301d209a487482ad03a22a52071c35502ba160c2ba852f0c52038a064c09106aa160c2be864d12d603242c185750c51080e05f817881230d6c0c6873b069e087c73383770cc20d6c3ae81310e3a016426386350b0615f42ba83910122188c20085f30f72030c0708269040618a467747b98bae0d3c124860f0a86512c334462381ca0d3c10f862281230d3c10f83770eba04c438e857d0aea17c40488cd501ca188e075862304d11cee2c1857d0c9919862c1857d0e761934733837706b61d7423189fd00b2131c29e8835107e43043ba866081c7087c19a857d0aea008c00c80110b0e092412280e304d249c40e881ab0531198610f89fd0b0615d431487b90bee27949dd81c7067a03341428db904d219840e889928f73087c1a780ef04911cee1ad87c51cce1d74098871d00b213b429a90db0a5611a2048c8bb0122276a330c89f038e2422311c57d0aea0064008804901e6090c100927086b70d6c02c44cb800a09120d2c6610c4501662c1857d0c921cec02c84cb00f21d740b980190bee49140d2846313fa1fa403c875d0262235438e887111b506964ed81a511751cee02c84cb02e61cec3dc846311751ee639d84cb02e6071c23189da8e77160c2be8649070a016403c875d026223542c185750c521cec46d88c10c361354849473b80f21d7402c89fd099611340e389f50e760d3c2a089731261) (ReplayFast.packedGroup 6 0x4af4256423d847a08fc19a457d83de3f422b5cae10df634e22b4c237015915969fa842e8ac71aec49c406d80da45522a6c6030b9a0d6a126c531049914f69e6853c812f181404b8414802300446c7453780223542294c011277d045e00881168a230044343450f8022348a261c0110d1912d60088d46886b0044361443380221a9a218c0110ad110a600893e68837004489843eb80224c921d9c01123a10e4600891c286b700442c5402580220092196c32d1e8610e482c432d886e10ec79b4327808214a2171c51b0a1d09ce8ae88648497146c64e423981fa448a0fcc87d233d07b619f8d191b5107860f0861d0c362ca20f0cbef0c3e2cc20dfc6ff247505562e482091b89013e00281f703e2358a014c0290c7e013a06fd13705da18ca02ec00500ba07846bb405d846a08cc678402980ba001406f8d731be636dc2cf80290452055465e83d503ea4a8c21480511bae48446ca415586620c7c00280eb048500a602e80df1b6e37cc02781f900ba037c0278155005200146b981f5197a079c0f48d950ac63dea0aac05d01be36dc0028d730b3e00ec0f6804f0e421c7c27f850d00520554318841719a61fdc3b581a70536121c381869282ab13fc286937c81bf07b402780050cce00040fb88811b5e001400087210e3a037c65a83db02aa08a43178d61230e105c1278dfd19a61fb488a8651109a10d41f58e010dee08e20aac3db000a000401d87210e3a055441e84170f561ec48ae81bf0c5219448af884d049e169c21a8dfd198e0fac6f7870f0471037e06f80050662144418f84ff0495037e06f8b8e849710b42b541ed80ba07b433186651be508e670085d31b1907e61e880291c1107b63e38df683c308dc66d41cd83d207d4654405d80ba013a076c63d0c722ee2064c63d2939017638e870d070a1d42027c0ed1c52013c12581e7000a360427f850d03d2369c2e4832c809f03b4714804f1bd601740648711072238520a3c2110bf1032602e80ed1c5217e40768e29009e37ac108948e80bb03b4714804f1bd61c7402e849303da03246d38207028e2c0ca528afe819300440278deb01da38a402e81ed0e421c7c38e81cd1c86170c064858b03c227720f6c6fb0e22392424b8e1483c3124c38f871d0d9e52944e840c98b8600146c087210b42372c0648e38839b18d40e08331064e1c74135949e80bb03b4714804f1bd607840e68e430b720174400927303da4a7c6d341ed8a0e14340f6405da3960e9c6d3805d0772357a0e6c01103c203b4714804f1bd600146c087210e3e141c28685c3039a23d42c5858d1b9610cc3fd91cb1b4e07b61dc84c50df6174a0e6c005039a36020f0c0ed1c52013c6f580051b022bec0e6c2070422369c66891cb005a1e02076c537009e37ac0768e15079616cc0028d810e3e141c38e850d039a369c2e781e110f60b6c94b86f10db23344723849303f24c1490e885683c30044390804f1bd603b470a81cd1b4e173c0cd83cb0bae141c2868e490976125c3708c5f0d0e1c4a0e6c3cb000a36042c981ed00be073472493e1243a48e20e6c05f000a36040f683cb0b66164c2e594a70db651dc0e6884b0586469c17140ed809e37ac1d980ed0dfa174c6d3835b009e37aca5385cb0a6d03b60278deb01da33441e780051b0200b4724835b0b66164c2eb838b03221c7411c8da703c24784305841b058609cc76b94a11c721edc939869d0d2e45742b68c6f0c2e20f220dc04f1bd60f3c0028d81005a16cc2c9871d083612d43518431260a46a48d144b5a9421a7460b44318452175c30586db079e00146c0802d0b66164c1c581910d461a6498287fb22ba49d40d38617053633a471c441b8e3a31bc34f8c1484e700146c08721230e08a466c8dca8473013c6f58011079e00146c085930bae1c7c0f091e10c1619743318e430df238e20f0c3cf000a3604029802d252503b61ad841b01da081416c91f5240103b60278deb1b4e0d6c0028d810e420cc418f84b50cba390c6e582731c0a03b467f82430472078411884170f56159421844b5809e0ecc6f5441b9c92013c6f585070a1a357c26284a10836369c1d988488837013c6f5820515f60ece1e08dca86b700140fb8d80809f00146c0804f06b638a40f6841a86b7013c12581e709fe14342e3832da3fa123a027c32d1c2a372c25a835b19a2013c26183b31abd130e26180051b0200ec96d44c3800a36042cf877b08674454928404f86b6334425a80051b02372c1968e15086638a48fb8d5f009e4a8c11a8e39065a385438885c721a910ce3338e0486b710cc2618e2884e700146c0827306b512d66e584b51c520f6c66884c3898614de32e8e42896b00146c08dcb0b3e00ec1968e150b8e1c442198cd107aa38148548e390e161ec48af839d084203bc67f44338b8e0cb470a84ff0a1a019c10887d723fe123a196c4331c92141c193832d0a1a131c6e584b51abe12fc24d8ca11b4e0ba41648c1107ae0f6471480d319a112d62198e49096a4b8471444b5800a36046e585b10dc20f5c8ca85e1109910ce2e8843323663342219c6ab1abe12d40a78e14883748446d34391877e372a1adc0eb19fd0b8e2e5871f0e3a43bc36c8493074e0f2c37d8e28857b15bc367424b83ce00146c081f503d233442b18da68473372c71c80051b020cc4288831f09fe33fc12584330472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c00e82fb05ea1c1c3848213011203ac39e87df06ba1ddc1bd87e321821f1c3cd898e8fbf008400b8141009e066448a8979132e04b42698ed104663dca39ec04f0e7a26aa00ec18f0aee162400e86928dab1464662401d8456061c0c7804f05da0ae41598a19003a26c44bc89ab133a135409683630a32114429e401d831e0acc11582b914320bb40c3867b001e005c010801d278e1b544928a1115a2444a36ac35d06f61f843f190bd21821b543e3c51b1b510d1e9d287e08457063c11585770b120bb417a86928457013c0c7867b0fbe0d1c9e8822b05f6234450d87c713191fee7dc837a8457013c0c785770b1208ac34943479362245445989b705f60bd41a3852312aa25e466e81110516441a3efc18f0cf6013c2bb85890db61a4c17687df116626dc3da89790fd34f0443e47dfa7a20d741bd87e10fc642f486087df231e22b23efc67b0f6a1b523e3cfb91b711c3e26886a30dcd165e8f391a1268113ce75c8fa302963daa14ac53109b615720c7c4f3031e0a544958597030e234450d852306ba039c11b942c8b2f0d745058a1b062b18746714295831e013c14a83150602061c279877706ba063c0ce93a70fc21f8c3f390bd218220342cb8181019a1e0c8c6894a8b2f06643e28967124a1c3c8cf93310b2e03044f347c589aa1f0e28d853e862b0a541a98314852b013c0c6829505da13cc9e88d71274e1f843f190bd0f2a1b548c788ad12fe1c1671f86d78212430a36ad18f131d0d962688928852b13cc3bb8021001e0494027818d031e430c14a86d50e090a5614a83651252247a36ad0c30dae044436a86f3898e123236bcd7112c11b560cd819912521b540ad807704261b5c3ca86f28daf430c2bf857715a605944f0809b0d0e17c236ac78f0fca4e9a279c18f009e003c00b8021033226c448a84f31356061c45983470daa0bb44aa81250222430c4d18143025e13447a8815704664b943c646d5802e00840a08979025a26c429286d502120ab44bc89a30dae46446b346d592f226c42bf85890332430c36a89a30dae26dc35187a10a463ddc3ca8233285d13ce4d884d5136e146ca29853f12f220d417690c1105e255218ac19f03320484160418f809e0bec17a84950f8624544aa8979051626ac1b1812d031a463c3d087a30f4e1e3c3e9881d05960d040f3818f0a5a1ee44d18ccd099a13cc277815902ae0c549c484a50056043410c91d28f870bec3bb82f5092a013c0c6879b1ae225fc29687b988e6137c243479b85f61ddc3c0cdb90fc242f4486477786720cec488473d92ce261c1ae83391a691c569bb88a48bc722f49bb895a89ff183c67143659256134448f417582ea0cd2162cfd7072908ae24a818c842f0d24a3e41cd8692187439e404f86fa013a042c25904ae3ca202ec7a1231d013e042804f00ba0614010800f024a15dc2c4869309fe1434247405d810a0bf41c2805d039a238a02ec085070a013c24a82fd05e601740e6c19b0332369c0f48d8080bb1c5438e819911da241c48588ff11e20d1428d828b06ca36041158235055642da027c2f905ee013c2bf85770be5013e04285850aee18ac17b82eb05f2062c0c2804f00ba2284492914b12562854489404f8136066c0cc818b030a03ac162804f039a35ca042c217033a005c0cf8381010a0cd22cbc237046a3b6a10bc381070a1ddc2bb819b001e067400b8589033e066419a815d00924e7c2cb818b0136085c162821305ee178c0cc8d7f1c8a08d435342c5913a241c48288ff0a46205c26a9366842f0574007801705fa0bcc17c889d120e238c16288f111da0d1c38b8817042e0d9c3cd477781560e04875475d9f6a07c47ee47538a4648c4787473d88be333a387ca0b12ce1a0450846f997ba493a370d12b02de464a24ac495030e062c37c8021001e0494387811112aa139c37e833d12c250a485e87e10dc225542b18db912a51be624a818b030e1d1c39e88a90df222ca39ec11112aa25d4397c33d216512560c3818b0042003c09284950e1f22a445984e706721bf4382cd7111851be619c84e70e8e15249d38d7111ba1f849d288c2892b061c0c58021001e049424a86f9136e148c71f85250f2642f438287470ece26f433d836b1f9e51344d1470589ce1bf436b89a30ac6239c1b589bc8df30d741a1801700421be427386fd1402050ca14812f289a1e847a985210f2a133c4f8816513ae026c34346fd8a4a11cc24446f986ba16c237bc52509ce157224ac95512de149471f8793217a50a44b084951f9d1bce3f193a68dc30e544ba46d988c2157236bd3fb12f11b3e20592f08d870d0c98146c191121dd4a1e46b78a6a4dfa353c92b12221a0449642959222044445041738de617ca062c43522e502d61b9821f04de05741aa833505260a540b980b5018a009234cc4532149165e0af8161004a1ebc9bc442984de10a413444c98b2e4f6436b84c91d1d15361ad854d0b860ff234bd1211c7d1a366be817e8d0f149488f84e50a16122231fc5cd08ce454a318c33f143d185e35b86472889182e85f918c8bc3133429f45d38d8e1b041ad45d1899a23ea0b9c21f04d243a40b982428b730cf43e183948b6714d439e45b18672148c9814593a24a05fa27ac4f50949162e3ca90c11c7e43643924587a1064632256c339274d08fe1dc885107f907ae01681eb00a2) (ReplayFast.packedGroup 6 0x419244fc3db079e40a234ec38d071e1f6a251c4ef0d3a128a44ecf1b02c9226e1a58cce8ecf14ac3b387b50212221c6f292089133011c960447d88fa2212440c7490bed21fe3a3873a8fff095402b81c8840308043ff48578b4e18141ad400f801e215a426c00f10991f7e00787de833f003c0cf40c5801e03122e9c00f0ba51536007854c816b003c05a40af801e02ba05cc00f0171045e00781168a23003c288450f801e143a261c00f098510d600784348867003c219441b801e106a1f5c00f07d50d6e007835a804b003c012419d847a06ea02dc05b24bd013e0fa8e8c803b07bc73f400f803a0a04007401d809e220400e4199876a0c12027c04f11e6220414188e2809f241c0ce8199009e21fc1a7809b048a183c0c28d8711392206114800e90ff06740cc928b009d152e31e854a8d270234349487b8c36039a438c35123dd16e61bb85b890bf11cc26d84be90af1444426c52d08363f3a425c1b3002121261499346908f04d43d5483d8a0a140c8c98da1225520ee28f840b09ed20063408e8309691ffe02092b087eb15541fa90d68fbf057c1f594388f8f13343bfc45912f91dde291873d997242c239ac35d0d191c563f0943c8e0b186c6c346f98f4242f48608833271e19942a0444f867a1f843f190bd0f2a42b40a68168847b001411e432187a6113a16fc32105bd15f60029276852b149414a42ad80a215f2126c4db049908e629282ac8087010c11c41a98b3e06a2198c3230661158e00292ac89971d1c2b14097884e025a193c5a5064d0c7e18f84ca8c1b18943064585800a36022b6c373273512d61a09384892b001470b42af800a0aba198c33109690e6e22a86a0833f14d42e9874083370dc43a4827082a7146ca0b851d147214e406081851a4a2bdc572835d06721a346b88127025a2c3c575815316321adc0c7c7590769054e28d94170a3a28e40c28af706ba03046928ae5287a02169ac87e0802f1404419400f8b0a005c0074021810a3d3412a901e802f0d3c1cd400f8b0a005ca068355033e0664123809b281a0d5445989b7102e1e74444819d216a054c291882f13621ed433d8bdd106a12544d588b3001e008409285d11346137c2464017833616142b6860f033206742c1839b06a2054c13e8199033a160c00b818f1296251478788870ee61c522b6c60f0b0a15b404d89b71b0e02fc459456d8c1e16140ce819904860d541a889b711661d4c4aa419b8ada16140cd819d03321be41a786fd8d4e082a37cc199033a160c45989b70df21bf43ce899d1112030c9bd8f0e8dfb0d2c3bf86f98a4606740cc881719ba026c86e89548adb16140ce81990b06063c0cc819d0b060cf49d387e10fc61f9c85e879517ba20342b6851d215a42bc0a6853e8d530ddc19a46a781c2090a2c1c3550b0516160278915003a0a1447145778e7a4e9a1cdc5850aee06740cc824307365032349c0330d511a0e290942c8cff07a40fb90188bc70a2c9ca45b98a661d0a2c4c33d0a4205a22bfc63b1c7515b600b8a1082a7054c4aa441f8d0619fc2b641f38a3633320cfc0171981054e00b818f12ce25bc0a981f3033e20cc41a90bd0f2a430485787c7021219ec2bf942912c1067e2c4819f0cf6107c3e34589801e0084092419f83e6147419e819f0b1205aa0cfc1f3033e16263c990bd0afe17444b0457f88e6137c7e786bf09f2217c25f419f867a107c0cf8f0e883f1f7c444419f8a3a17444b090cd0a56067c2f141f392a60d6428e833d0ff636e4073942d0cf61f8c307809b0f2a42bc08481f3239e256a0f9c33d03321fbc37c8910833f107c2a04153831e25bc1ae86a6802f16e426d8017033e1a5438285b8802f16e42bb800f004216243498735031e16e40cf86950a6215fc2bb8017004211cc25f812702820bb416b85f306ba0bb438e833d033606740cc837b0fc61f943ca878f0dfa04249378e3f02a607cc4834735831e16e419e835d06f61f8c3ca873514421fec36b8e3e8e6b063c2dc833d06f61f8429893a48e0b125417784950a62005c29284730d1e3f3c89b84be8de30dec3fd87e30cf61e54382419f833e16e40c7835d0a620cf423984bf024e1a3236bc67b0dad13fe9a2855c833f16e40c7819f092a0bec35c86f109fe0a1448344ff89fe0a1448544ff89fe0ac4861419f8b72063c19e819f0eee1b2c3c0898e833f16e40c78577001e00842c48693067a067c0cc87ff06ba0dec3fd87e30cf61e5439a82c08fff0ac415990c28eef0b1451046938d26049486146a78a460cf40cc837b0ff6039ca1687e3046e2f7435345b9831e1ddc2dc8523067a0d746b8930312c11f7e19e8cac8b7306740cc87df102e026c86e85b88fbf1e744448f0f0c1e06740cc90b50b730d7419e837b0fc643046b885b88ec31d1c3b04777831e2804364c33d1ae116e6418891e89ff0d7c19e819f0332148c3fd86c90b71063e46b833f09fe23443bb88dd06be063c48e88c2831f1ddc46e835f031e235c19f853109b611cc1bd8c990fc11dde3bb88c3031e14cc46b833f09b611cc9d387e1217a0d74346918f024e22b43cdc6cb097d1dde4c588d68e7b1f8485e888b0b2d1c2619f93a689ff063c24a828505f622720c7c8d7067e0664465818f06ba51f445e80c309fe091a0c7c18f114108ae887943a831f09fc44e801d833606640c7867b0456)) (q (ReplayFast.packedGroup 6 0xe2a0f6c68103d917f628d8717071e0e3440a87e10e121c5c28d869d10221e840c289bf099a463c4d2897b0a6a22ca211c389071e0e34211880b110a17f4393483d8a361c5c1c7838d107a3c742a0483d8a361c5c1c7838d06d61f6c44787a110be1cc2409c4590a1345fc993430d861a142431c845911491426186885d00f206144d68a13010b0214384430d90ba204c03c8509107a0c3450948a5914a22ba186c85d11620c342848813107a146451189f3030a26e403c88bf031e264245fc359237e50f41bd897106763414497430d90ba0614458830d137e14fc41991170a6a514c4bd88b39b4a18d445748b19026217445989a506ba0c3428c89e30182349445889629167061442e483d916601e441e89fa916720f403c8a1700f206144d6833f06ba1a34096818f1311142640980791166142445c883d13f6066c4d648b99406066c4dc45099172280c1ae8079142611642a185091066253488b8d570c6a0e2a45cc079117227ec45f81270d6d22fe1ae833f0d1922e628d830c909b1444208884c87170e2c1c684429167288c03c883d142d22c622c93b3287922be1c5838d08b2110a42ec8d9115e01e442e88cc915f01e446688ad8a362362452c80f0a85228e03c851b0a3e27a242ec717104520f61c6838f0e2e146c3ed88350f85208e1c7838d1e3d204e0978812861b0e3c1c6853f104620cc18688148a071164281422b8a3608ac4174823871e0e3401183131e3d204e409838b071e129440e883710b9204e03c88cd00f2204c240481f83860b3a240c1851359062688b844a80f3120403c818b134a20f44df81891332133c451881f104620143d4918f12f6132c1f289b290370e3c1c5881a8903136c240480386ce1422240c18b00f226e4401899f030e22d445284809007062c03c88cf00f2062c41e89bf0a4e06244cc8465114e26e44d986d709ae200c1f248a5831601e40c48457133122869a0885f8876479a41ec0790312062c4cc850787160e3422b85068e9b38fc2918f2080f301e40c4874d030e22e41ae88db067a0dec4e387e313b21b5e86087951c7e1b5c3da474d8712115c3a6883d0ab640ac26b8078907b01e422b874d09ae0e2481e474d8aae15643a643e587120e2c2ed845707c91d76298885e8e9b0e2481a4079831201e44e98a1d030e234c2918717071e0e343ae935280f3061c273874d0a4a229c03c474d88ca1d3203cc18700f2231c5114079830e06244508079107a22e2450c189107a276203cc52300f120f622b8502872343e430483908a070e2c1c685028d8714843614079867e0e341c7871900f1206e34e93089027228c8c294288ecf114c221448187120e34240450981ae14223a6c74d0ece236440d88130e32288a40dc533067a35c450184731151204e290833d11651d9e4f9874d915a06243a6861b0e2e270c3aec38f07160e3422b87db10221964221474d871e0e349a946a58ece19ec68384fd0c1e1a948c946e18cf61c9c3078d068a130e2c1c691470301140e28192068a0f4c9c281c63910250d1e3b884428313119c3a6834709ca0624292855d0a06141429985070a46147c4504507915e06241a384e50e9a14942ae8533140e04bc38b881b06ba22c20c4c8af031204b40978981068e13943a685250aba1d744a088a50a12141c38b838f071a148c1a588150f26337441e896313c6434c569892083130dac395874d0e2e47a440d87a70a46224c45f834709ca47a4457874d0e2e0dac40d85230a3e145c2ae85030a0a23743d3889324b2062437088d1133d237646286e113c523464ff89ed1a022572457c3470529206e1c7838d09ee1ea40bf474d868e1d34501846705291d363a58a230a660d1c2728467242d1d2e09784a38c7238ea1a3c81b0e96288c38c83471406128c50e874d137227fc66b897105de26421a3c81b068e062c4dc434790361d2c511853109ca23441a383948e97206c3a587471372287446d88af1405236ea1484d10f46207445148af903622bc468c18711b122be239881b0e9626e429984e5067a22a69d387e1217a0d74346918f024e1e6c4c846f186ba1bc240dc18b1151128e1c584d10946206a454c8a9115e23440c388df067e13942a48d71118a11cc64c88d78fc21c2246ac0892621234645788cf830e22d2457c717071e0e34291834b102a1f6c3c987e110fa1e8471f8725021219ec1c288af025e4e9c86189a4915f47a40bf835d137d22a638b838f071a22a4291834b00f2148c3a3874b0e2e26cc457881b871e0e3426887db1036228a457c5250e96148c38b838f071a269440a87931c7e04249b848a98e5622bc0c388a8915f14cc272818706ba0cfc6b8868d118a049c096920f0d9622ba465c6cb241d231e46f88c38a4622da460c60f22111b6629386d8917f4c9c46f48bda2c622fa45dc717071e0e3440a87db10fa223c6d486df0e5922de19f871711670e3c1c68079902a01e2458c18b137d22b6291851f117d22a645a874b11bd120630d8480914f14cc3a3855c90431a8c1b1813b11d5128e2518821287d22960c388c491470e3c1c5812f09491d76233838d0eba0e3c38b87db0a3e148c28b80d70716157428185050a6646343d287710896190c450c9f70dc2237a3aec7a123190b261a691c683d70b240f546758cea1d7211dc23b055d227e44f90410786) (q (ReplayFast.packedGroup 6 0x230c2c78628919b231c83c865d2101231e32c866320f51ece0af87b2918b38d412348c3849216a412148bf8ed21b3245ec51b0a322eba153c28b02220a9a45dc3e307ae3a4215fd163057e44aa45cc017216122de09f813d016d16ce2e985b2916b046c89548b38d22458a458c473097601c4907466fa2d619bc8c446c5a17a235a05bc6c5016e0092457c22304911aa638e821f0d5122b69089008853315bc2b985710532465a3a1c5bf0b3e07aa2b3c5670e8522ae09f813d0049213614682e88d9b189c312835a8d8b213401246898d9a1b14344471385721c4a454c0051be122969ad832119be4082451cbdb18b24d2462d45e58bca17a41ad489fa54e121a048c89f01211836304860c909b0ecc8eb447b803611ec734483d9c1a355241dc3ab07fd013e0278fb6905b4ddc5f9482988c213941ff4827867a0ce4536482385260092359c6b30a1d048623b8120903718f434c467786e64cd2170c2e10cee4602408c5731ee1203e1d78a48900b1c543af48038a36150488793308f831e7c8c647a98c3618745aa476d88c21394683474d86be0d6461346858d0a21843a647698e3e45b2357c66d0d5e107e416874c80f301e420f400780f2001a3b2c0790ed11d6e03c875a8ebf01e4414474d80f2209a38ac0790ec91bce03c875e8dc344a420046c189d6229a223c409088d1af688794488c87190c55546b5868a51f234ec51d15591a3637087248cf324346124643905e29b2305ca7d19ba2f2a2e8c2eb16f10e3626a851b071913de066820a84a31e843d187630fa60942240c63d01ae46348a28698859b0b348c74479843e4ccc3c18635019a1a621c7c64311290e363b6882e87171164a3940cf80aa033c07bc795218203da0fec36708b2035c9dc40f780f20d2c2918e3f02d6340c07b80312549048608c912a80f304840fe851d0716208c29f8717106620d485e879500f226e466e918f12e20bac4c8438b83fa0e3438b838f1022280c24081fd024214741c5438f899a07f21c6c1fd099a04841c6838f03fa14743ee888708f21bcc33d87b5140611cc34e8835098e44ac3054479824207f428e869d106a0e341c784f70f3a12040848479215e174426a88b91439182e56b89f2890307f424081210a3a0e3c1c68a230e2e0d2c23c84f70fba1a7441181090f3a221c41a84c702d61ed43938541013636f433d860f089a36d44fb45078a6a0c5c18e87430c12067a03cc3790242058c03c818c890307f4090851d071e0e349ba811c88471a3c8b543958d7a1ad41ad41fd80f2108c4d6812103fa285c1ca87e1111601e40fe8802884701e40fe8a170e3204841c7838d090227a4290842309ee1e4c3d4918f19ba26241758968890301e424089fb142601e40fe8a170e3204841c7838d0a4613dc3d48622890301e429581fd142e120408493710a0e2732240c07903fa285c38c8a1308f304841c7838d0e99108e03c81fd0d82285a0fec07903fa284a1f2c4790cf10c3630591ae83fb01e40fe89ad118604820fec1210a461c5c03c838f071a07f4506819b13f61f6c3d08d0b05e626220fec1210a461c5c03c838f071a07f44c488150f260bac66e896883fb01e438b81210a4607f44fd84d10d46206a0fec1210a461c5c1c7838d264601e4186867b0d0225a409083e505d6262440b809b0db60d2c29187270c1e108c3e088311a06249c4f494592212366c8b581a1128e24044e681b700fa070c0fe44238e2e0484291838d071e13da1f2c079061a19ec090834b0a461e643ce880511121c9c30d89e922d6273426b83e4861b0484291834b0e4a21f41c6838f0e2e2052090c42300f21204506830d0242203a1c4c7590e81048621180790712285c29a88cd02ba14b438e84730a2a0c3426381210d964d840938715135a0d74346833f1425048638a842300f21204506830d09ae2734466852d26e201e42118481119a0484180480f89a227ea1c4c42300f2284c21180790902283438a89ad061a13444fd847309ae27341b5880f119a131c1c488bb067e228c346912b029e048474c8089060d203e395842300f223340c287548e2b01e4211818511991b061c7838d0e3220522fec35504051206211807914260e3c38b848113d220ec3ba87a9119a463c4c4818505de26b42568968890312042118079119a0c342638185143203044d6831706360d4c4b485fd01ae251c38a8a170d8227ec26789cd08c6484a38ac35d287a4c5c3f045fd80f2108c466848114320d4c4b48185135a0d740c090bd0e29112e8a2844a890301e421188cd09020d7421180790bfa27a4466812112d20c34263943d13fe1f844fd90bd111646344a386c110074c9c50b46c188e614b40ae871d0d721adc29a8d57097601c428a86450c8e21322fec0790846284c30d842300f2284c28f88cd024225a4281c6c1271d108e281830d09aa133446988c50846237c0cd88b5101e2362211c5030bfa0c3426688c509aa234c401845111b217f430d842290071c64239830d098e0e3c1c688bd0cf61a3c46c88ab068a4c8c39245fd8a0622b21c5c4590716200c31a8d571299140e2fe830d107a140c51184c7099a280c45c8473213214d44b883391151140e2fe850290bf118c42ec4fd0859140e0c28503137120f618685fd1023135450e480f8a3622da2fec83d0bfa0c321c5d0b1101e) (ReplayFast.packedGroup 6 0x24ac19d8b70927f32549988b6e926f0dcc0ae8355043e02fc6768769118610a2492c833106a24fc85e90c11a4a463c05f892491470dcc0ae8c5b11464cc45a5821f057724dc15d8582815f0dcc29690bd11164c5c2cb831b044a075c20d80af02f124fe4198835217a43048c78c0d181620bc5e3491381fe492247cc7091505113e19e844f274d03fe0c280fe9073042449f43e5906620d485e8795231e33745698b22848333745698b3081ff03fc120829703360f9455d851915be20d417c879519ba30021f2c3e515be20cc85e82f3231e2a0a1f2c36f11f242f498b918f043e0bcc41c40ff848214641f2892101fe107c424ca4f05020bc451c40ff8a320a5c07f841e88f311742ba441f9506285455b40ff869e2aec46f8adf0c6a20cc88b8699019a082c2c781d70fbe0fac35480ff10910f96120892107ca11e428c841f09aa514c41cc59d167911e628c8479083e135429f88350f2a2b4c1758b30883f16745b643e5852e107c1a7851908f216f417b8297043e146448984d528a6253429f8aeb0a6a114441c88370bba216c3b793b10dd61a5433d917b07ca18d42878669036a492a489c4590aea30ba2decbff142a2f3a20fc2eb083e13545ff847999722b7a20fc2c30a32124c29f8833106a20e441b91170f2a216c3b78cdd17fe30044b6840b08a211e446f8ae50c6a177422193b10dd619a42de841e8483090414b888d122623e485e918f05e6085c520491383360dbc10f82f912261ad453a4913a62e23e64198ade8dab04b41b1862084830a5c4a58961048225a426a845d1225090636a88370ede0d3c41a90f3043e135429a836f0a32514c12082eb05ee0e1451588f90e81090626a86d5106a43049a48833217a1c74120496192d61c7428c834f043e11642a08833106a42f4879861b0d6a463c0558a7105922a024a5c2970a32258426a8967106620d4860894b108225a24a5d0c126920d3c879894a92c325844b5c88d042e29324b4c4d50a321f14a29883521824cc49a48a4105d628fa4a5c21f06de4c5c4a582eb14e9090628c918f1a06186c5338309015609042b6496788ba150a4b1d317248d25861a7836f15be087c419883521e64c5c55c495f825a164a4aec4d3182d22f666e8b288c2b1a442464297852e185445e895d176211640cd8bad289220cc41a90bd2182257c8c78b8492bf066c5d68baf26920bac5bb495d917213c422c863d0b0d22f664d88bd19392556a2493591065251e5bb8cdd14b50a5e22e8296925f13545264923a2222b7a14bc2970c2a248c28c8541106a430441990bd125e06148c78955171924be1798614852f248c28c8541106642f44a38297098e14642a08833125e14d446f86cb12b718d44acd117217a102c221839f097613042358127102a0c4c0bf492f89aa24ba4a3c9230a32150441a90c1106642f430a8947030a253e28c894f231e25564208a54928f1854491818505d6251a14bc4d5052d251e28c8541106a43044aa894714c5255642086b514a5254e9089406929f514c5c6494da8a630c24a5d4531509251e4be8b7e928b0e6425d4943a8a62b9a4a0c61b0c3e2cf225ec519097a25f44208b7e83cb079425d492f8a321504419888b125e12049a08bc291f31a5447c492f8c7a32745e148c7990224ac63f48a986760cfc5ad485f8a56217a0cec5a90339113e28e844e86db199446342a786860a9a15dc2bb11510b261b682c8925b087c3c147fb867a1fea2a6c6030a9924ae28d8abc8d8b1b148c6491989aa0d741c9490d867e0cf4552473f89aa008a358c33d11291abe28e833d0045188608892628c2b116424986b1121a24ac45e892d06ba15044198835107e42f48608775231e50f44979419277a16dc39f86db21322dfc4998b77271e36a430a86210d5d1cfe358890d125622f4496892f06ba150441f8775287a246439f8b7e9233150441f877506ba252439f8bc112322c82498c61b271d24be45e8541107e1dd43848bc4925b22f42a0883f0eea21cc3848a62925724343588b93173a248628c8c9c921b09f435889210a32326c62340af909202ba358c6b106ba24ac45e8541106620fc85e8775121a50f44968709171a0bbc5bf492d8e1214e40c78b8c925709f4358d3c30d622e4c2a08833217a463c5c183b5173614e43ac86b505de2dd2493d3c30a8220cc85e891f106a43048c78925981a4cc459a491fa31e3012054c78501511ac69e189208c33247c5ee46138136349220fc66d0c32184c20f86b092471464490c0170a81247e0d58304923b2d2c54987ef188d246619d891589aa511a489c543069643fc41a49118c362dc2485c3af1901242626e920e920f171c25d4905a86a00020f5c5bf03d524060fd81ef203123fe0fd81f51fc9234e10f81d911a60b5247dc663210923de26984d517450ece1d982428583169c16048f59eb6052c7c248f3863e34aa2fdc371033d0a5e8c78b8a818f087c063821f0bf6074c2878297016d131629a8733098902d610581d7016923c626a8c7c91db0abc12145538e3a154a471c5a124f1238627c9224915f190445748df8a6a369246ed453184112f625e8a60915f22bc32644bd94c620bc52941e583ca12f246dc249118618a2424c13d109123661ec8cd891a71c7c366831e91a3087c1a792572211233e2b78f188b1f0dbc10f834f2212)))) (q (q (ReplayFast.packedGroup 6 0x133429f88350f2a20cc85e8ccd28a64e1c18480cd0b1e026c0b5947d150512f605481850a322b7c4198835217a1e548c7860a88bb0614149851901521174266853f106e1e3c25e46438a32133429f8835218220cc85e8297129d12f6266829728a6174452a811116e5117656f8833217a463422e42938526252492482eb052712f44b080a90526190c28c84cd0a7e20d486087951145190e28c89230fb50a4e25e80a90c860da428c84cd0a7e20cc85e821f069e0dd49c380cd04d2163c0eb83eb0fbe0a4c354464385e6146456f88350f2a43043a684510c8620b43728bf48c870bcc3218aac897b02a425e818511ae146435a829716e91ad628c82970d6a2e6a478c1090ba1235e5ca8017802e2b7a25ec0a90979228e4b49377260e2a4225ec5191146235c17984bc91af133429f88370f1e0a5c2e88b750222295a25ec4510a32133429f8297106a430425e48a395be14644198835217a1e543ed82f308a21d3426a918d114520b628c888d0c851f6e5458cdd17a91d364168aaa86d30da447887db0a3202a446b891f196e2d9419d874d1a6a309a46bc36911e21f6c28c80a9123e235c65b851916ca0cec1ae873f05de322a46bc0a90fb623c428c8cb717ee0d7446b491f8a3232dc48f492181f614fa48fc0bf06ba235c6928bf691af235ca1e48f18fb6146400c48d78fce203456f4855825e0562316c1d90c591f6e0548369124206146278519199a0c24a3e8c5a8ba31334974454f8aea301a22ed18f170d0da629c8369031a1464054845d0a9e3334184947d1575153e28c845d099a14fc41a90c10a9e21044a6454f8a321174266853f106a4304420879519ba235a22ecaaf15be20d4860884119190da60548539031a0da428c84cd0a7e20d44199117111611743ed43698a32153c22e8adf06d220d452e90c110aa203c556454f88f2174456f8833106a362c3ca82f30a9d174628c845d15be0da441a879519ba17423edc719081618e43968443093a1f6a46bc2eb180111e628c8479184a223453e48a396f225f452e48038cf61c3a3bac08301e5153e28c8cdd15a650c45b08b2b26d60bac59c434d9506200c520431586d6333214bc367199902a61a68973052e02a46ab84730a5a137c2618486815302a44b9854f069a228c18a90990ee90c5605489730a9e0a5c451834d062a0d741bd87e1217a0a0c4b7431586ba235c640831516b9235e17788d711e24b5a46bcbef015e235a451c29712e60d344518d570c8a18a2451c29712e6153c05488a2918f04b425148a3843e02fc1aa82490c1e247c1ae8ce311460ce45f7828521be2c22451cc1f267a32023bac33b06722ca21a6c0a90a9e1dd41a682970a72260446388a3050625ea4c0c35f13020cfc4958d351839260663e81db183d25d61ae89748eeb153c4b980a9130222a422c80a90eea153a4c0c297123f05742c1800521a62582478c0af0fc11dd650f88f08a9f0a5c054834d0a9e25cc3ba891f217a20cc9e190b08eeb1dd44bc454f869a02a4621854f168225ac622454f92e602fc1aa834d0152310c26a854f180a04b41b194530a2e46942c9454f869a02a414b8539031e24dc9e1854f188d243e9e194531809113e713890e80470cf428e835d089e008a4bfc33b067a291a4bdcb5916b62cdc1ac892a92f331141c58b4092ef43041d7497588b22452463cc4706ba231a4b9d249069b02a41a68971030a066c9f890b1106642f48c782f3184125c60c293f1193925ae3e2910f075d0d360c2845901520a5c9f88541106620d485e918f12d629ec60e86e517920d344b88b370716307a4b8d0f3183d25ae3ca896b05d643049f8897114d620bc5524971a1821b945f7883128e22ca24b5d3f105d625aa4b7d18f166d25b65e4937714f525ae5518cdd17d922f645e8a4691e315042a1851b11e116764b588030b3a2a0a4b5d47b167925a6534884117b1254660686b5178d24fe9218b34924b1e5408e4913811203ca477c63511bd228e3ac91e50c8a18a40c6483f963251cc567462986aa02fc874862910470d5410f80bf1185160e10f85828eeb0bbc4b0411f86e605741aa821f017e160c8748937104608f208cc11f023203fe06c80db004902a656f88a31226146414b8833106a20fc85e90c10eea463c22e80ff06ba42b44988283277650f41428b3d025204ac41990bd231e117441a880902c60d5410f80bf21d2183c49290df11de02a2492c951015103fe451845d01fe249c4928913114603fc14b8355043e02fc87488c3106642f48c7888b0c52180c6ab9327181d249648988a3106642f48c78835218214644928931050624fc59e40a98a32034467092f5006a1d6c054493f906a430441990bd231e1464498883f0eea0a5c10f80bf06ba50f42de828521be2baa492c0ff1146244c28c892491472b7c451835d12260a5c419883f217a1dd40c0943d019a24dc49f82f505de259e1418285157d24fe14b8913114603fc49f495b83a247543c1493f86ba20cc85e8181019a24dc41a90c10a3214e43ac83b5015e24fa411ca5901b2036c41148a3922603fc14b88a312422b7c41986bf0a32137c84c845912c2252c62d853512b6355a4b0c355043e02fc52c858321d2230c91e86290c064cca4a5c8030d6a2c92451c91301fe0a5c29c8759076a2b7c41a90c11242228a49fc93f0e7e) (q (ReplayFast.packedGroup 6 0x118c35248bb89a63182211c4d3099a31bc2118c8c916f146c28e8a728fa34304346425382123532128c12d04a205ec12a82530fa122a629a84df1aae1ae432388b1001d060e1b38182845f0a2c1a087e3045e1f2c15248a3866209aa117c7170fc21f8c15590c1045d22360009337085d070e14581c31a1604ec8ba487f89d221ae8c9840f085e461c42f484994b222dc35b482d82fe0604068805501ed203e407881b903622ec23c481b87a20f741ef8e94901f50cc753480986aa06323edc0710285037600580dc8d5f021c04180248b5f1abc2d78c828f6746ec61b474d8646088c0cf4197832e2e5c13d8af28e7f0d8ca26473d80120492395cc9b18a91b9605c842e8aa711cc2a942a78222463c166946f0f421b7c3e582a68d7713bc25246b588c6244a357c4cf09a23192356c33504c60ba2214c37312b50ca694182e885230ca414884288cf3068c574464390364504983463781ae206a0cbc28504fa2b6a0cac195032e0aaa309c639003d182e31d801e8b3b4d2c384458b8696162a227c44f0761163e929826c814f148430f80a715a63b2c4f5454f886a1d1225ec521281d0c963ef8009043e0c943ef8ca5250111e6816906f07b23aa2227c06d0b9a484413643e5880e171c1ff40dd80120372160c8c506520b021acc6810ff5090609386cb0eb9085e3a390a284071ae443f41f3824e1d7207dc21719b9005e17080fb002e02a4120835906a60f94266890f06ba07cca298d351252145c4548109040507ce0f98c1e87cb31cc60c8c3f06d30d7419f8d3486b30d649f8824101f6005c2f08833217a1334a14890e86b34fc412080fb002e02a46398c19089e30fa120c24105f20b82120c0fb002e02a41ac83e508f204cc266824109de146c1b48c7c88f3307c28d824087cb31cc60c8c710a3628521acc185002e03ec9f884bd01520d64120c5e1106642f426683e50482243c19f847886b3306454f8c71187e13541ac86ae897b4fc4054801701f612f4266945327e2178441a90c10f2a307c53d8c1d1e1e0a5c40b860f170a026c884896b166d12f660c8a1518e112761b484ef28a50b8624e80fb0152005c17084cd097a06144ff890e897b2f2467b8bee85c331cc60c8be9068a04b439a82e0893b03ec00b80a927e2127426685e1106a1e54a29896c893b31cc60c8a9f0daa2fa218fc51b271d03ee18f82ef093a005c05484bd099a03ec4bc8451285103ee18f894901f512f66398c3f123231c2228d0bd1066016218fc0fb002e02a40c2854f097a02a400b80fb0a9e06142f08833217a0f942f08835218220cc85e80fb002e50a418f896108a1153e0c28c73187e2fa428cc51b06ba389ca1e44bd8a364f0c4ff8bee893b061407d4451875e2d021d2c3a3074a201207dc0fb24910f96a148c44863f50a414b8b92848350a462140fb85d64fc4054801701f6178441a90c10f2a333414b8309128e090466e816b17de026c1d78727118222f2120c01704820bcc55140fba7e22a7c39e82eb17d102d61f28017015231d405a8c47099a320407d87c2816b02a400b83e518ea02d42668c810a36237205ac0a9002e0f9463a8c810a36178441a90c112162d741a7851b0bc220d48608833217a133409788e7052e4d741848bb1019a1c9c30790f3063e02d455343e5802e02a41f2851b0e9631ca1f2c315002e02a4639836b12e230fc19f827d050634d45d4828516aa306499d8b0486d30d8c35188ea85c3061461f4241954a08ac53542178222448208bc11702f1005e0548241002e146465b851915be20d4860893105062d8a00bc3e5042e09041b480a90a3232dc05f83550a322b7c4198835217a430400b82e10c5243a4322860f271e19e438e83750d7624dc06d845085c324c45db4217848202a41708519196e0cec28c821708f30d7439f4217842e3222170c2e1048202a4a18851912422d8c48c8b6085c30b841208519196d11468bd84f9043e0d5405f858301b205e402387b300490b861f2824106d202a41aa815d06f21c7429c875904fa114410f86290d5219144f782e1288911465db835d12562ed220fc28515990f96120837924910c4e1c28f988527342c59a424186260904149924901520f9426685190a7e20d44048451083e0c2466644518c3e184c670441fa8fa2d22189c24105260c4c0c28519099a14fc41990bd199a342c18482eb08a21672189c2930152061456f88350f2a43041898ad326622ab2189ca49111a2d8a120c41f052609040c2862f0a32133429f88370f1e20d44048833222e42f41b4872b015214e422c840b12963334097938728a6249c5a489b506260354068861f1e3e4bd4670846d08de00d438a875b10d61de423c86db0d76024c356849d0c6e110a23cc61f0eb2424c14084ed02b211761dd92fa883f02a41498241030a0f965a182171899090629c818d052609021a6c1f51fc1090605483e50a32333418484cd0a7e20d43ca834d048251f442442418a32223412043e58a322b7c41a87952182107c420880e869b146429f83e508a2514c1a6441f84822ab2149c45d12920a4c22e9249030a11e425e82f90a32133429f883521821e5441990bd199a4e1c18480cd0b1e026c0b5932b083d12f63218479815211e222ec2930152117425e8519099a514c4a844bd8a3211442a7445d852611740c284bd0a32) (ReplayFast.packedGroup 6 0x51bc1b182cd0f46042434a881d110211542618d1f153513a623b8608830718dc8a2818283870d9c0e1445588aa0e8435d853c820321b4274840f0a2213f205ec101017a049246ac46311a9237614b8a60916b1f1c18a89ff1525067e8f28645033d228645c8b9c8ce31ccc25f449f850a2c02238c5f920fd10fe21f80d501a220543b2849f0ce211c241fc4f10b0d206e28d863121611f1626888ea8103036c04047a9898e206a370c0bb123d1b461708b7a81530a6c054426786aa14b40bc40c784ce031a23dc15f08f51a7677980008d231a4411b8ed88d231b447ef43418682068c152467f8c3a32022cbc7930f2a165ca1345fb8516410c6854597a17a222c450456b84ee2e6a2b2c8b905c1127664e8bda891f3e5c83a849920a1117e11a8f64869b0ebc62642bb927e2d2a149cc4d18ae127460642918f522d8a12ec91116b907de1498b4282a71cb48f485970d2a254a091c18d06e6087c0ae82ba81231c741bb8d7b06a2030c04894390d5102461a8821f018602cc48f824911860a44012404b8a720a6c054804b002e1f141a8821f06de030ca1c88ec8097005c6518539031a0be4025801680eb11dc45a404b92a214e42958ca3031a0bdc02585f900ea131c9f793cb024611cc9f688ff2562069203ac29b0152254429c8ca3031a0bdc02585f905d601d40a284ed1f4642340488eb901e2199c83b409183f648fc1e7844f20b901d614d80a912a214e4651818d05ee012c2fc82eb06de0de4127807501ca03ac07885651ba2089c04881a502a607dc22f8942812303ac6e2856f0c56242a03ac473053602a44a885391946063417b804b0bf20bac1b7852b00ea4b4429a86450e8217ec34888b3091e12cc15a809111fe2b9ca0a945280eb012c4a885391946063417b807501d217e422c907f0cba198c8439101210901d602589510a72328c0c682f705d614ac22c84730bf20a6c0548543106a430403a8491069a002412e88ff037616ac15a911a869b12442fc87f50ade097447f8d6527e509762fc8091124501d62a18833111609b44808635268220fa025c29b015214e4651818d05d60bdc059846311c2051478b86af0096131c1f284070be6168c2d08d0680970a6c05489510a72328c0c682eb06de23840a28f1701661abc37080b9009602f423183bb05ee105c03a8e131d7240f433f834d11c901d614d80a912a214e4651818d06de238405982eb028a3c5c35786e1017a038404d846305ee01d42b5840124a609a4480832f124a251c33f89610cf604249e44075853602a429c8ca3031a0bac1b788e1028a3c5c05986af0dc202e4070809b08c6248403a840104ba168c2d08d75121e04244b0894f0a36237434e49618a3a4d9c0b346e188c6464c21780f3081e18ac2d080db0ade1b823bac4630ee9256e00081f51d651ebe06d87ae92a314e465193d68167089406c841101660262148c0db0521253e29f8833106a42f43ca8167129a514c1c58a40929b2ab46858a82928f24940a9853f106620d485e90c10f6a2c3c6858aea8c9342ac32448e1a2d60ae48c4467fa69a251a2b5cdff0ad64b2c2d088e10e81069633f81a4929713a48b140818102074c03a49478a560aa415a819d0c96123a499d0771f3212648294931a2a2486a497c4fb263123fe47f8e3292032404711492b84da09a42e18330869b0d3475c49299f1e128482349279ad60d6a2f3c5e70bda0d6a490d253124209b2492ca390716289a491cb01145e20c45624287a726404a08dc4dd2312048c08d802483ef000481a8ef520fe07dc143492184d243e487b85cd0661247e10f835127b5048e2398122923304eca0040a981520b84489c4cd0ebd23760c28a83093a2ada3e2c949031918361a98a188847117c61d40a985c2246405481850d3a22e20f2c51d117102a648c82e103ca07f43af8af901524d0c26a842319290796054818503ca030ca1c80a90a6a0d9c239852b0c1a237426380d70f89237623985351166174c46e81c68f8b11440c041e58152066c1b384730a5607943e280d70a3606049af87a1098e162c49747c583ca035c1b3818112ee1e820f2c8b90a3a09dc52741e383c6079234ec51b0d39182e30e83490c151d7e228918c8df3030c07942e185c21be43af87c516f213345bf851b28a60bcc5b947c585c21d7c37c819b1702092c5bf42e18ebe2df426a82e1082e1be4499891316f204bc5bf851b0f8a25ac9ae88350f2a06145298e3f102e0354068892092271d7c5be82e10df22dfc3e288350f2a43040c28a531c7e1ed4084867b11ef14ac88d46f98ebe2dd41ae86f916f2333428d8b7e8df31d7c47b8b750df22e045bf88498a36006237cc75f05c2008c529835d16fe146c19f82830df234d458d818116e6033442448f78ebe2dd41ae8b7d12562dfa3afc75f05f224623afc9190ebe005c0c28a61123e23dc489866f1781247e0c28a610a3a514c1758b8a8ebf005c26a875f0a361f14a298835123e0bac06190c10f2a061452a8e3f0f6a3c3c369c1090cf61b4a48fc4d50a36514c175891e9243042c087875b25391d7e26a818514c61474a2982eb171917662ec875e893b04bc26a849c923f2e344b58b1c9233005c6519248922713542668bb4921f142c657490b81e210ba475c1330d46129a46ec64d0b9a12ea46bc51d124923162e588ae917b))) (q (ReplayFast.packedGroup 6 0x61405480b50a5e16f40fb41cd899a134c5ea812117a101660e68339274e1f844459207039a0ce49d387e7101a0d749da80cd0e6a049c3c089ff015202d406481e50456048415d895d00b10aee26f812106e61afc9159211065108ae05490b10a3632320f2c0a9016a073419c93a70fce20344ff81e50242507c02c41e58152330c64541cd830a07941a2838d015202d411581cd09a6030415d838907162cfa15dc0a9016a0304064824b0c1e116466741cd83ca0e341a2822b0a3602a405a80c90a7e0b8c41988350c1e222c86087250cf6030422c81cd05c2092ca3982ba85c314bc2de87b9069a2d0a0e6c1e50a360c540e6422b815202d406480c104560b8c307861d168e092e1aa90e883cb07940e688c7181907960f281cd015202d429780c9049603042de83891876108c26e424b815202d462b8c4d0242108c4aa422b815202d426a84d3275e048461c41e588aa07360c281e50152073460784590a3615d20e6c0a903ca02d429780c9018216f45a5838d039a31641c48c3c83cb02a40c28c5a819308ac125822b03ca0b84064851d0b2e4dda064c0c903ca298a064c1e504560b8400b8455090a048427c8339095a1f9c44a880d01520e6c06444f9802e061422a848502422e4422c84dd89a61422242c18505c202a45ca833901da225222ac4590dd908ae0f280a905c208ac35e8a648457079405482e1002e06145ce89ff095a2ee43f3880d024211643508ba683fb14043c941e583fa079464d822b01522aea115cc9b030a09f411541218182118c090422b815218f44508459107d07dea298bc6829322ac25f40a9809607dc05484551036008c53940a983ee08ac0548017018e052422a835d0f02255c22c8915090a13741c5896705ea2c8a26ec1f7002e003c5fa4485917e2ffa22ac1f7045602a45ec851b002e11641c590b1164a20d406187952182031c534889b0f6a1b4c71f431b825603540be40a9815207dc13e82e0815307dc11580a917b2146c2b24293a25e137c2078485250907de22a81f70a320a4a063c3770a5e03041aa85fd14b2160c10f90e9023248f413480c726510a4e00b80c103ee0ce4149800f09ba0d743c093a7276a09f422c8c250fce033418d880d126e150c1c488ba89bb27fc0fb417182e20cd20fbc293002e07dc007c6b90a6a057438e8473225e137c25d840f082222c4007841b0b9a4fac50c438988c621fa0fbc389045613740fb838b168507de1a2851b0bc220cc41a8837217a43043c787250cf60ebc149822b03ee0bd456185d10c12042403e8d1f167d13761c48345002e0304115835509ba07f422c8b9521e2333a26ec51b002e178441b878f0a5e23c42fe43898526005c060829b04563134266875f08b22e6c2a18833106e42f43c793e9270e0bd40668af7126e2d2430481a300fa22342318c3a852f0ddc38e86cb0d5a237a090c86d08220482149c38905260d1422a829709ba0d7400b80c1068a146c1bd85030fce183c4068541089a10ba26ec51b002e08ac29c818f1816463c09694530f42154426390c1089a1a3214bc38905260d1422a82970c62146c00b87c30a82131c22693a70fa21f8a14bc51b0456312c9d7812f052e514c9ae8b991816033449b838b168d0e261c6829384560a4c62b83390a7227fc3c084f9191104868c484dd02421abc41d841a85270e2414945bd8bfa046449b4389867225d218dc9ff176d0a4e26a82930a6a08ac29c875f17360ddc0c7853d0d2a0e22149c22b189a115400b82930b7a11648348833106e42f43c793870ba20334084893714322d24140831b0f062bda2dec22b025e135422a801717360d9c2c981091a9a15ac5a444f9831e30ba22ad249045708ac00b818508aa0d3c06180910c5a10cc35d88b70b7a04748798a71142a299a219c0c30c5a087c1a782490c4a230c04883710e920bf4219874111a213e42828009085a03a489e46bb88aa08ac00b80c3043e0d3c124860f0d76146c1a2893c8d7708ac00b818508aa1af4061862d28720d3c1b8871d043e0cd4144845915062adca248ec3106518b61b887c70c8e18b222ac04b030a1aec0cd8455116e1ddc43585e10ffa20d44bb8a3e90d7012c1c58b2a8ffb005c22a818500961ddc1a588b710d617823bbc455030a012c45b86bb033611645fa812f0aa20bcc5e744558d76115428d877721621aec0c28833106a42f486083af231e0bcc52044558336061411586bd08aa2ab235dc4590d76012c0c288b70ffa22fca24883521820ebc45c8a3e917f012c1c58b2e91730d2c00b944910d720d43ca90c1102e05a4393872510ab026c36947fd8d76012c5ff8b31030a22dc26a9453179e0a041788ae48d7711640c287fd0a36150465c86ba8ffb061435e8a4f156e512441990bd231e2a0c14082f112491aee35d947314991f1e10f834f221250e445f422b815208ac1708185116e22e2115c18504561f1c3fe8855033607f452e48558ffa1f1c0c2851b08b21aec45c8a608ffb1ddc3e3c22b030a1af45568a63030a066c55b84d50ebd1af646b9376845706143e386bd0a3608ac266829728a60bcc52a422b8d7a061411546bd8f8e06144898a62888f18f422346bb8d7a4d22115c51b0f8e08ac46e463788c621aa304c4cd10a9161e20485868a7b0b3460644fd81ca1ff222ac2f3025e13342498a83129a) (q (ReplayFast.packedGroup 6 0x1f8c85e90c12852260c53e8a7b042e0244180416786ba04b499e918f061645d207ac21f270643a2054c01718a603d405484db189902a600b8c5301ea155c0978493015230ec1d08457053a0b1c1d885cd02ce3e5214ec017015230ec22b80f50576314a07ac017015230ec62980f5189a0e8422b8315025e0c7c23280e901e20c9414e8e9d00fa2bda192c2c70762233c2e685c71f3a3e7c32a8f9a863f411c1638f8e862b02a461d84c7099e03d4626429d802e314c14e8b9b0ad612045a48c4508ca1be214ec01718a6061c54880a91876115c14e8c4d089e0e84267812f062a411c7c58465028a311449680a716910c5600b8c53189a02a461d83a108ae0aee2ab855920a50a7600b8c5309b603d20b3c01718a618f45cd855905750526365814881eb005c6298187152202a461d852508e608e4244867b02120c7c14a80f5013603ac05a85d70dfe315c26b829d188a14840b38e6b0f2d0a7600b8c5304720c7c14a80a9187603d407580b50dfe168c8ce809b0a4a11cc2448109030e2a4429880c31ab605943c990bd1932463c62d88df181903d600b8c53063e0a542928473091214c40548c3b01ea10b42178411081e4df418a829d097e09349709137016a00fc45540f5802e3114629852508e6122411c8187152214c40548481014e2e6c5a4943922d2091c8748047261603d49ab91ed1eae1d7218fc01718a608e42398525030e2a44298846501de03a42ad8c450902029c5cd8b49043e50e48b4824701ce43a42d5912d04d2141c1c8429d8ba60a7218ac01718a614c445885d3072a1a2462d8c5703b6303215dc01718a618d431c85b918b5055e3638d928153005c62981870152049c0ab84a318b5055e00b8c5302ae119c05481270576303409e813f0d96237c1268635073e0ea418a8c450dca02e4320886d0166102435780f3019a112c0be4315802e055c62982bb181a1b2c12683a9073e237c31a83750e3a138405481270a622a4429084530816029c24089590cd62d245cd8793019a0c9466e82df219e2f6215dc01718a6055c270846701520a5454882c3231e1e943b882bb05c63114229840b014e120434c844316922e6c066839f26521ccc12642e3a31203f489b8e1110750aee00b8c5302ae13842338531231e1e8c3e987a10f2a0b0c0548127152218d431e8b9b22f61a5425c82cd059e2f640e089ef16922b4c62280751c220ffa054c01718a6055c27084670a6211cc14a8a9123da24241d58695053a1b2c0548c0d0a7a04b48c78bd90f421e8c3ca87d3059e070415d863d173627bc5a48ad3188a02cc08d42bb9f2a114c4708c44853b316c3a886390d7e38ec0968c0c82af005c62984e5002e314c626829d08ce14943608c5702ae042415d8017189a13446298525181a4fa441087a308d61dbc401848a8577005c62981871522055c0888bd90212313414e84670a4a1b0462b84d1025e14cc1ba82bb05da2bdc2ee8f9b05c3383494642bb802e314c0ab8109189a0a7423385250d82315c268812f057601dc044808302b22bdc0a187910bba041443b866109150aee292848907fe11dc3ed4157802e313414e8c5308ce14943608c5709a2061c548812f057613bc0ab878b217a20649c384a508720e7c7c78f6123060ffa15dc01718a6119c29286c118ae13440978593061244840b4429d8e96316a125c33104dd08ae38f872106b5087627584670ec107b63a381ed03ef0ddc84841ed8d664d4208ac5a50ef9039e18b9266815b169410785f4811f148c19f871710e650b43fd80e70fc21f8c308861b0f2a38fc08a829d0556023c056878504fa087208ec52710b103261ae8e2e816b203c3d480b508f20f5481b40b587c25042054c5350ce1016600b86d117762eac5c48bbd0a3e07b2025c0170e562e5a00cc0170031008e30e861b1681006633c8b3a802f012c00b842b0031005e01180190a3a016408e8019002e032405487952182205c1d78f0f0136230459940598152005c60040238032147400b80a90046127200cc059002e22dc0548c9d14e9005e35e80b509a607dc1a2851b002e131c02c80c9057608ac22c838b0032333c522824b150d08ae1a2851b0456005a15dc51b002e0164054822b1539092e30781cc845742c423187d1106907de00b8059099a13542698aad156e2a6c23181f70202030c52788d5050224920fbc3a9288102d640980b50efe01640548a8508a2463a0f2c88b217a1c641b591e723d24d043968195087d07360619108816b204c3bf801700b202a455d852b0a360d1405a8aaf071a14fc55c8835106e43043c782f50e4a28ec33d916b1f9e20e454e40b5868a146c0548059002e03242f0883521821c9c1d7860f14a2030c88488b480b302a405a804b00b2079426684d3039a07dc141822a83ef032405480b5009601640e681e5099a134c0fb80c1016614bc2fe811908361dd44248be484572cac0908b2683ef2fdc0908be683cb073414181f703ca073402c804b10922cc20fbc1e5015202d406080c901660164297804b0bfa160c2de8a590496046420d923d0c1e074c0fb826d0a3618d46e08bce83cb07341ae81e483ef073402c804b0a7e20d4860831f28a62f3a0f2c1cd00b2012c0548393180107360c28059009602a405a81cd030a01640258bd90a36032429f8835218207941d78b2483cb) (ReplayFast.packedGroup 6 0xaf6498892084df04b40978c188373062c02741a58ae60af2027c38503720b6c137818505e20e0c17582db0ada212c027925b081a06922b6c84b08fb0a04266438387060bc4269438383720b6c13782810a7109be0dc836f069e087c10590fd01c2172c88488c30f8e1eea135c21f0df906e60c581b905e20bcc0f28539043e21dc3ef834f09a60dbc1c2856d0716376445b826f23b5079614084d283b318d423e41b9914a17dc17582f105e61d3c29181d902c6212c13581b904c616140f2860f28ba1fe41c141e58a460d2c39386e310fa0444087810b03ca14fa2c2c163106a06b43a9440d85e20bcc206927f07f622f424681ad0fb50e0e179816305e2212c3a788ff081a45dc2d083830f06498429f88371fc619bc2b243839fda19647f541b9837209b4072804f92020e0c00ec04f03d200720dcd23521ee06e40d2426b85d6058c178852303b2212c179874f06e61614135923511691616175816305e2148c0ec884b05e61d3c1c0826f1f5a43dc45b88a103721e0c6bf426f87021ebc07282d519a207d42c241d985d60bcc3a782f106e6087c1a788770fbe22ac45b826f04d603840ec82d5118608aa45bc373246a43dc45a81d904560b5245ac26901ca2402455c503087e258c20d48a5870a17dc0b182f105e60bac2b6884b1142150c9d08518914349843b4c2810ae917de0c582f3070a061422582eb08a20bc421683730502133410f834f10ee1f7c2b684851bb2258c46981d48adb087c1a7837310ee1f7c3b4871d0bee15b428780e11185226e29c84cd0aea0c941b58620911b38ec192487f90fe515c584487f8c3a186c563487786e64aba435d2610a31216626984f9085a1fbc215484b89a613e421693a10a0520d62a08575106a1142194c3730651212614285b88b7716ec73a483f858e0c7c34f86709077049c97942c186a2091c16082429073030c22248378aea20d63f7856a88fb11f478748338c1e5162410c593030e2a3a31dd429153d033e31d93431c7642e4067888e8c27148430d834b0c25206e7d48ebd02963db2409c62723c5203e75984391cb120362ac907e90070e5435f83690d310476232811c8a9f0dd421a884d060d10661ba854e882704c49004321882622941908418900304bc54547fd86ca2ab23fdc61b139e21023f3c6391785104e452841307aa0ef474f44139d2a0f2481241839866060c5c84099844202c404c841311b518fe292853304061ae445388b10c7e09322b3c5330646087c111856721211f6e08486e28fa31f8423984db19311f0e34790c28eeb1dd43dcc2850502146a3d9c5b904fa1afa3d4c7a90d8209f428d47a984ee0a0c1ca479184f609dc27c478589a22002396c5db0bba2bea266c4cd0e5a062c521472d8f0a29343c88a510e5a28fc0ed8a4105da0a1451347918f2e1e445244797a7a235c23c8c4cd06ba293c38487e1217a463c0bf824114811e16266878514921e4452887470f2d1e463c8872d147d1e5e26684e70a620a542398465148e120452793d1147a340c10b887d19322942396c33906ba13344ff943d0e6a29243f0812711161cb434a875c8f234f443c082ef14811e16a1490bd0fc21c2452747838a32068c2a1477f9f664c9a051c5231062361c371887d0146042c0f2467f8ade453a324d1430c91097612e861f0cfd1df6523861d15491dde06b86d08eeb135414184f886330d4419a8537109602ec18c47618c361b8a1b6c36d119a197c33390968ebf09ec1c9472b8c360eba18cc3191c151c9630e851a8e431844685866a818f024406345af8da227fc1ca4017802e16ba38fc0170f651c6600b92fc832f005c0cb41b7802e06da37cc01718451bb600b938a835b005c0d646e5802e34fa369c01722391b1e00b89848d83005c58f46bf802e2ef235ec017191d1aee00b8c788d67005c55946a1802e31da26cc01709b11a6600b8b888d1b005c53f4689802e2f3233cc017183519c600b8c128cd7005c6044661802e30a232ac0171855190600b8c2c8c63005c5af462d802e3172312c0171551184600b8c488c13005c64145e1802e32122e8c017190d16f600b89a88b73005c62945ab802e31022cbc017186d164e00b8c508b07005c4b24575802e2cb22b5c01717d5159600b8bf08aa3005c5eb4543802e2fe22a0c01717f514fe00b8bfc8a7b005c59d4539802e2da228ec01716ad146e00b8b448a33005c5b34509802e23f2283c0171615140e00b8ae28a03005c56d44f9802e2b2a26ec01715d1135600b8af289a7005c58a44cd802e292a24ec0171519121600b8ab488f3005c54c4459802e232222ac0171541114600b8a6e8897005c558443f802e2c5a216c017146910ae00b8b068847005c57e441b802e2c4a1d7c01717550eae00b8a5e8737005c5d94395802e2e5a1c9c01717750e4600b8c66871f005c62a438d802e31ea1c5c01719250d3600b8c908663005c5df4325802e2daa18fc01718d10c5600b89ca858f005c63242bb802e2f8214ec017174107ce1b586d7111e1e84396817f0d2a07ca0d5c01703560aec53b41ab83560a7454241ab802e2a0c2398a7f09b6005c1af833f14fe14c464c838f0fc221f452a8285050650f44c18a2b1482299c53d81ab06a2030c43142bb831629fa14ec29d15061b1452a429d853a0a0c520429d86f2063454188f90fc2))))) (q (q (q (ReplayFast.packedGroup 6 0x5dc930939711ce4e1c18d8bd117220c441ab80d101222cfc418861d10fa22146c386e310b600c4085871503c6206425484a708820e8c21c843d08da19a430085d8840b023c027810302ae165c61d80d5187a059c0bb926117a211949cb8b9101222cfc30e8d870dc6026c08492128207023c02784930206165a06ac04f011e30ec0b381770a460d2c027808f132a4c9c85d8639111e03540688e3b01ef007c30e80f683db04449d641039a16188c06584cb04c5013e0c58385009e032c1b1812d0722059c0bb8103063e076c0ab862103d9040e02780cb06c6059c0bb83910a460dc408182710c5a51340f6c2f90575040e02780cb025a0e440ab816702ee498415d81ed23ea05d417b81032402108c2fc890083db0bdc0db85f91f5105d60a284ed002e3e8a027c16702ee0e442918315009e0a741b381b5063e07b41da862d289a05d20f6c16702ee0c541c8804f053a06d418f874902ae49840bac2eb0575059e0c3808f030a165a09fc47322d103260478c330c3630ea047c13f02ee0324047813f02ee2e9449a870902a70a0c0b340af824e1e6a047c28302a6023c5a98c6f015e061c0bb835d02a605d42d88be682eb02bc0c381ed02ed023e0578187011e1f8c4398176811f05dc19e80af011e2d4407f8be50f0227fc065873504823182047c17506ba023a0bac17501fe0cf405786d70565054e3978205015d04fe0c380af87220cfc0a98473015e0c7c13086cb0a6a237c1da83790eb21adc26f813f128909860658369072102be1c8833f015e054e6b8862c815f02bc1c88c9b053a0cfc1af837b0fc242f444584df02a502be1c8833f267a032c1af831502ae09841bd81770fc202bc64d829c82af0b1c0ab818b1871055e1ae82c502ee055c6368c6b04fa05d42d88ba301fe2f8a162c187058d055e63582c703e6317c66b8156856735c45ef426398c6098c0bb82b30d9230f2159c18b063d098e0c3831e84c30cfc1af837b0fc2222c9a090bd1a1e1cd43f190c10f2a38fc78787b5102e165433e8031058a04ac094808d0d3617fc402425389ce123211fc4fb28bd089e29884fe80c70514098806305ea022a102c18702ef2a6c23c817703162a1a0f1c6950ab21d020bbc1e302ed055e0ab80ca83c711e429881e3153a43443e893a683c711e41b480cb0a6605dc36588df09b60934458839882ef262c54b41758e120a0c48b816786ba1f843f190bd1059055e0ab87090fc242f4a148187152d055e0ab87e30e11055e1ae85b1050600a419f8795102e026c6b88b4f17be50e486986c5173d032e0658c03182a0cfc338818714f2055c3788c1082af032c601898b1829032e0c5867080df055c1dc840700dd0296333909a80df055c1dc80cb24220b6403780a50962070409381670d2a05d48f58c1682eb35148c74167824e050408284bb0a620c7c33886ed231e1e8c3e982cf059620fc14582bb05f2059c2cb415785b208148fa823f2401029625882d900de14d40ba8157112e02920bac53500de078c08281408197484426440a5814a0b6403784b106ee040c38e91f5226e050400d815f020a032c13085370a520acc861818c81971c741bb8d7b003614d4065818d0c1a14a4079822702ee11ea065c0f3030e032c2938488820714d416c837105ee21a40ab930e814b12c40ba853505b20dc4434871d00de0e141c0934f0e82098c32281030ba60cd48fa80a482eb12c416c83010a6a1c7403791390282057c08281e306ee085c6ab818d263a098c0ba80f2845f0d7402c8393068a27fc1cd93a70fc242f4445817f024e1adc19887190e61016614d86db081a127c2d7839b031e127c1ca86e50d3249841d586810db60d1414d8db900b21f8c3e5822f0bc6094c360440d881a06141988345072a1c6444a449f830a103693083aa874b21ac2ba43198e561afa144c82b0749074e3998d6b0a1d06d6291860b019d03fe1a8871d0dc20ddc048821f1af603fc89682690132191418c862903a60a240c581b5081a02a41428a38881b02441bb86e10e3a35ec07f912d0c8a18a410f826906a2026418c81d30512062c0da840d14620a14544440d8e2e02441bb86e10e3a35ec07f912d06a20a2429980f501364c0428f861b08a602ac367846b0a4a14520dac6e10e3a0ddc6bd80ff01220d4489680f5013606d429187fb01220a240c5821f0e3a0ddc1a886e11af603fc04c831910ee44b407a809b036a07b4602881727821e4a0f6c3510b3906d6144818b0dc21c741bb8d7b01fe087c134809106a2026418c81d3015206d41428b08836b0a240c580a906ee1b8438e8d7b01fe02441a8912d01ea026c29084bd0f32202c144818b01520ddc10f86e10e3a35ec07f826901220d4404c831900e63c240e9912d01ea026c32389eb0c1e09140da81ed0be603bc1908401093d0a26370871d06ee35ec07f821f04d202441a88099063221dc89680f501360704144830b0cf21c1432a430b86c604b48c787a10f461e543e9881705961aec185852102d50a26370871d06ee35ec07f821f04d202441a88099063221dc0e9912d01ea026c322862908aa1acc216868d0a3e186c1b1839713d61aa44038289025a4b3218cc7df06310d0e19f83490a350aae1558551067a1142155c3390686127200cc0190d1108561b182ab042a3b0a1c1c3770a1e228a16dc52b0b55) (q (ReplayFast.packedGroup 6 0x187429e860f0c3619e40618e3f0f2642f495b918d0d310fae096865487c704b434643d38b024c7c6c14263813e156c1e98263058a0b1c84643e19d660a6482940a58cca02921efc10b1f19098e752905320ca155c131905c87bb164401a8d9687b70a2c1a2819a87b3123c494849b092e3e221ebc3d70936128479b43d78f0e3c1a1eace9904e23a921e9ceb91d7a0aec75243d19e7a0c5479643cf9dbe3bc418a8eee879b342c34443cb869a14fc340838a879340cc82882991d61016602c8392878f042c22440cb8726032c36843c5a2060c821e1c23f0cad0f0628e818712fe13341e087e30a3a35c45aa86d716b50f0643984cc84b3094418f8adc84af095c12c82551f01095e78282571e15067614683512872087c37092b706e6067412143bf867a22721dec1110859056618781588777106c21f81db09b90ed627892dc8767412c138902e874f0d0c30e851b1ae218c21d1c34b069213321d0c435124d0e46099825120dd0d86396831f1619039e19192c501cd032634e8691053a03221afc675120a094c0ae8ff503d23ef21abc00f0c6101fe1dd807e86a70eec8d5433587761362190c3bb074d00c61ec8030863f177c018431b87b600c218ac3d700610c4622b8030861f135c018430b87aa00c216fc3d3006101ee03d803085b70f7c01842cf899e00c2163c3cf00610b161e6803085770f2c01842b3879200c2155c3c700610a761e2803085330f0c0184293878200c2138c3bf006109a61de803084c70f8c018426187c200c2129c3dd006109462ed803084830d8c2fd4117a2a2045a112c6cd1071052629a8148831f003c0c7421781e213f2102c0570b7504562e4811483370d84128418386e61ab20bbc77f24b9005600a873c801f05dc007415d87a200c2007c1830336003c6ab820502ba085c2a8849d0222137c26184730dc6121c30d82da842f0d740c1821705ea089435c8535287a1f8485e835d107605fa112c2850a05085e0cd818302ba0aac102800f06ee085c1ae837b0fc242f4112822fa31e1a22112c35d06f608942d8868c844b0a2c3f087170429085e2a8866b0daa12720b8c5510b56114c20593072282110a0aec00f02ba355c32285350d72137c90788b1218a22a20aec00f042e137c0ae8d570c8a0ddc29a86b90e3a130c9078473115214b416f822502e2122a10bc00f1aae191406c88a8840b066c102819b0b72060c2a083390f021952102c2f503bd003e007819b0b72060c2a0835d0d7e16e419c8e06801f003c0c182030d8a003e10281830a6a066c35c871d072a154400788df072a137c45887df0526035c32185aa801f060c0cd866b0aa2035c36a8643001d08160cd87a8801f127400785aa840708bc3684183a132060a0f1d18f0a79060e0cd81830319077e42484d283071ae43a384e30f861c4c10e82030b86085c17d928882ef138c31f41738b8a05ca0b5c639087d05a63838146801b003400a808a82cf0fac1d94157829e07d446c8f8481bb17542e4808e817702ec43180dc816b02d4203803082773e3c32f8f9e8267116c0184125828a1be47d24117a4a6486c134410b874200c207dc5030daa1372035c10b022e00660f3801900d61da40ab827b0da101ae00c81e70ed207041b8818508a20bcc6ea868908660c2c04d80fa8033066c0f38371030a1c7409981b90c2e1be40a2813b09221fd46e2806b002a00240928019069e10cc89688d101de059c961808e82cf077c14c87ba8033079ca0981670032068c36a84cc82cf3d44088847c8277066c09981b90df2079c0c2815703ce04ec23e4157841610cc07080fa8277148c92e86d50c421e4c18790bd0f9a05f427b801882670614179827b0d321b541d54117821606142a1844b0a46045c0dc83b5072632ac30441178216150c0c2844b0daa1982085c2f9021603fc3af410b85f20a0428c41038daa14fa07dc21f06de0d3c88481b901ea233c6a540d583ea13e2065c49f0d7d03260648ed5046a3baa064c233046e3f1a03ec07d0061027e20284c9006102460389156811f1004190803080bb1e7c0bf404f86a6045a018c08f02ce05dc027859701aa30f461d8031186a02441da80cb0dae0172048c08f009e165c06a8c3d006230d426d863f02ae11cc61d853302ce05dc93086d717a21e8404888b3231a463c5c880cb03a61b2c8bd4091811e013c61d859701aa30f40188c3509b618fc0ab852502ce05dc9308bd108e630cc06493ed0fde361c3718b3f013604241604031811e013c0188417025e060c047804f01aa30f42cb80910996055c0188c3b02ce05dc0539261167e03fc5e840918196013c0478d0b0f4243040188c3b02ce05dc1a5809102ae0d8c394867b0276498c08482530b2d024606586a309a2023c027816702ee30ec291813301f62f4434b810b021e00c41a580d5187a265468587a10f461e543c787d3103a2b4c0b5815909522cfc04f805301fe1bcc5c8877b103e01fa018c08f009e30cc2cb80d5187a14cc01887a10f461dbc04881570e8e119437b4091809e023c0b3817718760d2c3ca852302d6026c0b4810921823c3c30787b50cf6134492e8bd10b2e149c06a8c3d10622cfc6798aed0bba1ba434a86a3019624e42ad892f0ab2162a018c12f011e013c6198205009e023c619810302ae134461d859701aa30f4299899502ce) (ReplayFast.packedGroup 6 0x47dc0d088f51d210686095839f00f6131c1c485a10bda15bc0f082190342052c7b242198712169410881c5000207de2c681e703910786095807b0b4a0e2410880010b42168c7558eaf1cc2055e11a82a100060f9a095c5a5071208440e28001040e16842f685eb0ae616340f3815702563aac0e4c5990f62457c0d2c003073904ae0ab809d0062402483885990f56194415690731e923cec3ff871b058616fc83a91d90255055e04e902b205e3a447f88599046a1eac32882ad20623d24796871b0b7e40cc3558156813b02748158e91058a408204ec09d00620a64823409d9d3609c4753407b813a16941c4800103ce08440e285ed0b42068c2cc87ab0ca201ea0d1c219205d01ee1038211071217b40f38017802e17ac2f683890422081c0f3807b03c20ab40d18d69049e072c0e485bf058606941e441e19fe20a647fe41a58ae60ab40d18d6923b2093c665905283470a8c81840179d223a6c74280171996093c6b4409d890647dc2d283890422071400082070b4217b42f581e7013a105ca218ca70eba16340d182350655068e8d187b122be0e747488ff11f0a07ac819409d8bda00a404e85a5071200042d0831d065e02ac6d68245046a06b4001818b072102762f685710ade02720b6d443095e12ac65392c9040e05b413684691fb20ddc3a0875905ee061400a8cae82db15541368513194e07da04ed44322a6520497b4017802e3a6c742929f1d59005e14c82a3055a3ff2001c00302da005c17b85a30b4217b41c485eb0346108430d80a906ba0a7c2d185a1015216944718fe9017e04243418ab704721ff2001c16d002e000c2ad85eb0b4216942d182f70c3602a417685ed0bae078487b809d0c3e186c20b894116da097411c86390d3e06920f0c1e1053f08e40c3840483c3159c85a400382da105c2f680290422156c2d080030ae215bc0fc8ec52886454c018801321261054a3f416d8bd617b400b82f70052168420b83890b4a1d642348417210a380c30d81ad0f6623a442940178bda08441c485a50b42168c2f581e10002005c0b6829f091a0f8c10c82cd0c3615021f1d1f725364c820b6c017071207842d185eb02da0a7e94d908882db17ac2d0838903c2169400080170212105c195861b035a150414f816c86574a6c842416d8bd6238c05f809b003214840b687950f3a1f8c44493070d7a21cc2dc82f1054e195200bc3e3002d0b3616682a1053239820f0c417002e168c11c85ed08d1068e1088eab0062068a00bc017071216842f6840103c20844a2181d50aae086682582991d55078600b84010bda061ca2185eb002e0c04210861b0152187c16185ed040e08441c485a503ce0cac04e861f0c36105c10c81e116da13341ae81ec8657000419587ab0ca2101c070840d05323b5c742440d9e6a1ffc7fe44079c9a0a647724405882e4f446b8821883ab075475082711d6d100610885ed0bd61d6420b84ed08d204aa00bc417071217b42f582f1028a062c27680170df211a47c743e38b4608e21e0cfcb053239f21d5c5a30bda15bc1d541a3834642121dbd2111d0d0eae11c83b087230f045a043898bda0c421afc12d180d0d063f48f0e814f029c64042cd9eba0a8482742cb826609444068390854b147c2918a8885470a64185904c84b713ac1ff424981820e22076c311210e03b431e810b0fce414c128944320fd069684e90a7034a43ea10dc21b04d20acc74c421b9d4a0c2c81442198c3e0a420fccec520d60a6482241d580620a6482b41c5800250dc01d8e908387133430f877c8047008c05441a38ab241c20d0d07120960edc7c9412b825640f483b830b1d7104ae095903505b63a62095c15d00623aca089c0b5213e0d7a03cc0bf05da01e2087cc9b07150436694887281ef262c3184079833a065a00cc18d02561a343598019099a0e8c03c844b025a043443e861d01ed04361b1913e81ef0d8c99887230e4e115433d851709de463c3d1881d0f8a1894239916b061e4db44af407980f20be4228407980f204ac346828b01ee0eac1b786b300320e8c26687170896085443e84b480f304ac346828b01ee0eac1b1836f0d6600641d184cd0e2e116409682cd231e08543d087a30f921d8c3e9821b04320b2c2df807905fa10b203cc28b03460d040e282a300f2044c086876481ef092400cc12b0d1a0064225834f0d66076c2428371021e0eac10f80ff08a20a2c34080f71d8607e2087c12b07c61a3400c844b0d661c5c087845105160d14340825b0f9221f4152882f0e46068441981d4821f0bdc087401985f204ac34680190756070c242918f0f4e224c9a141c380320eac228812b0d1a0bf4007842d0386189200cc6b3080212143a482fd003210b2200c12b0d1a0d8c1f1836f08a20a2c8c787a30fa60b2c0e08dd8825704ac0dc83aa849309dc266412b85e2043e13d842c81ef183c30d82490186115204ec0ef11c5001e1f183eb0696148c096812b0d8e001c3209327217618e444780d101ed001e09683e308020444344810f029a0424363812b02520fac29187170df2124c38e800f0a6a1984202869901fe14f43f7861d106219e40558d8710fa220c8c4912f013a1dbc1288409000e1bac40a867d0fb1101609683e308020444344818d04f60bdc26e4401825a0f8c1f586f908021a24930866102ee003c32044018dc6))) (q (ReplayFast.packedGroup 6 0x140426e83db09a50b1602d8185070a0b120dac509036a1402162c2a700320be438c864f203e3b240f780fb85fa03ea0dac1b5087d0a9e1f582a3871615fc35f426b8c1e181c05591ee839307242b541d9854e1af202dc38506fa016c0f3801d0b4a37fc0ec818105d609ec01341d983ce16942f9857b236224ac87e80e901c2456421781ad1205060613d813480b70df41c2818500320ab40c082f705d60eec6ff85a10b4a07e46c38ec51fd6026c471805a8303061400c82ad07020e142eb82c5053e06e41818003041a09ac151861d1062361c43e809b217a060406680f304da11340ec4181830205f4376819f0df10b1600c82ad04ee463415187a10f2a2f7471f820d077a140a156c6bd09a60bc417b82a78caa0a9c2a042a389f214e417b83a4853f140417e82f7004d067e1bb819e85330bd417d82fd0aea078428d89ff06ad086633f8811070508567ea9332840b19fc7e9916f1022181c1c1867703c107e6269861b0c3a10aca2c84f882431c3400e404b809607e409041db8d023a0c8cf41198a5a44b408c85fc8243081419881d5067e0d740f0837b0fc242f468780cd024224dc0c64121824210fc13f832482430784102833103aa0bb419f821506ba14fc1bd87351ae216c43f087e30fca049c2e88019217a43043b78d0f03b6033409082f508520d341e58695061e1b9a10ac35d125a03349da42058d8a07520fcc08503a907de44c80b483c307841c7863903c2077c71d838e83d71e0429e41e183aa0cfc85981d5071e0da432041df825a19aa0edc32526620e320eac38b03aa0fac25141d583aa0bb40ef41d58a8203541c590b30151072635d92610d4105b60858311059e13d40b641c58d22038c1c841a784fa012a0d2c2db053a057474741a38bf2000c87d4037843600da0d0c4610a4e0fec2ae80eb0a0a447a0cdc2150f2505be145819a82db0b3c097810b09524e74221415799da063209ac6990726076c198412b8a021a6436892410661016608485fc804f1afc02c86d0802f009c81e80171d71035619c83450b71024e04983b302ba0a748134093a0e240e4134905680a307bc02892ed055901ee0168d3c80b708cc06a403787c240d2013c3d5058a00c4814401785324172001c07b034606840138207042216942d085ed0bd6079c9708003025600dc01385ed0ade454ca2185a100f6005c10385a30bd615c480b8ca7095e05b46b485a10b4608e41bf901c806f079c2f585ed0b4616842d28211040e005c01381a1034601ec97080030256163402d8037211e3eac7f38ca701261d0c11980ef1df900de0d081e70b1a17b42d085a50422009c03d92e1000617ac10381a30ade454c095805b005e0e743f687f70ca21dac38d85bf0126329c7ef803710ea069c7b48ef7053605bc00a405b9cf239b475b803b194e024c02d90c70f6d04ae2b9858d006239e47448e6d00760e743f68651040a1ffc02d8ebf0586024c8ec8ec480f7068c0d08017042216942f5858d03ce01ec0ab8e7f000603bc11a86931c9d01ee03d81a1005e069401391f70346068400b82070b4a17ac0f381571f6e3de412a812b01de1fb476e808d026901ee00b85eb02ae07140d082110b4a16340f3807b1cfd07160d085a50bda00c47f081a5834200bc0fb41a38342005c01392c90bda17ac0d18031034a055c7a241a58bd617b400b8027034a068c10391f7259216942c681570aae13b47918f291e1a12cc11a81eb1e9d069696485a102ae3d2a0d1c1a1002e009c96482110b4a16842c681e71ca201ec72b41a18bd6005c013815703ce4b241d585a50b4216348228fbf1e6608d407788e31dc606b420b869282af0e142ad8758804f009c00b855b004e17ac94d40278bd617b42d185a10b4a005c01381570422079c0fc90291d323efc01685990f5603a43288ce71e65055e1038ff71ff6081c7f782111d020b147f98659034a3fe2013c017040e16842d185ed0bd6009c14c81570342400c32c9005034a401a0d0c1a30006009c0ab802f0bda0a6400b85a50b42168c2f5858d03ce069443c81a0834b3f642aa87370e6611a43ac82f705e206141fa937323ea18cc47b41a3804e00bc2f682990b4a16840f381a50f6e0ab483381a30f62457c09541a5804e00bc88a812a83471c2c32c8fc883433f34385906a82af17b401382990062081c10885a50b4217ac0f381d51ffe3f0c38580510f561944156905920ba3f646b48733049e4b1c82d4027842216940138e7303ce1684750870b0f62457c01d812b8b1a0692013c207042216942d085ed0b1a079c1388027025639c4744807b80760722013c7ed00f6005c2d285a10bda17ac2c68003004e00ec1ce40278fda084473c8e770cb239ec7ec855709da39fc23f8759073a131417b8185004d04ae0f385a50422017c3288ccb1fa2093c6b48e7b007608442d0858d03ce35a40e48ebe80f7081c10885a50b42168c2f681e7025600e403d83c11d463a2c760859923921eac3288ccb1fa2093c6b48ec68257397c72e8e5b1cc6017c01d85990f5619446658fd1049e35a4732407b80f608442d285a11ce6055c750407b8072081c10885a50b1a079c001839d0fda1fdc328876b006e39c402f8ccb1fa2093c6b48e7a802f081c10883890b4a16842f681e70002071403d81a30b321eac328801680f704ac03d83890422) (q (ReplayFast.packedGroup 6 0x6e4003836f043e002400880db1e1245247378fa903f60eea008c04f00b20dbc0dc86e1043e0d443ef8011227a23cc11e86a680b3013c07f812303c1013e0518059009e006402d80c50a71016e051805b00ba06e4027801900c23c3c43e90bd03c60a04930918f09ba0bdc344405b80ba028c0dc8059009e006403086bd0682198202cc04f0032016c02c80c10152146c03582f501420e3a060c2fd00b1028e027818c8143003c07d4059809e0064030805d0eea06e402c8f0f10fa42f40f18281231e137202cc1e50a71013e02d804f030a02a2027c18500c2017402d80090686013c31780590b560ddc681851f08a6102c442880b084a026c050818f001e14d40ef87590b26028c3a08faf210a094425b84b90b69028602d8061009e16ac3dc84d50a36147c20584530686340c442880b084a028404d92f5006a1c5c44387dd0c5e16f4308846f08da349411680c10b22197414481708183018400480a305ea0492027c0c10686016c28d871700ba013c07b8755001e18440978249089e042c3dc84d505f60bd42a8866b028a09041168ece81ef1dd4027805b00ba0bd40f081df0c2e003c12481450c220ec41ef404f818214bc02e80b300b6146c2c9828109aa028c12886b5019a036c85d804f071e154425a887d217a463c9c3866b031e1842051c05b0eb2146c004828109aa018402e909b1df608cc7f281ff0b520812030c05b00c2061439280a880c3017402d801900c202a429c81b9000e128c1c580a3018b0a0415640a38012003c36981450cc63ea2030c61d0032017402d851b037214f40d6918f0f4243043da867b000e0d8c93181090c1e1e5440b809b239d0166317805b001202a42d58755071e0d0c28f805921350176030805d0f520a0414f40798726177414f406b86921874051406184ee0176360805b0a3614e4240918d0a3a1e840c287952182006440b8f0f0f6a215471f405b86f20a0c29c834303d60a0c1bc805b031e03da02dc37903c21dd43d4828303a2040a02cc65d003d0026004820700b1002602d805d05e6017402d818505f2002402e86db00b6212c3868281000e14e4035889a801301642e487f50012495477f805d00b60d3c17c91db11a24b0c06192a080bb016c1c280590b92488c2f9811500b601741a788e3048a087c0708eff05d6009c6b4854a80bb01642e4805b022a000c911930f0f2201741758155030a006403081ad000e3eba030c463088a026c0308d8707d63eba030c1f90cca256a02ec3030372009a02dc05b032e017417781e101fe1dd202ec19700b601642e48115244633ec3ba405b8eea065c02d80590b92466c0ab405b85fe01640eb87df043e0c1c2e485e90456202416a40038bf2000c2f8405980ba01e402c813505fd016603c806100b6016407588e301ca01740c2820b00320be41c28ae1064e091c3808881004204aa03cc06105e6016c02c80e500ba063449b819680c3016c02c80eb11c6039402e91b10be615e403080792536031203cc26d0e9e012c01082eb004d018602d805901d6238c02e85f30b8a15e407291b104da17e41fd80f1027201843a78078827309b437c81450276095c1cd84d1072504d602e805b03c203fc0cb405b80b2084402d4079804204d2030c5b3038e1d6202dc06100b2016c03c8145092617e4041913707f60fcc1fc915902721dd43c8819f0e9e0dc429a82e0833f067c332828703f1067e80e906b1fd607a42e0805f199648a4190407980b2016c2fc915900c204e403c816b81d6111203cc1ad0eea01e47bf8f7503d2061442c4079830a001a030c05900b608443ba81b905d61e44013405b80b60176108805880b7016c3ba86db00b204e43c8870d00ba183c32c81f9050214e4360806b0372001c446405d8eea1c3437d805b00ba0bcc00788810df205146988fae80bb1e4400c805d05020c9436081b9000e128a02ec4d3087e05ac64f405b830a1dd202cc05b00b21dd402c805b032e016c0c6806106e6067c0ab8fd521f9016602c82f500c1016602d80590f520164030805b00ba063c3ba807901ef14e407b851a80f3016c030805d031e175c1768283015215442c987850c210176030837300b2016c2eb80790006040c02e867f1a622044451405d83aa18743ac82ed1d8a0a0c0ea861d0aa2164c1c781db096a0dac0a7805c820707541a183250aee146a03cc05b0eea016602d818d00c202fc471805906e6067c0ab90fd042a46c202cc05b031a018403c805b00c201640c781a7004d016602d818d1292009c13e86110b260d9c29680592759018602d80610206063418089490f51040e02d81e1001e018437c8145032e17bc081870d0e223e8a081c71f059e09f41cd406180b607840308019033e040c10685a1043108360f0800f028a1be410681ad01821c347698775046e0a62106c70d1f5d067e0ab80c713de208c3dd41038eb20784081819f00060c12081c75903c21be40a287750006083410c8f791f5e0e9c11a853880c3016c03040fb906221f485e82830e41016e0c2805b058a06e400384a301f60e2c0078749028a3e0c73782fd03de134a07dc05b058a06e40c28019000e128c07d81030c81066e1a587170516066c92e410385f2040a07dc1b90db61d2403582f901f50b1602d82f300b60b1400787490df205146ae82f91f0639bc0f782fd0a06) (ReplayFast.packedGroup 6 0x26063801901460024009915b2886040c45884730dde065a009c0f10162006406380168013002402780f10146006406780ef018a031c908813f1e2a06bc1cc8473002605dc42180150a2a4fb40559439273e084c43f413f8162006406280c7034e06b405588cf027e0ec20dad0650cba41b20d6c1b5034e06b20dac1a7213506b632e90a0834f198c32c909c8013031c00c80f1001104ae7c382691f3103b600185c90b8609b409580ec834b01dc99082611035059e08c9154817702ec0b3419f883a1a4a0c6c19f0319027604e81a5013a069c74982691d39069e04e82b30616408a0d0c2470389067e0d08253033d06860d0829d02ba40920d0d02d04e241220cfc18d05760c54810419b81420584872413f81ea04fa0cbc0f50006068c483418f88e605da09fc0cf027d06360c6902b20460aac81b418d831a411c149906e831b09a416f9054831700041348fc2800b068400241878eda00120c2c2cb0009060612d800482f30f0c00241779e2600120bac7c3000905c636c800482df08fc0024163844e00120acc6f70009055e40980048283159c0024139843a001209bc1f30009047608e8004826b213c002412b8e760012092c6d70009048e4538004823f1d740024119852a001208bc6870009043e26580048217093400241038472001207dd461000903dea2a800481eb14c400240e989b6001206dc4e700090366272800481ab138400240cf8a4a0012065c5330009031e2338004818b119400240c188c2001205fc747000902ce2ae80048163156c00240a58a920012051c5470009028629380048133029447d907e810315140024079a436163a035d1cd10ce01ea030c18b0009017600285270b861c04855864c80b7001429385c30c9101660028525113d013e0c38004809713cc0258e1f1cdd012e0a8814f1ea9009e2ac80048033155c002401180764b52005d10b1b2d0026002809f089a098a003c829000b00240c280190012002c0dc836f000e001402780110a820e2c32a8dd9051607043e740118012002c0dc836f000e001402792990a7e066c320400b800e001400883310d7e1b440058177003100460088007021d004600481850032001c002804f045200440048185003207f492e40118b06033c29f400b830a002600381e1009e063408f804b000f0024005800f000e0bcc00280a90a8227fc2f04009809e001c00582f3031a02fc1aa800f00220354013836700b218449cb852d0f4205e486081091a0616ac09780092756406c167807708c64c3202cc00700160bcc00880d50619009e027800700160bcc0c680bf06aa0dd40028059004e080a02cc04f000e002c179818d017e0d541ba8395004f046406380f48023002c007800705e600142a8898b0ac9002e0038005001600640c681b9019600441b3802700b615949cb87a10f4a43043b8884100b249b422684630eee18f41e3405b804e148c930944d0c11009e00285410d7a07b42f04011802204240058005000e06340dc80cb0032009c13d82ac804f002c0c6801900b61b8a008c00b000e06340dc800501960064008918d01ae1e843d287950ee2337424083b500b2462418840118016001c0c681b9000a032c00c854100b61f04787400b830a001c0c7804f017e0d540b180050a5a047c0bc8027021209f441093a90c21001e002800706020014003800b030a00640ec801100b7001400c804f0c1e186c02c80c3039a19bc29594390196154c31e83110b0d016600281c880233c3c371887d022242f4117400b830a051437c800b003200440f38663055a3c3c43e8887217a1dcc002925d079a1592008c0050605001e0028009001e1be40a2800705fa1d240c28fa90032199c18980f11cde07ec26984dd0a0e140c291873e800f001417f804f000e087c0078377022e051404087df031a0ddc027800506aa02fc063862907a6099a003c00704fa200a003c7b30e2e00141ca866b0aa203540b74005809e25240c682eb030a016400882a7000e006400280110f421e9c860889310820ebc9a1838c800f004402c82a7030a001c00c805b000a013c02e80ab1b0e1b8c04d810905820df41c284951f5d01760028011231a0c6202dc05900220bdc0c28019024e0a8c0da82f905d6060202cc38500b6016417581450a6a0dc4008804f06a2002496887410b9612dc25c809f01d622ba02dc05905d6051429a801106e2013c1a880ef070a4b44462874080b30bdc17c8371002200240c282eb070a37540038fa91f06199c03c8255062603a47864005800a0bdc002805905da078202cc04f0186001486f935505da0bec02780090eb21d3437c814502ea3ea423186671f310016002818d1292013a002c2eb05f200140088059026e049c0c28019028a4ce402d871d0a6a017413d875f0d7e1a648c787a30cde1e3c03e815880bb013c06194390a02134c06b918d0f4a19bc89787710622111a02dc64f0e9e0604010850080b30be41758185000e002c0db84630cce0c4a005c009070a3ea2002c011009e0d44004800b0026006c0b082210162059c86f800500b20b240c281dd0282006402d864f0e320a9c00381b51f0207c47d3405b80b2004c00d804f06a2002c0b3816104420dc41574059809e088405890df032e00460278351002202cc06c80988023016417b804f01fe016417c874f030a)))) (q (q (ReplayFast.packedGroup 6 0x11146ba864b008a10c420881bd03760094154823b020e03be16b814481bb079c07180c101de03c41ad85a9088a03741f880e981aa494c07440ef814203ba078c0c10142171c2d2835b01df103c8558d1d232503a6013890081c7079c06fc0130005037607580b481a7084418340c9819203740698c3f0e96311a06ec009019602fc0ac40d393fe0ce48598c748193013c06480d31512498462240d381920ce41ae8d71153e0d6463940c9988627fc63840b181b6048a04ec3ff013902b66cb803b005e39fa053c5732389023e30a81d280b316840b5405780120462011c13102860fdc274401f81b6000c09c806100b218d400f804f0046097435881c28047015c0118abb014e2dc2011d3d1011e2b54393401f8c6a008c054804f07462474152801e812b0a145884059a542036c00185ef019e02b404a808723e2016436e409581b6000c00492a1015a060406780db000604e42f780090b8647c4243817703ee144404a88e90446018c15e864e815b036c004870d02dd024e5b18275176d023e291851f154d022e19a88251b2d002e2cf800b0351020606780d9016501f674c8261208101ee7cc82df1f5101b60958f8c80cb036407d406381ea03540594029804e00a4013808104d20b7c8324029826a024c83f40218052018c01082b31d7900a683f9053058e3aca010c2ab00c5004e06c80db00120184014807b004e004c03e842f2326142c036802100ca1f5c65780e90402085c2078417230e08a404080ad07cd020609a902905564102010c0d901b60024030830500da03a4209807700fa004c8c9840f085e009c0278081098e00842a786270b4e16a490282170212056c3c5878d222e20643ca808b27a2023c0b28e3f0466107a047c2830999022e0548e3f151604bc0b6402181b203a406d8061004e00a403680e500f6008418284130c9e3f6c1944021801209b40108259036a41fc134904080db0024014802701b200da014c013004e002407480d900da022c079401381d2036404780092886004c047800901b2009c074808100fa510c0b38071005203ac307842701564934990881b034a0b7c74c408f80f603ac004808e815b0a6c18340938526414a03ec02700c2036c07480d9098e01f404980ad063e094457a40ad81b2036c004807d004e11c2049c04f012617e4027800920fe061414283610d9228da049c285012501f606c80e900fa0a140278133012724346b88b0480fb036c06c85f900c20024263807d15ea0614577407d80c2036c06c85f9004e03a403e8133063e30fc0978ebd08263ea2045c06702cd01ee06d80d90bf100b601685990f5a01ea031d06504c23a9202bd3d1112901060968a7c807f0c1c4268304807b018405480230dc500c65ca828515b1004e78a836c801b042c8ee40038062004c00680090006039493280f08063000c009926500620034004809d01ca3cd41388f2c8063004c006800902ba0b6c018809d25a6394a018c29d02ba004c00680e524ca3caa009c00d001202d4009803102ba094c0728f308063004c00480b5001a03941e84013801202d40068757001202d400680e51e820b7c797400d80060024009818d00ce00c4006843b0732422c16f903a8027000c9328031001a004c21c902280270024001803d015a00c4006801304d2062c0f480c90de900f6018800d0b8e170c32f905904d240ea018c003001a002401890770e1a051a018c009001a000c0c691b3001241bc2e6865d20e500360068003801202d404e85c700061c3438380fa801b0024018803d0116015c0068271007e0104000400d80123d6c0a68f85042200340a34057a4ca022a020c20f008249949008f5d029a3e2201fc0310116004c12a827100ae00240f480eb00c616b42e381cb007e3b92031c031007a022c049814d0012000c9328f8904220036386800d00c5024e00492651eb9022e01e8031001206340588067029a427c0008093062a022c3558f908127004c004902d197603ac3db8273079d022e0048031031a019c84f800100260704089825500ae0c5483e85bf01d6072c1e7803f8f6e4574118403d801200fc01e818d00ce022c049804f01bd024e0048031007a06340338013012640b465d87b701d6427c8ae83cf10ca0002049c03f001200c401e818d00ce022c0f3801304aa0c547c880eb213e0f3c000808d006a211c1184031806200f60048169028e1c3407d403184a60574004818d00ce10ec1cc903e8027002401e80930062034c0ae8253053a3fd40098fee81a700240188ff1062a09c48058ffd0027171c00980d2806303747f880311d0903760ae82db1d01024e004809301fa48440c640b19eb60c547b14093801202d404e80dd0006024c650403d801200f4456803d01620b7c07192112029038e01e80b1061649941db40c98b3e08cc0cf40b1807a48447f9409387721bec3868162807b00240c6809d027e065c7f987bf0b9208240588fbb0bea466c030803d11c610bc04980e3019203bc5a0828505a1065e09f8009013a063413480fd1ffd04fe004809d031a402407ec5c9041202c42fa803f250d03c67978f3704d23cea077ceef1dc209a477340c78252064c38a87bd025a073a062c1290eb502c60329290801b03d404e800d02de05e490c84ba8147028489581b101fa009200bc0eb0341004e08c92e30205) (q (ReplayFast.packedGroup 6 0x7c010801900021fcc2d28327056e218414d904f00522b8482840298cda1b7c947401d8012411c001902100523d7401c8087010602240028dcd252e4e340aa85c90afa4c3c0dc8d5500020f648258235003900a600180050e1a00248109047010602246e78dcd05ca4c5400081910b3e00841329297271a05542e4904d20a206e46aa85b701a649ec825829b209e17fc33686df0d0900860048ffd03d2007e004801f0002000c8108011046603ac772401f8012000c1fe8327262a4f1200cc009000607a40008327262a0adc7ae904f0072166c6cb40038006009c00c401d8b3e002c045829b25fd001601a800902de00cc01a8003003e001400483f3006e03ac044801d00a610e4018401d801200d4001801f07e641dc499801c803f002401a8003003e00841fe401f801200a483f803520ee00dc00f8f6700aa214481a90130fd6439c65d4055801200d4025c3fd000500a6004803501ca00a400f816f02ed00de072803700963d1a01bc009006a03ac0728ecd1e7e000c1f98f33083a00da025c00901ca199c79f403581ca012c00c83fb010e020c044800901d6012402a907f206a3cfc77a8035082e108484280570fee0f7202bc00920fe49cc3b58cbb10ca404c00085a9119e26ba01ac08d006a164400483530fe21fdc3c4876b279e15a44328229210a4cfc00040558872199c7a3404b80320fc41fd800920a6199c8324037806e0fec00c40378136000c0048005011205bc0298033803e05da018d0531dda1074814401f8232460a00ec01f005e053c018801900660074759905301ca3cfc220908707fa3bd400c8005206a014c21092a12109007600c806102f200bc0a7803315e200c400e8037000a114c029401d8062027c079804b1d4a4c5421b801d0faa3b22019c179003201840448eb308a6001c61f401f805e053c018814d025204b40bc804f0032007c0448eb301e63a940668437019e42e408680b301962aba00fc03102f2013c030801f1c063acc7028ef51ece414c0728f3f01a2035c220908700aa0ad4158800104ca00cc80981e904bd0156413830705fe22540878094806303ac070880f1d49007e1ae8179009e006403080550062209c1bd87e1217a343c0668439087603cc8368037000a007c069405586ba0cec1bd87e1217a343c066843901e63bb47af8233006e4c547e64031805e00c402a8ac9050a2d0a018c02f00ae00c45ca8b43193650e4627814110e100c60188a5d04f228ca018c35d067a381c0184057980e01041ae8e2f170d01561a8819d180e01042ce8c2480a705e4030802f04de014c5828c3f019209e413f8be9175206745aa4053825e00ba01bc0e50053199c0108f4708724192010c01907da0fcc07580211dea199c77d402180320fb41f9802f01ca008483f90411e8e00d420e808d006e00a480c403780aa064c12a80c70abe0d4c06287ec804300641f6808900c20084333865d210d00a694b816324a5008603383f307da02642e691290ac2003c0cc401980420064033800902cd008600180db0012006402b802901ca068c07640198006006401b80530bae008408c83b080a700dc029831b04c240d2029c5d700421734759865b1d9100de01b8eb3043600dc0298ebc806f017401b907e80bb017401bc053006d0176185807c805f00bc0048f98805f00bc7c340538232510a017c44d01de01ec20b806d000a39bc01780b103ce17bc05683ef1f1a014c21b806b00fe3ec47bc8779022a19447c18ccb049e0172058c0ef00f619947d780a1089a039c7d8922d01623f52073c0ef00f601b40028e6f005e037421b805101ce3e32036c0ef089a0c2c03692651cdd03a606c816f225501ee074807b000603c41f980ee81e303a40728f0d08723e3203dc0e9089a03c403d926500d903c61fd80ee81d339bc18586651f5e02b407480ef8cce3ea2074c3ef1f1a10dc9508fb0815b39bc017830b089a02d402593151ef224ec2cf81f51da60384786845d0ef6445405640e7a4a63e0a06fc0db000602242f780de81c7184c5ed40df801202d206ec0f501aa05c205cc0cf0172109c935402980520632060c1250fc501669d3835d1af1004e00980e2804b032c9ea401380260094003401383ce002406f802500b2004c1fe405983ce0164919800280b3079c02c800907f6028407591930a0a02cc20785e5085e0d6c28580610c561d4470683170646039c15f8242807f0b9c01f4073825e0d7a02dc3a327a202a2022c00900b60114072826d02aa17241b9824a80b71684a2d40458a1e016a012c0e3004a01142e6801303ce21b4282840f0ade05c41c280c10a1601ca060c0bf08320c12039c7510e06252a009c1e700250116071802503ce0114060810100e60fc406a921b01e501ce43684110a0a142c06081e7016a05c469683850ea20c140438148808b171c4368445081e1794911402581c6009407580e901c6009407580c10169009607183ef0b8e499401280c10142079c022835b2156181c30185f301ba01cc64b83e90a7503769328120808b168c2d08186804b079c07180f1018203742b783a9075a194c022860f1a3a0e5c436850b0822009405a80f90d5e4aec147810701de1252012c1e70ade0ea41d680450ca6036c33f81e71a3a21b4208850b0c1e0e5c0308307060a06cc24a82d7245e0092022c6530182) (ReplayFast.packedGroup 6 0x42404740278026102c03080a9003f0d2c38b85210006033c06c8d030ec221f408491351029005e009801f004e005a00ec639264e42ec2058453112200741a3402988161d9a013c013000a01840548751026e311c3b08109022205d4071401f8026002408c8017800a018461f8c4f0c2602a200ac061001e043c05f8073028a00ba009c013002a004c00b833d274e1f8485e801f08e6000c06a80f506ba00148c7817f015e307a00fc33d274e1f8c3ca8003002603542c48109031d005e00b801300c2001e0048006802f004c007828501be00543978b18802b0cf406093a68027004c19e8d710e5e0d740028c7510f63232009c35d067a4e9c3f080130e2e06540a94013867a00146b8801306ba31cc56086c316c62fd417680ff161e09ec5db4013867a000c00480cf01b2048c6b893a70fc242f4009918f1849004e19e93a70fc600146b8835d00c20a0c2d8887b16aa18645f4400d8006002404040078ea20462002c00500c202a4003800301b222f2003c0030026035400b80cb0e3a013c00280610152001c006860f01560284004810308e6154c2d3819b0812181404b85d3023e22c408582e30236028c1cf88df14d203cc31a919f019a062443e4013802e013c002806100262a3c0548007001a183c055800300122a2c00a8027003e21bc43e870f0e46467c53b833700b629a48f7826b0186055c03a83a104421abc1f2401f800a013c0308013151e02a400a8027151613444008007001a183c85e881911ce05f4184872311061e3c00e84a508d6432c895401d873e10e40004015802a005e027800500c2004c54780a10006002454987511fc6018c5454013800e001403080a9001a183c050804f0012036c0918a9326b221f48cf8a690d1e004a003c67b000e004e06d800500c2013c001916311aa11d40098a2c800f19ec0028061009e003430780ab0142000c0048a8f01b201948b1885d0206029428680eb018602e45458801000e02d403884d11a6204ea00ac003019603640b84011809e12b413e8a7301fe298a002c0050022000c0279429050627fc3d08795050a00543cb80c3023a045c285810906ca005c15c8bfe802f000c06c80a111aa47c4572401580060364050804f0012123442e81090136030c9e881650999004600180d9117a0034307804f28520a0c3d084cd2182030c8d6867b10bd0016008800506ba005401380a50006018403a80170d1e1a2c3a8871d003a020c04380e501d602dc31b401d801a002400185a70a9a183c05583e5013a215c112912f00f2024a00bc0a1009e0024246885d0206042404d83bf1559005600280090006019415c80e8800b003402780030012036400280a5003a005400b810308e60ccc25f8127226e18cc09e8043010e011c0798637019a02ec19b8058803b001400180d90012045c895848d01d611d40df80b4802f000c06c804f001200549b4800500060364030808901d6462c42f400580060364050804f0012001403180e9002a4da2008c01106ba003430780a1009e000c00480d90d4a005c536943d0fc643048d6867b091a458c05e885c802f000c06c835d001a183c027800901ea03740c7810308e619ec19991ad097e21f40938633008642f40bd80871235004600180d900121a941ae800d0c1e013c38487e10fc642f486091ad0cf605fc8b18103008211d400982ed1465003600180d90012000c22280eb016a0f9407b864b014242ac027818722561bfc88685e70d1619cc0218015023e4da2005d30f1f150006001800900560ff40158003001200c400280890e1a0004030800b15c2168483887510e661964839400b806200143868751000600c404480050e1a0c1400080a70056032c0128375107a46c42d28d69008a005a000c0030062001438680890012002c00085a502e646c40308305004a1d42005c03100160044006805f0006007416181e90059007600180050e1a022400e401180060224015800d0012126400f83d91f0a2b840f485a1002208d47c9401f8926000c04191dd236e04140bb400b806600c4002870d0056007c014800d0012402401b80350016000201ac003000a1c3404480090b4a46c401a4037800600143868089014e021c0048f7d029a3d64027806101ca0b944228305080646c491a8739007e0a5c6b4400b8012000c7f8808701120034027800b0b8600d60728402801700ec0048003221a488c808900d046a002c14d82a10c663d62019c003006200143868089014e020c015801f0052002494b815500de0b4c2b185c9271a13041ec8001244606e402280d30ea233ec38e802503060b940198017029a3e4c11a8290802f002400b403380123d9422f8290806300ac010402d8b820f12015c01f0012009c0028eb28053000c004816102be1abc65940218012027200fc0770012006404e401d80c20c1200cc0d900050036001800900323a6c0068f89029e0364823400d801200747ae80191d3600340708f35009a000c02180d9000e027c03782b51ffa0004a1b838700a200b482692a120950076004800d01c23cd400c8e9b000605440a5802b208e3e2406a927d028a0b648288ffd0b7e07bc38d91c108b90036004801901e6007400480191d36411c0a781511f123d74034913705ba003200ec02720a5006600280270012012c004904700060224810801d1ffa))) (q (ReplayFast.packedGroup 4 0x2a2c268806100120014003804f10022a2422980248017013c003800900c2001454480a90902114c52b800101fe0e7c266933110fa42f488b918f005223bc0d540078012013c003800b001e004414280df147500460428010800f001c005c0130021001e030800b000d0046004804f00160014552801d1575002e004804f0016005c5568d7128524f4485e87e10021005e00580138012001402787090fc21f8c85e90c1130618ea006c8ef0051002e004804f00160a0c26687090021002e3f090bd00060354065835d0012013c8c7817f0356049c46540098012001400b812f0026018401384a3188d00260098061015200140018009019e0364091801f1886005c065801300c2124c054801f001a000c06c8005025e0024268800b028a301409d87331231002e00b8493000a04bc00180d909a2009400980610152032c0069261003e2f4c1ba828d00561ccc00d82e91f420bb42e792530faa0f5c21c800a8037032c00180d9019e005c249871d000a008404180eb236e008c024801b08ee39a2010c01709260244010402b804a032c0048745027645f419680e50041009600480011f1e05148be80910049007e205801e802f009c00b80cb002600140308003187e03540078c43015249845e9800d024a1e848c6918f1726301407f88df007a) (q (ReplayFast.packedGroup 1 0xc53480a9260e21f485e91170016114c8c7800114ee0e7c006400b8012013c03080070032003a001c00301b2002c027800700120184007c015151e) (ReplayFast.packedGroup 0 0x24002804f00c2001c5448001003a2a4a000c009000a013c03080071512)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40018 : (runProg 6 (evenMask 217) (s40018,get4 s40018 0) p40018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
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
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h24 h28 h39 h56 h64 h72 h76 h79 h80 h88 h92 h98 h103 h106 h120 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s40018 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,Z7599,(R u1 Z3 1)⟩,⟨Z1018,(R Z4686 u126 126),Z1018,Z1018⟩,⟨(R Z1867 u98 98),(R Z5652 u126 126),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2705,Z6624,Z2705,Z2705⟩⟩,⟨⟨(R u72 Z173 72),Z3875,Z7808,(R u72 Z173 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5135,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u106 Z2174 106),(R Z5816 u126 126),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z2959,(R Z6808 u98 98),Z2959,Z2959⟩⟩,⟨⟨(R u65 Z441 65),Z4295,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 (R Z1462 u76 76) 92),(R Z5380 u126 126),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u109 Z2317 109),Z6102,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3090,(R Z7030 u64 64),Z3090,Z3090⟩⟩,⟨⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z4491,(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5520,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2515 113),(R Z6400 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3359,Z7328,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7733 u98 98),(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R Z4730 u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5679,Z1943,Z1943⟩,⟨Z2751,Z6664,Z2751,Z2751⟩⟩,⟨⟨Z257,Z4130,(R Z7845 u64 64),Z257⟩,⟨Z1327,Z5160,Z1327,Z1327⟩,⟨Z2209,Z5966,Z2209,Z2209⟩,⟨Z3007,Z6851,Z3007,Z3007⟩⟩,⟨⟨(R u106 Z504 106),Z4347,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u93 Z1489 93),(R Z5429 u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),Z6156,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7093,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨(R u39 Z1770 39),Z5546,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),Z6442,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,Z7381,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R (R Z7758 u64 64) u98 98),(R u65 Z64 65)⟩,⟨Z1140,Z5090,Z1140,Z1140⟩,⟨(R u39 Z1996 39),Z5720,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2803 39),Z6696,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R u72 Z288 72),Z4156,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1358,Z5315,Z1358,Z1358⟩,⟨Z2239,Z6012,Z2239,Z2239⟩,⟨Z3037,Z6875,Z3037,Z3037⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4399,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),Z5455,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6220,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3260,Z7152,Z3260,Z3260⟩⟩,⟨⟨Z936,Z4552,Z936,Z936⟩,⟨Z1821,(R Z5584 u126 126),Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R Z6558 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3515,Z7531,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,Z7783,(R u65 Z115 65)⟩,⟨Z1186,Z5112,Z1186,Z1186⟩,⟨Z2067,(R Z5777 u126 126),Z2067,Z2067⟩,⟨(R u56 Z2852 56),Z6756,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4188,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1401,Z5343,Z1401,Z1401⟩,⟨Z2273,(R Z6062 u98 98),Z2273,Z2273⟩,⟨Z3060,(R Z6994 u98 98),Z3060,Z3060⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4446,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5496,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2492 49),Z6350,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3320,Z7265,Z3320,Z3320⟩⟩,⟨⟨Z985,Z4598,Z985,Z985⟩,⟨Z1837,Z5612,Z1837,Z1837⟩,⟨Z2648,Z6590,Z2648,Z2648⟩,⟨Z3614,(R Z7551 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z7605,(R u65 Z19 65)⟩,⟨Z1025,Z4692,Z1025,Z1025⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6632,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3879,(R Z7816 u64 64),(R u72 Z186 72)⟩,⟨Z1254,Z5139,Z1254,Z1254⟩,⟨(R u106 (R Z2184 u98 98) 106),(R Z5860 u126 126),(R u106 (R Z2184 u98 98) 106),(R u106 (R Z2184 u98 98) 106)⟩,⟨Z2976,Z6813,Z2976,Z2976⟩⟩,⟨⟨Z459,(R Z4308 u126 126),Z459,Z459⟩,⟨(R u29 Z1468 29),(R Z5388 u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z6120,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u92 Z3094 92),Z7061,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨(R u80 Z819 80),Z4495,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5527,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6416,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3375,Z7362,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R (R Z7740 u64 64) u98 98),(R u1 Z36 1)⟩,⟨Z1095,Z5074,Z1095,Z1095⟩,⟨Z1966,Z5699,Z1966,Z1966⟩,⟨(R (R Z2781 u120 120) u126 126),(R Z6672 u64 64),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z268 u8 8),Z4138,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u92 Z1335 92),Z5178,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2214 u47 47),Z5980,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3018,Z6857,Z3018,Z3018⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4352,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1493 93),Z5434,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),Z6178,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3183,(R Z7106 u64 64),Z3183,Z3183⟩⟩,⟨⟨Z908,Z4533,Z908,Z908⟩,⟨Z1799,Z5553,Z1799,Z1799⟩,⟨(R u113 Z2555 113),(R Z6534 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R Z7387 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3774,Z7770,(R Z87 u98 98)⟩,⟨(R Z1145 u88 88),Z5096,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u39 Z2002 39) u47 47),Z5738,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6712 u64 64),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z293,Z4169,Z293,Z293⟩,⟨Z1380,Z5321,Z1380,Z1380⟩,⟨Z2247,Z6020,Z2247,Z2247⟩,⟨Z3043,(R Z6880 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4404,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1509 29),(R Z5462 u126 126),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),(R Z6256 u98 98),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3297,Z7165,Z3297,Z3297⟩⟩,⟨⟨Z957,Z4568,Z957,Z957⟩,⟨Z1825,Z5589,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R (R Z6566 u64 64) u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3563,Z7535,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3855,Z7789,(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),Z5116,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2077 u103 103) u120 120),Z5782,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6766,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4258,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1412,Z5358,Z1412,Z1412⟩,⟨(R u106 Z2282 106),Z6074,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3077 u28 28) u64 64),Z7003,(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4451,(R (R Z694 u13 13) u16 16),(R (R Z694 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),(R Z5501 u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2498 49),Z6368,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3327,Z7273,Z3327,Z3327⟩⟩,⟨⟨(R u24 Z990 24),Z4603,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1849,Z5619,Z1849,Z1849⟩,⟨Z2668,(R Z6598 u64 64),Z2668,Z2668⟩,⟨Z3619,Z7559,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7609,(R u65 Z23 65)⟩,⟨(R u92 Z1035 92),(R Z4702 u126 126),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u109 Z1906 109),Z5666,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2736 56),Z6646,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u1 Z201 1),Z3884,Z7825,(R u1 Z201 1)⟩,⟨(R u93 Z1287 93),(R Z5146 u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 (R Z2188 u98 98) 106),Z5867,(R u106 (R Z2188 u98 98) 106),(R u106 (R Z2188 u98 98) 106)⟩,⟨(R u106 Z2992 106),(R Z6840 u98 98),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u12 Z471 12),Z4318,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1474 29),Z5407,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2325 109),Z6136,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u92 Z3098 92),(R Z7085 u98 98),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4507 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5532,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),Z6424,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3439,Z7371,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7744 u98 98),(R u1 Z40 1)⟩,⟨(R u24 Z1106 24),Z5079,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1974,(R Z5707 u126 126),Z1974,Z1974⟩,⟨(R Z2785 u126 126),Z6680,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u72 Z276 72),Z4144,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u92 Z1345 92),Z5184,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2222,Z5996,Z2222,Z2222⟩,⟨Z3025,Z6861,Z3025,Z3025⟩⟩,⟨⟨(R u12 Z521 12),(R Z4364 u126 126),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R u93 Z1497 93),(R Z5441 u126 126),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2409 109),Z6198,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7131 u98 98),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z923,Z4542,Z923,Z923⟩,⟨(R Z1812 u103 103),Z5558,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2577 49),(R Z6542 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3495,(R Z7394 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3800,Z7774,(R u1 Z91 1)⟩,⟨(R u24 Z1149 24),Z5101,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u39 Z2032 39),Z5744,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6734,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4178,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,⟨(R Z1385 u28 28),Z5328,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u12 Z2252 12),(R Z6028 u64 64),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3047,Z6925,Z3047,Z3047⟩⟩,⟨⟨(R u12 Z580 12),Z4421,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1531 93),(R Z5471 u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2476 80),Z6270,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3312 u120 120) u126 126),Z7174,(R (R Z3312 u120 120) u126 126),(R (R Z3312 u120 120) u126 126)⟩⟩,⟨⟨Z967,Z4578,Z967,Z967⟩,⟨Z1829,Z5598,Z1829,Z1829⟩,⟨(R u113 Z2615 113),Z6574,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3574,Z7540,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,Z7798,(R u65 Z129 65)⟩,⟨(R Z1199 u88 88),Z5124,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2107 u42 42),Z5804,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2907 49),Z6793,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4266,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u92 Z1444 92),Z5367,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2299 45),Z6084,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u92 Z3082 92),Z7010,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4463 u126 126),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1583 93),(R Z5508 u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z6378,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,Z7312,Z3335,Z3335⟩⟩,⟨⟨(R u24 Z996 24),(R Z4614 u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1853,Z5638,Z1853,Z1853⟩,⟨(R Z2675 u120 120),Z6606,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3635,(R Z7589 u98 98),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R Z7622 u64 64),(R u65 Z27 65)⟩,⟨(R u29 Z1050 29),Z4708,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1934,Z5674,Z1934,Z1934⟩,⟨(R u56 Z2746 56),Z6656,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z244,Z3938,Z7835,Z244⟩,⟨Z1304,Z5152,Z1304,Z1304⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨Z3003,(R (R Z6847 u64 64) u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u106 Z492 106),Z4332,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u93 Z1485 93),(R Z5417 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6146,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7089,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4515,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1735,Z5539,Z1735,Z1735⟩,⟨(R u49 Z2529 49),Z6432,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3455,(R Z7376 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R Z7749 u98 98),(R u1 Z44 1)⟩,⟨Z1114,(R Z5086 u126 126),Z1114,Z1114⟩,⟨(R u39 Z1984 39),Z5714,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6688 u64 64),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u72 Z284 72),Z4151,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u92 Z1349 92),Z5191,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2235,Z6004,Z2235,Z2235⟩,⟨Z3031,(R Z6868 u64 64),Z3031,Z3031⟩⟩,⟨⟨Z528,Z4383,Z528,Z528⟩,⟨(R u29 Z1501 29),Z5448,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3246,Z7139,Z3246,Z3246⟩⟩,⟨⟨Z931,(R Z4547 u126 126),Z931,Z931⟩,⟨(R Z1817 u103 103),Z5576,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2587 49),(R Z6550 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3501,(R Z7523 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,Z7778,(R u1 Z101 1)⟩,⟨(R u24 Z1158 24),Z5105,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5751,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R Z6747 u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u72 Z329 72),(R Z4183 u126 126),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u92 Z1394 92),Z5334,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2263 u42 42),Z6046,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3051,Z6952,Z3051,Z3051⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4432,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1554 29),Z5478,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u80 Z2480 80),Z6280,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨(R (R Z3316 u120 120) u126 126),Z7219,(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨Z980,(R Z4583 u126 126),Z980,Z980⟩,⟨Z1833,(R Z5606 u126 126),Z1833,Z1833⟩,⟨(R u56 Z2639 56),Z6582,(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3591,Z7544,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3866,Z7803,(R u12 Z149 12)⟩,⟨(R u24 Z1206 24),Z5128,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2121 109),(R Z5809 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6801,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z414 1),Z4280,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1452 92),Z5373,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u109 Z2313 109),Z6092,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3086,(R Z7021 u64 64),Z3086,Z3086⟩⟩,⟨⟨Z722,Z4470,Z722,Z722⟩,⟨Z1606,Z5515,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6386,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R Z7319 u64 64),Z3351,Z3351⟩⟩,⟨⟨Z1005,Z4620,Z1005,Z1005⟩,⟨Z1863,Z5644,Z1863,Z1863⟩,⟨(R Z2679 u120 120),Z6614,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3642,(R Z7593 u98 98),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3653,Z7600,(R u1 Z8 1)⟩,⟨Z1019,(R Z4687 u126 126),Z1019,Z1019⟩,⟨(R Z1868 u98 98),Z5653,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2708 113),(R Z6626 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3876,Z7810,(R u72 Z174 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z5136 u126 126),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u106 Z2175 106),Z5854,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2964,Z6809,Z2964,Z2964⟩⟩,⟨⟨(R u65 Z446 65),Z4296,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 (R Z1463 u76 76) 92),Z5381,(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u109 Z2318 109),Z6106,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u92 Z3091 92),Z7054,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨(R (R u15 (R Z750 u13 13) 15) u47 47),Z4492,(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u92 Z1645 92),Z5521,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2516 113),(R Z6410 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3366,(R Z7331 u64 64),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R Z7734 u98 98),(R u65 Z32 65)⟩,⟨(R u93 Z1077 93),(R Z4731 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1945,Z5693,Z1945,Z1945⟩,⟨Z2754,Z6666,Z2754,Z2754⟩⟩,⟨⟨Z264,Z4132,Z7846,Z264⟩,⟨(R Z1328 u28 28),Z5162,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R Z2210 u47 47),Z5968,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3009,Z6853,Z3009,Z3009⟩⟩,⟨⟨(R u106 Z505 106),Z4348,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u93 Z1490 93),Z5431,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z6162,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3180 u64 64),(R Z7094 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z894,Z4530,Z894,Z894⟩,⟨(R u39 Z1782 39),Z5548,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2550 113),Z6444,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,(R Z7382 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3767,(R Z7761 u98 98),(R u65 Z66 65)⟩,⟨(R Z1142 u88 88),Z5091,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5722,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u39 Z2807 39),(R Z6700 u64 64),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u72 Z289 72),Z4166,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1360,Z5316,Z1360,Z1360⟩,⟨Z2240,Z6014,Z2240,Z2240⟩,⟨Z3038,Z6876,Z3038,Z3038⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4400,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1506 29),Z5458,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z6238,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3261,Z7154,Z3261,Z3261⟩⟩,⟨⟨Z941,Z4555,Z941,Z941⟩,⟨Z1822,Z5585,Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R Z6560 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3517,Z7532,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,Z7785,(R u65 Z116 65)⟩,⟨Z1187,(R Z5113 u126 126),Z1187,Z1187⟩,⟨(R u72 Z2069 72),Z5778,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6759,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R u72 Z383 72),Z4254,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1402,Z5347,Z1402,Z1402⟩,⟨Z2274,Z6066,Z2274,Z2274⟩,⟨Z3066,(R (R Z7000 u64 64) u98 98),Z3066,Z3066⟩⟩,⟨⟨Z671,Z4447,Z671,Z671⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5497 u126 126),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2493 49),Z6352,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3323,Z7266,Z3323,Z3323⟩⟩,⟨⟨Z986,Z4599,Z986,Z986⟩,⟨Z1838,Z5614,Z1838,Z1838⟩,⟨Z2652,Z6592,Z2652,Z2652⟩,⟨Z3615,Z7553,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,Z7606,(R u65 Z20 65)⟩,⟨(R u92 Z1029 92),Z4698,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5660,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),Z6634,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3880,Z7819,(R Z191 u76 76)⟩,⟨(R u29 Z1255 29),Z5142,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2185 106),Z5861,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u106 Z2982 106),Z6815,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u12 Z460 12),Z4310,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u29 Z1469 29),Z5403,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z6130 u98 98),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3095,Z7064,Z3095,Z3095⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4496,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5529,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6418,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3432,Z7363,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,(R Z7741 u98 98),(R u1 Z37 1)⟩,⟨(R u24 Z1096 24),Z5076,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1971 u98 98),(R Z5700 u126 126),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6674,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z269 u8 8),Z4139,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u92 Z1336 92),Z5180,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2217,(R Z5990 u98 98),Z2217,Z2217⟩,⟨Z3020,Z6858,Z3020,Z3020⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4358,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1494 93),Z5437,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6182,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3211,(R Z7128 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z920,Z4534,Z920,Z920⟩,⟨Z1800,Z5554,Z1800,Z1800⟩,⟨(R u113 Z2557 113),(R Z6536 u98 98),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3488,Z7389,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3793,Z7771,Z88⟩,⟨Z1146,Z5097,Z1146,Z1146⟩,⟨(R (R u39 Z2003 39) u47 47),Z5740,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R Z2835 u120 120),(R Z6721 u98 98),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z298,Z4170,Z298,Z298⟩,⟨(R Z1381 u28 28),Z5322,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2248,Z6022,Z2248,Z2248⟩,⟨Z3044,Z6887,Z3044,Z3044⟩⟩,⟨⟨(R u12 Z567 12),(R Z4414 u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1510 29),Z5463,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2472,Z6258,Z2472,Z2472⟩,⟨Z3300,(R Z7166 u64 64),Z3300,Z3300⟩⟩,⟨⟨Z959,Z4569,Z959,Z959⟩,⟨Z1826,Z5592,Z1826,Z1826⟩,⟨(R u113 Z2612 113),(R (R Z6568 u64 64) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3564,Z7536,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3856,(R Z7790 u64 64),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),Z5118,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,(R Z5786 u126 126),Z2083,Z2083⟩,⟨Z2893,Z6770,Z2893,Z2893⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4260,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u92 Z1440 92),(R Z5361 u126 126),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2285,Z6078,Z2285,Z2285⟩,⟨(R (R Z3078 u28 28) u64 64),Z7004,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4452,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5502,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2503 49),Z6370,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3328,(R Z7277 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z992,Z4604,Z992,Z992⟩,⟨Z1850,Z5620,Z1850,Z1850⟩,⟨Z2669,(R Z6600 u64 64),Z2669,Z2669⟩,⟨Z3620,(R Z7560 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3684,(R Z7611 u64 64),(R u65 Z24 65)⟩,⟨(R Z1038 u88 88),(R Z4703 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1917 109),Z5667,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2737 56),(R Z6650 u64 64),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R Z218 u13 13),Z3885,(R Z7826 u64 64),(R Z218 u13 13)⟩,⟨(R u93 Z1292 93),Z5147,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R Z5868 u126 126),Z2189,Z2189⟩,⟨(R Z2994 u126 126),(R Z6841 u98 98),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R u12 Z473 12),Z4322,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u29 Z1476 29),Z5409,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),Z6138,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3099,Z7086,Z3099,Z3099⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4508 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5533,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),Z6426,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,Z7372,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R Z7746 u98 98),(R u1 Z41 1)⟩,⟨(R u24 Z1107 24),Z5082,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1975 u98 98),Z5708,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6682,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z277 72),Z4146,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u92 Z1346 92),(R Z5185 u126 126),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2223,Z5998,Z2223,Z2223⟩,⟨Z3026,(R Z6862 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z522 12),Z4369,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1498 93),Z5442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2411 109),Z6200,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3242,(R (R Z7136 u64 64) u98 98),Z3242,Z3242⟩⟩,⟨⟨Z926,Z4543,Z926,Z926⟩,⟨(R Z1813 u103 103),Z5572,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6544 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3496,Z7493,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3801,(R Z7775 u64 64),(R u1 Z92 1)⟩,⟨(R u24 Z1151 24),Z5102,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u56 (R u39 Z2033 39) 56),(R Z5745 u126 126),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2839 u103 103),(R Z6738 u98 98),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u39 Z316 39),Z4179,(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u92 Z1388 92),Z5329,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u12 Z2260 12),Z6030,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3048,(R Z6931 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4422,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1532 93),Z5472,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2477 80),Z6272,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3313 u126 126),Z7181,(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨Z968,Z4579,Z968,Z968⟩,⟨Z1830,Z5599,Z1830,Z1830⟩,⟨(R u113 Z2616 113),Z6576,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3575,Z7541,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,Z7799,(R u65 Z130 65)⟩,⟨Z1200,(R Z5125 u126 126),Z1200,Z1200⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5805 u126 126),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u113 Z2921 113),Z6797,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4270,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u92 Z1446 92),Z5368,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2300 45),Z6086,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3083,Z7011,Z3083,Z3083⟩⟩,⟨⟨(R u80 Z710 80),(R Z4464 u126 126),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1590 93),Z5509,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6380,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,Z7313,Z3337,Z3337⟩⟩,⟨⟨Z999,(R Z4615 u126 126),Z999,Z999⟩,⟨Z1854,Z5640,Z1854,Z1854⟩,⟨(R Z2676 u120 120),Z6608,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3637,(R Z7590 u98 98),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,Z7625,(R u65 Z28 65)⟩,⟨(R u29 Z1051 29),(R Z4722 u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1936,Z5675,Z1936,Z1936⟩,⟨(R u56 Z2748 56),Z6658,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z247,Z3950,(R Z7836 u64 64),Z247⟩,⟨Z1307,(R Z5155 u126 126),Z1307,Z1307⟩,⟨Z2199,Z5960,Z2199,Z2199⟩,⟨Z3004,Z6848,Z3004,Z3004⟩⟩,⟨⟨(R u106 Z495 106),Z4334,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u93 Z1486 93),Z5418,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6148,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7090,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1736 u42 42),(R Z5540 u126 126),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2530 49),Z6434,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3456,Z7377,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7750 u98 98),(R u1 Z45 1)⟩,⟨Z1127,Z5087,Z1127,Z1127⟩,⟨(R u39 Z1987 39),(R Z5715 u126 126),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2796 56),Z6690,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u72 Z285 72),Z4152,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1350,(R Z5192 u126 126),Z1350,Z1350⟩,⟨Z2236,Z6006,Z2236,Z2236⟩,⟨Z3032,Z6869,Z3032,Z3032⟩⟩,⟨⟨(R u15 Z531 15),Z4384,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u29 Z1502 29),Z5449,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z6212,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3254,Z7145,Z3254,Z3254⟩⟩,⟨⟨Z932,(R Z4548 u126 126),Z932,Z932⟩,⟨Z1818,Z5578,Z1818,Z1818⟩,⟨(R u49 Z2588 49),(R Z6552 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3503,(R Z7524 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,Z7780,(R u1 Z102 1)⟩,⟨Z1160,Z5106,Z1160,Z1160⟩,⟨(R u56 Z2042 56),(R Z5752 u126 126),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2846 56),Z6750,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4184 u126 126),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u92 Z1395 92),Z5335,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u106 Z2269 106),Z6048,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3052,Z6956,Z3052,Z3052⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4434,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),(R Z5479 u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u80 Z2481 80),(R Z6290 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3317,(R Z7249 u98 98),Z3317,Z3317⟩⟩,⟨⟨Z981,(R Z4584 u126 126),Z981,Z981⟩,⟨Z1834,Z5607,Z1834,Z1834⟩,⟨(R u56 Z2645 56),Z6584,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3594,(R Z7545 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3868,Z7804,(R u12 Z150 12)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5129,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2122 109),Z5810,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,Z6802,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z415 1),Z4292,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1454 92),Z5376,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 Z2314 109),Z6094,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u92 Z3087 92),(R Z7026 u64 64),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4471,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5516,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),Z6390,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,Z7323,Z3352,Z3352⟩⟩,⟨⟨(R u24 Z1008 24),Z4675,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1864,(R Z5645 u126 126),Z1864,Z1864⟩,⟨(R Z2680 u120 120),Z6616,(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3644,(R (R Z7596 u64 64) u98 98),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3656,Z7601,(R u1 Z11 1)⟩,⟨(R u92 Z1023 92),(R Z4688 u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1869,Z5654,Z1869,Z1869⟩,⟨(R u113 Z2713 113),(R Z6628 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3877,(R Z7811 u64 64),(R u72 Z179 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5137,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u106 Z2178 106),(R Z5855 u126 126),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2970 u42 42),Z6810,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z4302,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5384,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u109 Z2319 109),Z6114,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3092,Z7055,Z3092,Z3092⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4493,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5523,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2517 113),(R Z6412 u98 98),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3372,(R Z7354 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7735 u98 98),(R u65 Z34 65)⟩,⟨(R u93 Z1082 93),(R Z4732 u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1948,(R Z5696 u126 126),Z1948,Z1948⟩,⟨Z2770,Z6668,Z2770,Z2770⟩⟩,⟨⟨Z265,Z4134,(R Z7848 u64 64),Z265⟩,⟨(R Z1329 u28 28),(R Z5163 u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R Z2211 u47 47),Z5974,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3011,(R Z6855 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R Z506 u76 76),Z4350,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1491 93),Z5432,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),(R Z6166 u64 64),(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3181 u64 64),Z7099,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z906,Z4531,Z906,Z906⟩,⟨(R u39 Z1783 39),(R Z5549 u126 126),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2552 113),(R Z6446 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3464,Z7383,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3771,(R (R Z7762 u64 64) u98 98),(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),Z5092,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u39 Z1999 39) u47 47),(R Z5723 u126 126),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2828,(R Z6706 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z290,Z4167,Z290,Z290⟩,⟨Z1374,Z5317,Z1374,Z1374⟩,⟨Z2241,Z6016,Z2241,Z2241⟩,⟨Z3041,(R Z6877 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4402,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1507 29),Z5459,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2468 80),Z6242,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3263,(R Z7157 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z944,Z4556,Z944,Z944⟩,⟨Z1823,(R Z5586 u126 126),Z1823,Z1823⟩,⟨(R u113 Z2603 113),(R Z6562 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3546,Z7533,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3850,(R Z7786 u64 64),(R u65 Z117 65)⟩,⟨Z1192,Z5114,Z1192,Z1192⟩,⟨(R u72 Z2071 72),Z5780,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6760,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4256,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1404,(R Z5350 u126 126),Z1404,Z1404⟩,⟨(R u106 Z2279 106),Z6068,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7001,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4449,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1566 29),Z5498,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2494 49),(R Z6362 u98 98),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3325,Z7267,Z3325,Z3325⟩⟩,⟨⟨Z988,Z4600,Z988,Z988⟩,⟨Z1839,(R Z5615 u126 126),Z1839,Z1839⟩,⟨Z2662,Z6594,Z2662,Z2662⟩,⟨Z3616,(R Z7556 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,Z7607,(R u65 Z21 65)⟩,⟨(R u92 Z1030 92),Z4699,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5661 u126 126),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2731,Z6638,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),Z3881,(R Z7822 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),Z5143,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 (R Z2186 u98 98) 106),(R Z5862 u126 126),(R u106 (R Z2186 u98 98) 106),(R u106 (R Z2186 u98 98) 106)⟩,⟨(R u106 Z2986 106),(R Z6817 u64 64),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u12 Z462 12),Z4314,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1472 29),Z5405,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2323 109),(R Z6132 u98 98),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u92 Z3096 92),(R Z7067 u64 64),(R u92 Z3096 92),(R u92 Z3096 92)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4502,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5530 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,Z6420,Z2522,Z2522⟩,⟨Z3433,(R Z7369 u64 64),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R Z7742 u98 98),(R u1 Z38 1)⟩,⟨(R u24 Z1098 24),Z5077,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R Z1972 u98 98),Z5701,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R Z2783 u120 120),Z6676,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z270 u8 8),Z4142,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1341,(R Z5181 u126 126),Z1341,Z1341⟩,⟨Z2219,(R Z5992 u98 98),Z2219,Z2219⟩,⟨Z3021,Z6859,Z3021,Z3021⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4362 u126 126),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1495 93),Z5438,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6194 u98 98),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7129 u98 98),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z921,Z4535,Z921,Z921⟩,⟨Z1801,Z5556,Z1801,Z1801⟩,⟨Z2575,(R Z6538 u98 98),Z2575,Z2575⟩,⟨Z3489,Z7390,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,Z7772,(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5099,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2030,(R Z5741 u126 126),Z2030,Z2030⟩,⟨(R (R Z2836 u103 103) u120 120),Z6723,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z300,Z4171,Z300,Z300⟩,⟨(R Z1383 u28 28),(R Z5325 u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u12 Z2249 12),Z6024,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3045,(R Z6900 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z569 12),(R Z4415 u126 126),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1527 93),Z5464,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2473,Z6262,Z2473,Z2473⟩,⟨Z3309,(R Z7169 u64 64),Z3309,Z3309⟩⟩,⟨⟨Z960,Z4571,Z960,Z960⟩,⟨Z1827,Z5593,Z1827,Z1827⟩,⟨(R u113 Z2613 113),Z6570,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3566,(R Z7538 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3857,(R Z7793 u64 64),(R u65 Z127 65)⟩,⟨(R Z1197 u88 88),Z5121,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2095 45),Z5787,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u49 Z2895 49),Z6774,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z392 72),Z4262,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u92 Z1441 92),Z5363,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R Z2293 u76 76),Z6080,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3079,(R Z7008 u64 64),Z3079,Z3079⟩⟩,⟨⟨(R Z696 u13 13),(R Z4461 u126 126),(R Z696 u13 13),(R Z696 u13 13)⟩,⟨(R u93 Z1580 93),(R Z5506 u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6372,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3331,(R Z7282 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z993,Z4611,Z993,Z993⟩,⟨Z1851,Z5622,Z1851,Z1851⟩,⟨Z2670,Z6602,Z2670,Z2670⟩,⟨Z3632,(R Z7563 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z7612,(R u65 Z25 65)⟩,⟨Z1042,(R Z4704 u126 126),Z1042,Z1042⟩,⟨(R Z1920 u103 103),(R Z5670 u126 126),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2742,(R Z6652 u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R Z7832 u64 64),(R u65 Z221 65)⟩,⟨(R u93 Z1293 93),Z5148,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2191,(R Z5872 u126 126),Z2191,Z2191⟩,⟨Z2999,(R Z6842 u98 98),Z2999,Z2999⟩⟩,⟨⟨Z476,Z4326,Z476,Z476⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5410 u126 126),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2328 109),Z6140,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3105,Z7087,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4513,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5536,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),Z6428,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3452,Z7373,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R (R Z7747 u64 64) u98 98),(R u1 Z42 1)⟩,⟨(R u24 Z1108 24),Z5083,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1976 u98 98),Z5711,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2787,Z6683,Z2787,Z2787⟩⟩,⟨⟨Z281,Z4147,Z281,Z281⟩,⟨(R u92 Z1347 92),Z5186,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2224,Z6000,Z2224,Z2224⟩,⟨Z3028,Z6863,Z3028,Z3028⟩⟩,⟨⟨(R u15 Z524 15),Z4381,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1499 93),Z5443,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z6202,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3243,Z7137,Z3243,Z3243⟩⟩,⟨⟨Z927,(R Z4545 u126 126),Z927,Z927⟩,⟨(R Z1814 u103 103),Z5574,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6546 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,Z7494,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3806,Z7776,(R u1 Z99 1)⟩,⟨(R u24 Z1154 24),Z5103,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z2035 39),Z5746,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u56 Z2841 56),Z6740,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4180,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,⟨(R u92 Z1391 92),Z5330,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u12 Z2261 12),Z6032,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3049,Z6950,Z3049,Z3049⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4426,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1534 93),Z5475,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2478,Z6274,Z2478,Z2478⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7187 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z972,Z4580,Z972,Z972⟩,⟨Z1831,Z5602,Z1831,Z1831⟩,⟨(R u113 Z2617 113),Z6578,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3578,Z7542,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z139,Z3861,Z7801,Z139⟩,⟨(R u24 Z1203 24),Z5126,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5806,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u113 Z2933 113),Z6798,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z406,Z4274,Z406,Z406⟩,⟨(R u92 Z1448 92),Z5370,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2306 45),Z6088,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3084,(R Z7015 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u80 Z711 80),Z4466,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1592 93),Z5510,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6382,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,Z7315,Z3339,Z3339⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4616 u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1861,(R Z5641 u126 126),Z1861,Z1861⟩,⟨(R Z2677 u120 120),Z6610,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3639,(R Z7591 u98 98),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7626 u64 64),(R u65 Z29 65)⟩,⟨Z1065,(R Z4723 u126 126),Z1065,Z1065⟩,⟨Z1937,Z5677,Z1937,Z1937⟩,⟨(R u56 Z2749 56),Z6660,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z255,Z4126,(R Z7839 u64 64),Z255⟩,⟨Z1317,Z5156,Z1317,Z1317⟩,⟨Z2203,Z5962,Z2203,Z2203⟩,⟨Z3005,Z6849,Z3005,Z3005⟩⟩,⟨⟨Z502,Z4336,Z502,Z502⟩,⟨(R u93 Z1487 93),Z5419,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6150,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7091,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4518,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1737 u42 42),Z5541,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2531 49),Z6436,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,Z7378,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R (R Z7753 u64 64) u98 98),(R u65 Z62 65)⟩,⟨Z1128,Z5088,Z1128,Z1128⟩,⟨(R u39 Z1990 39),Z5716,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6692,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u72 Z286 72),Z4154,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1352,Z5313,Z1352,Z1352⟩,⟨Z2237,Z6008,Z2237,Z2237⟩,⟨Z3033,(R Z6873 u64 64),Z3033,Z3033⟩⟩,⟨⟨Z554,Z4386,Z554,Z554⟩,⟨(R u29 Z1503 29),(R Z5452 u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6214,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3258,Z7146,Z3258,Z3258⟩⟩,⟨⟨Z933,Z4550,Z933,Z933⟩,⟨Z1819,(R Z5579 u126 126),Z1819,Z1819⟩,⟨(R u49 Z2589 49),(R Z6554 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3505,(R Z7525 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3830,(R Z7781 u64 64),(R u1 Z103 1)⟩,⟨Z1165,Z5109,Z1165,Z1165⟩,⟨(R u56 Z2044 56),Z5774,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6751,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4186,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u92 Z1396 92),Z5337,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u106 Z2270 106),Z6050,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3054,(R Z6958 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4435,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5480,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨Z2482,(R Z6291 u64 64),Z2482,Z2482⟩,⟨Z3318,Z7257,Z3318,Z3318⟩⟩,⟨⟨Z983,Z4586,Z983,Z983⟩,⟨Z1835,Z5608,Z1835,Z1835⟩,⟨(R u56 Z2646 56),Z6586,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3595,Z7546,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3873,Z7806,(R u12 Z161 12)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5132,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u106 Z2165 106),(R Z5814 u126 126),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2947,Z6803,Z2947,Z2947⟩⟩,⟨⟨(R u65 Z434 65),Z4293,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1457 92),Z5377,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u109 Z2315 109),Z6096,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u92 Z3088 92),Z7028,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4472,(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5518,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u113 Z2513 113),Z6394,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3353,Z7324,Z3353,Z3353⟩⟩,⟨⟨(R Z1013 u28 28),Z4676,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R Z1865 u98 98),Z5646,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2681,Z6620,Z2681,Z2681⟩,⟨Z3647,Z7597,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R Z7604 u64 64),(R u1 Z18 1)⟩,⟨(R u92 Z1024 92),Z4691,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1870 u98 98),Z5657,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2714 113),Z6630,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3878,(R Z7814 u64 64),(R u72 Z180 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5138,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u106 (R Z2183 u98 98) 106),Z5856,(R u106 (R Z2183 u98 98) 106),(R u106 (R Z2183 u98 98) 106)⟩,⟨(R u106 Z2975 106),Z6811,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z455,(R Z4306 u126 126),Z455,Z455⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5385,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u109 Z2320 109),Z6118,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u92 Z3093 92),Z7059,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4494,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1659,Z5526,Z1659,Z1659⟩,⟨(R u113 Z2518 113),Z6414,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3373,(R (R Z7361 u64 64) u98 98),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7736 u98 98),Z35⟩,⟨(R u93 Z1083 93),Z5073,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,Z5697,Z1960,Z1960⟩,⟨Z2779,(R Z6670 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z267,Z4136,(R Z7851 u64 64),Z267⟩,⟨(R Z1330 u28 28),Z5164,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2212 u47 47),Z5978,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3015,Z6856,Z3015,Z3015⟩⟩,⟨⟨Z512,Z4351,Z512,Z512⟩,⟨(R u93 Z1492 93),Z5433,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2357 109),(R Z6168 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3182 u64 64),Z7103,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z907,Z4532,Z907,Z907⟩,⟨Z1789,Z5550,Z1789,Z1789⟩,⟨(R u113 Z2553 113),(R Z6448 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3465,Z7384,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7769,(R u65 Z69 65)⟩,⟨(R Z1144 u88 88),Z5093,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5724,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2831,(R Z6708 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z292,Z4168,Z292,Z292⟩,⟨Z1377,Z5318,Z1377,Z1377⟩,⟨Z2242,Z6018,Z2242,Z2242⟩,⟨Z3042,Z6878,Z3042,Z3042⟩⟩,⟨⟨(R Z562 u76 76),Z4403,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1508 29),Z5461,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),(R Z6254 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3296,(R Z7162 u64 64),Z3296,Z3296⟩⟩,⟨⟨Z946,Z4567,Z946,Z946⟩,⟨Z1824,Z5587,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z6564 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3547,Z7534,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,Z7787,(R u65 Z118 65)⟩,⟨Z1193,Z5115,Z1193,Z1193⟩,⟨(R u72 Z2074 72),(R Z5781 u126 126),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z6763 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u72 Z386 72),Z4257,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1406,Z5353,Z1406,Z1406⟩,⟨(R u106 Z2280 106),Z6070,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7002,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4450,(R (R Z693 u13 13) u16 16),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5500,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3326,(R Z7271 u64 64),Z3326,Z3326⟩⟩,⟨⟨Z989,Z4602,Z989,Z989⟩,⟨Z1844,Z5616,Z1844,Z1844⟩,⟨Z2664,Z6596,Z2664,Z2664⟩,⟨Z3618,Z7558,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,Z7608,(R u65 Z22 65)⟩,⟨Z1031,Z4700,Z1031,Z1031⟩,⟨(R u109 Z1905 109),Z5662,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6640,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z200 1),Z3882,Z7824,(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),Z5145,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5866 u126 126),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z2988 106),(R Z6839 u98 98),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u12 Z470 12),Z4316,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1473 29),(R Z5406 u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6134,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u92 Z3097 92),Z7082,(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z830,(R Z4506 u126 126),Z830,Z830⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2524 49),Z6422,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7370,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R Z7743 u98 98),(R u1 Z39 1)⟩,⟨Z1102,Z5078,Z1102,Z1102⟩,⟨(R Z1973 u98 98),(R Z5705 u126 126),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6678,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R u72 Z275 72),Z4143,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u92 Z1344 92),Z5182,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2220,Z5994,Z2220,Z2220⟩,⟨Z3023,Z6860,Z3023,Z3023⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z4363 u126 126),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1496 93),Z5440,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2364 109),(R Z6196 u98 98),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7130 u98 98),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z922,Z4536,Z922,Z922⟩,⟨Z1811,(R Z5557 u126 126),Z1811,Z1811⟩,⟨(R u49 Z2576 49),(R Z6540 u98 98),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3491,(R Z7391 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,Z7773,(R u1 Z90 1)⟩,⟨Z1148,(R Z5100 u126 126),Z1148,Z1148⟩,⟨(R u39 Z2031 39),Z5742,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6730 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u15 Z314 15),Z4172,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1384 u28 28),Z5326,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u12 Z2251 12),(R Z6026 u64 64),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3046,Z6923,Z3046,Z3046⟩⟩,⟨⟨(R u12 Z574 12),(R Z4416 u126 126),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1528 93),Z5467,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2474 80),Z6266,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R (R Z3311 u120 120) u126 126),(R Z7172 u64 64),(R (R Z3311 u120 120) u126 126),(R (R Z3311 u120 120) u126 126)⟩⟩,⟨⟨Z962,Z4572,Z962,Z962⟩,⟨Z1828,(R Z5596 u126 126),Z1828,Z1828⟩,⟨(R u113 Z2614 113),Z6572,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,Z7539,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,Z7797,(R u65 Z128 65)⟩,⟨(R Z1198 u88 88),Z5122,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2096 45),(R Z5788 u126 126),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u49 Z2901 49),(R Z6778 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4265,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u92 Z1443 92),Z5364,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u45 Z2298 45),Z6082,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3080,Z7009,Z3080,Z3080⟩⟩,⟨⟨(R u80 Z708 80),(R Z4462 u126 126),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1581 93),Z5507,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z6374,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,Z7285,Z3333,Z3333⟩⟩,⟨⟨(R u24 Z995 24),Z4612,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1852,(R Z5623 u126 126),Z1852,Z1852⟩,⟨Z2674,Z6604,Z2674,Z2674⟩,⟨Z3633,(R Z7588 u98 98),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,Z7613,(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),Z4707,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1924,Z5671,Z1924,Z1924⟩,⟨Z2743,Z6654,Z2743,Z2743⟩⟩,⟨⟨(R u65 Z227 65),Z3934,Z7833,(R u65 Z227 65)⟩,⟨(R u93 Z1299 93),Z5151,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,Z5954,Z2197,Z2197⟩,⟨Z3002,(R Z6843 u98 98),Z3002,Z3002⟩⟩,⟨⟨Z491,Z4329,Z491,Z491⟩,⟨(R u93 Z1484 93),Z5411,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6142,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7088,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4514,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1734 u42 42),Z5537,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2528 49),Z6430,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3454,Z7375,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R Z7748 u98 98),(R u1 Z43 1)⟩,⟨(R u24 Z1111 24),Z5085,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u39 Z1983 39),Z5712,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 (R u39 Z2793 39) 56),Z6684,(R u56 (R u39 Z2793 39) 56),(R u56 (R u39 Z2793 39) 56)⟩⟩,⟨⟨Z283,Z4148,Z283,Z283⟩,⟨(R u92 Z1348 92),(R Z5190 u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨Z3030,Z6864,Z3030,Z3030⟩⟩,⟨⟨(R u15 Z525 15),Z4382,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1500,Z5445,Z1500,Z1500⟩,⟨(R (R Z2433 u79 79) u103 103),Z6204,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3245,Z7138,Z3245,Z3245⟩⟩,⟨⟨Z930,(R Z4546 u126 126),Z930,Z930⟩,⟨Z1815,(R Z5575 u126 126),Z1815,Z1815⟩,⟨(R u49 Z2586 49),(R Z6548 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3500,(R Z7500 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,Z7777,(R u1 Z100 1)⟩,⟨(R u24 Z1155 24),Z5104,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u56 (R u39 Z2036 39) 56),(R Z5750 u126 126),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u56 Z2843 56),Z6743,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R Z4182 u126 126),(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u92 Z1392 92),Z5331,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u12 Z2262 12),Z6034,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3050,Z6951,Z3050,Z3050⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4428,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u80 Z2479 80),Z6278,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3315 u120 120),Z7207,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z979,(R Z4582 u126 126),Z979,Z979⟩,⟨Z1832,Z5603,Z1832,Z1832⟩,⟨Z2628,Z6580,Z2628,Z2628⟩,⟨Z3589,Z7543,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3864,(R Z7802 u64 64),Z141⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5127,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5808,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u113 Z2934 113),Z6799,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4276,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1450 92),(R Z5371 u126 126),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z6090,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨(R u92 Z3085 92),Z7017,(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨(R u80 Z712 80),Z4468,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1594 93),Z5512,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z6384,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,Z7318,Z3341,Z3341⟩⟩,⟨⟨(R u24 Z1002 24),Z4619,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1862,Z5642,Z1862,Z1862⟩,⟨Z2678,Z6612,Z2678,Z2678⟩,⟨Z3641,(R Z7592 u98 98),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R Z7629 u64 64),(R u65 Z30 65)⟩,⟨(R u93 Z1070 93),(R Z4724 u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1940,(R Z5678 u126 126),Z1940,Z1940⟩,⟨(R u56 Z2750 56),Z6662,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z256,Z4128,Z7844,Z256⟩,⟨Z1325,Z5159,Z1325,Z1325⟩,⟨Z2205,Z5964,Z2205,Z2205⟩,⟨Z3006,Z6850,Z3006,Z3006⟩⟩,⟨⟨(R u106 Z503 106),Z4346,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u93 Z1488 93),Z5426,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z6154,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7092,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4519,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1765,Z5545,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6440,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,Z7379,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7755 u98 98),(R u65 Z63 65)⟩,⟨Z1139,Z5089,Z1139,Z1139⟩,⟨(R u39 Z1993 39),Z5719,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u39 Z2801 39),Z6694,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u72 Z287 72),Z4155,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1353,Z5314,Z1353,Z1353⟩,⟨Z2238,Z6010,Z2238,Z2238⟩,⟨Z3035,Z6874,Z3035,Z3035⟩⟩,⟨⟨Z558,Z4388,Z558,Z558⟩,⟨(R u29 Z1504 29),Z5454,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6218,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3259,(R Z7151 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z934,Z4551,Z934,Z934⟩,⟨Z1820,Z5580,Z1820,Z1820⟩,⟨(R u49 Z2590 49),(R Z6556 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3506,(R (R Z7530 u64 64) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,Z7782,(R u1 Z104 1)⟩,⟨Z1167,Z5110,Z1167,Z1167⟩,⟨(R u56 Z2047 56),Z5776,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6755,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u72 Z380 72),Z4187,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1400,Z5339,Z1400,Z1400⟩,⟨(R u106 Z2271 106),Z6052,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3055,(R Z6993 u98 98),Z3055,Z3055⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4436,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5494,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2490 49),(R Z6292 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3319,(R Z7264 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z984,Z4588,Z984,Z984⟩,⟨Z1836,Z5611,Z1836,Z1836⟩,⟨(R u56 Z2647 56),Z6588,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3613,Z7547,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3874,(R Z7807 u64 64),(R Z164 u8 8)⟩,⟨(R u24 Z1212 24),Z5133,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u106 Z2166 106),Z5815,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2953,(R Z6805 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z440 65),Z4294,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5379,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u109 Z2316 109),(R Z6100 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3089,Z7029,Z3089,Z3089⟩⟩,⟨⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4490,(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u92 Z1639 92),(R Z5519 u126 126),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u113 Z2514 113),(R Z6398 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3357,Z7327,Z3357,Z3357⟩⟩,⟨⟨(R u92 Z1017 92),Z4684,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R Z1866 u98 98),(R Z5650 u126 126),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2682 49),Z6622,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3649,Z7598,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40018 ok40018)
