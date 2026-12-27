import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s38431 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 101164599934990) (lf 57349)) (node (lf 828746454143238280) (lf 139648916504652) (lf 1044942872669519940) (lf 828746454143238280)) (node (lf 1040447) (lf 954857684640202796) (lf 1040447) (lf 1040447)) (node (lf 14967038111) (lf 16845946950) (lf 14967038111) (lf 14967038111))) (node (node (lf 13356032135) (lf 3309923) (lf 1071957876451164182) (lf 13356032135)) (node (lf 126455045701766) (lf 7822203192758487072784) (lf 126455045701766) (lf 126455045701766)) (node (lf 57730333745221) (lf 1008905279020564532) (lf 57730333745221) (lf 57730333745221)) (node (lf 15369543845) (lf 1130534360165761072) (lf 15369543845) (lf 15369543845))) (node (node (lf 96216999387271) (lf 711652308504789016) (lf 129755660517446) (lf 96216999387271)) (node (lf 61026049777679) (lf 98966247473176) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 738675560167014408) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 76974940848136) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 963864889196724268) (lf 882806693175001126) (lf 83418980732527781374738436)) (node (lf 134702591025317) (lf 7896161312436369653788) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287348821) (lf 1044920335231418382) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099197104318) (lf 8560181037701221892104) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1204363) (lf 3195205) (lf 12349243412) (lf 1204363)) (node (lf 103914386137229) (lf 1144031961552699459) (lf 1153051260267364422) (lf 103914386137229)) (node (lf 680003) (lf 117659287601196) (lf 680003) (lf 680003)) (node (lf 140752589668572) (lf 2097403) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 107763145932836) (lf 7379382255801213173892)) (node (lf 3154485291) (lf 1143993478645547024) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 116553870311488) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 138005219573878) (lf 16577847527) (lf 16577847527))) (node (node (lf 44531361898509) (lf 13087473688) (lf 129757942218856) (lf 44531361898509)) (node (lf 131404458745999) (lf 117657945423896) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1130533257969762312) (lf 14295916691) (lf 14295916691)) (node (lf 2023543) (lf 1153003977105915912) (lf 2023543) (lf 2023543))) (node (node (lf 117110136348821) (lf 954862087988478004) (lf 1153049059096592422) (lf 117110136348821)) (node (lf 12416622745) (lf 8264925058224903012382) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 101165472841748) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 6493893502061884063756) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 828759098391920660) (lf 4630814725)) (node (lf 999903581552459926) (lf 7895891089861657165840) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276696404162) (lf 11677466670) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990885) (lf 1130500274633703462) (lf 1990885) (lf 1990885))) (node (node (lf 24740957888523) (lf 3416479) (lf 129753513033766) (lf 24740957888523)) (node (lf 59926403915789) (lf 9371954874934276915216) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 8265096218100487585864) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 140754334285892) (lf 15906726091) (lf 15906726091))) (node (node (lf 114910844559503) (lf 1144000075715338268) (lf 9002758795676143108132) (lf 114910844559503)) (node (lf 35737416605713) (lf 7822194192156302082076) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704470319301) (lf 101165472776204) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896681) (lf 8707601867903835865096) (lf 16577896681) (lf 16577896681))) (node (node (lf 47830836371463) (lf 116553870237760) (lf 891809489148756016) (lf 47830836371463)) (node (lf 1564851) (lf 7896107270340352737310) (lf 1564851) (lf 1564851)) (node (lf 1728667) (lf 1130494776001740822) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 1153012773467504652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 12349259798) (lf 4764803079)) (node (lf 99517413499013) (lf 7822131135164449013776) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 123156980039726) (lf 14430036103) (lf 14430036103)) (node (lf 7047258181) (lf 1130538757541249062) (lf 7047258181) (lf 7047258181))) (node (node (lf 6346382602072256233604) (lf 79169334018064) (lf 1507416) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 86871619387416) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730823) (lf 9371909876321398472788) (lf 16040730823) (lf 16040730823)) (node (lf 1957999) (lf 138005084799064) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 963877533244899358) (lf 8560172045895129923620) (lf 14161191059)) (node (lf 1482805) (lf 98966515908636) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 1107970729880502284) (lf 65426915254295) (lf 65426915254295)) (node (lf 2056427) (lf 9002803816279254106120) (lf 2056427) (lf 2056427))) (node (node (lf 1253401) (lf 13423108168) (lf 1044943977549987910) (lf 1253401)) (node (lf 4094074909) (lf 9371954882630858309662) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 140754333909014) (lf 15101304989) (lf 15101304989)) (node (lf 3490079) (lf 1153049057351761932) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548871) (lf 3391803) (lf 7674737325460087685134) (lf 548871)) (node (lf 237595) (lf 1008922875703066708) (lf 1153049061109858372) (lf 237595)) (node (lf 12819226783) (lf 1144008871808335916) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 2056280) (lf 1843297) (lf 1843297))) (node (node (lf 40133852274697) (lf 3309929) (lf 1153030366324899862) (lf 40133852274697)) (node (lf 7046750245) (lf 810727102059282448) (lf 7046750245) (lf 7046750245)) (node (lf 48933703852041) (lf 116560312827956) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986815079) (lf 140754334122032) (lf 7986815079) (lf 7986815079))) (node (node (lf 11745239183) (lf 83567380529176) (lf 13959364688) (lf 11745239183)) (node (lf 131403519221931) (lf 954846689523925016) (lf 131403519221931) (lf 131403519221931)) (node (lf 1513254010118275088) (lf 1130500272620437512) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7852679253) (lf 1152998479547695112) (lf 7852679253) (lf 7852679253))) (node (node (lf 117108257235091) (lf 13087637548) (lf 1062950678270148646) (lf 117108257235091)) (node (lf 9002857885867424759972) (lf 117658213859356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348761) (lf 1130534357884059662) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 8560226073697495678984) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3342661) (lf 9932832788) (lf 1597587)) (node (lf 990895282651873428) (lf 15033983072) (lf 140751447720016) (lf 990895282651873428)) (node (lf 1728707) (lf 139649520484396) (lf 1728707) (lf 1728707)) (node (lf 942181) (lf 882795697320525860) (lf 942181) (lf 942181))) (node (node (lf 900803498022609028) (lf 3228021) (lf 127554355527716) (lf 900803498022609028)) (node (lf 11611234443) (lf 8265042144118633463824) (lf 11611234443) (lf 11611234443)) (node (lf 8560226109437932765320) (lf 139646433067072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781927) (lf 936856485035114564) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175837705) (lf 89620667170844) (lf 135255768875116) (lf 26939175837705)) (node (lf 8781505959783715651726) (lf 6346391615862070296604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8929188018558074372242) (lf 1130537656016338952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8523800663) (lf 12349145096) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230220957885309074) (lf 1008913530995081268) (lf 936849889374634032) (lf 7822230220957885309074)) (node (lf 499739) (lf 810734799445983262) (lf 499739) (lf 499739)) (node (lf 12765570287955020955674) (lf 891797948303196180) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3227913) (lf 675616915825278988) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 101165002588180) (lf 13221568645)) (node (lf 303139) (lf 6641530507245635469328) (lf 303139) (lf 303139)) (node (lf 1026937276495052932) (lf 109962840309806) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990887) (lf 1130511269750145062) (lf 1990887) (lf 1990887))) (node (node (lf 42333143965709) (lf 3539325) (lf 107763951239216) (lf 42333143965709)) (node (lf 90673421238057828838834188) (lf 702645109048705048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928820162573) (lf 139651399532616) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1130531063107223622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114910844559497) (lf 810734798842003486) (lf 792723700276658212) (lf 114910844559497)) (node (lf 11879694508) (lf 6641611578635998052380) (lf 11879694508) (lf 11879694508)) (node (lf 134704470204565) (lf 891797947766325260) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577798329) (lf 828753600028393480) (lf 16577798329) (lf 16577798329))) (node (node (lf 118207768879251) (lf 524323) (lf 936845485422542896) (lf 118207768879251)) (node (lf 1466539) (lf 963857187447865374) (lf 1466539) (lf 1466539)) (node (lf 1810525) (lf 882790749182656534) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 792710506137124876) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 10067050518) (lf 2617434119)) (node (lf 1026919682631049378) (lf 6420241635954756255760) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 98961147297844) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 138001058758704) (lf 7852564549) (lf 7852564549))) (node (node (lf 774704907278172292) (lf 954870333050617872) (lf 2097336) (lf 774704907278172292)) (node (lf 8707709974640019669132) (lf 7822194189957278826520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 9371954913417183887446) (lf 13624729743) (lf 13624729743)) (node (lf 17114718443) (lf 1130534363923857512) (lf 17114718443) (lf 17114718443))) (node (node (lf 7748434236364146507923) (lf 1144003926154002462) (lf 1062939679261392932) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 963856087936139292) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 698139315632504846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 208914457788476) (lf 1044936277747367944) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 48929945329673) (lf 1144024264971190339) (lf 17181376600) (lf 48929945329673)) (node (lf 499741) (lf 7822203208151649861676) (lf 499741) (lf 499741)) (node (lf 6510338135) (lf 11141341222) (lf 6510338135) (lf 6510338135)) (node (lf 3457321) (lf 90169483231246) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3375425) (lf 140747018534926) (lf 1138821)) (node (lf 1269907) (lf 14228676692) (lf 8560226107782356140102) (lf 1269907)) (node (lf 1441187619047702576) (lf 963864884029259820) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 16846258284) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 84122371432583) (lf 3244397) (lf 1062931982679998486) (lf 84122371432583)) (node (lf 3288637449) (lf 8264952072126085890064) (lf 3288637449) (lf 3288637449)) (node (lf 114912455614661) (lf 9371909858729212428340) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 12349300824) (lf 7449927751) (lf 7449927751))) (node (node (lf 96217938911367) (lf 107212584878104) (lf 134154378182736) (lf 96217938911367)) (node (lf 105015240155279) (lf 7896107267041817853976) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085524113) (lf 1130511267736879112) (lf 123709085524113) (lf 123709085524113)) (node (lf 13724904574675183108148) (lf 81372987424776) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657349) (lf 11678277678) (lf 8560172046994641551398) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 6420241643651337650206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972287513) (lf 9932333076) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227907) (lf 1062924286098604040) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 17181081620) (lf 1409359877)) (node (lf 34636696838159) (lf 17047249022) (lf 1062977062656868440) (lf 34636696838159)) (node (lf 46734412128261) (lf 8264952088618760306734) (lf 46734412128261) (lf 46734412128261)) (node (lf 843843) (lf 1044925283906158628) (lf 843843) (lf 843843))) (node (node (lf 5033287691) (lf 3211639) (lf 17181212708) (lf 5033287691)) (node (lf 8633859947400709554314) (lf 1008885487811264528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7181279307) (lf 14362001472) (lf 7181279307) (lf 7181279307)) (node (lf 15638257865) (lf 1044942876092203076) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035244958226898321416) (lf 954870333855924252) (lf 135256305746036) (lf 10035244958226898321416)) (node (lf 3288719405) (lf 711654508132024348) (lf 3288719405) (lf 3288719405)) (node (lf 64327403610181) (lf 140754333794312) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880279) (lf 9127526408) (lf 16577880279) (lf 16577880279))) (node (node (lf 1237015) (lf 1144013272338382900) (lf 1098979475960266800) (lf 1237015)) (node (lf 417835) (lf 9371756724247253647390) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 1044920335634071572) (lf 2056413) (lf 2056413)) (node (lf 3244301) (lf 107761535320076) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 936830092259754004) (lf 11074183301)) (node (lf 1351843) (lf 85771570872336) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 11677564974) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1925315) (lf 91269867700262) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 127555160834096) (lf 81000834017446539126980612)) (node (lf 103915728511141) (lf 85772107743256) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827885064449117683724) (lf 1144030862041055308) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 140754334302278) (lf 7315497005) (lf 7315497005))) (node (node (lf 936845489248256140) (lf 900806791725080606) (lf 882806693040783396) (lf 936845489248256140)) (node (lf 11879678096) (lf 7822203199355556839452) (lf 11879678096) (lf 11879678096)) (node (lf 1098995421161226388) (lf 137998105247756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17248886969) (lf 8707610875103090622472) (lf 17248886969) (lf 17248886969))) (node (node (lf 118208171532435) (lf 139648916504640) (lf 1062946276331159600) (lf 118208171532435)) (node (lf 2056363) (lf 7896161313535881281566) (lf 2056363) (lf 2056363)) (node (lf 6510321693) (lf 1044920335768289302) (lf 6510321693) (lf 6510321693)) (node (lf 3440925) (lf 7305793435686459179020) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 17181098006) (lf 10134560903)) (node (lf 1368103) (lf 7822194185559232315408) (lf 1368103) (lf 1368103)) (node (lf 57729796874311) (lf 12080119860) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 1130512369932877872) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603766799) (lf 9663963152) (lf 127556503011396) (lf 25840603766799)) (node (lf 26941189349391) (lf 6641611576436974796824) (lf 26941189349391) (lf 26941189349391)) (node (lf 16040648847) (lf 1130480481410842632) (lf 16040648847) (lf 16040648847)) (node (lf 140203773452463) (lf 140753058881640) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 94568939257900) (lf 828759099599880230) (lf 46731190509587)) (node (lf 11363716799950764670996) (lf 7822320292945868685340) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 135804116164759) (lf 792718756098211854) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720444884563640382) (lf 7305793433487435923464) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261056275853246472) (lf 116561319460940) (lf 7674737355146901635140) (lf 1261056275853246472)) (node (lf 103915929829532) (lf 810742495222071340) (lf 103915929829532) (lf 103915929829532)) (node (lf 6376054815) (lf 16845766704) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 114358739402766) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3506497) (lf 1153003977911222292) (lf 1138823)) (node (lf 10478164980977407000588) (lf 14362001443) (lf 1062958370959065158) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 7896161321232462676012) (lf 175926223028272) (lf 175926223028272)) (node (lf 141302345490641) (lf 16846323828) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 110510650499205) (lf 3211631) (lf 1153051257046138902) (lf 110510650499205)) (node (lf 1333091880531165192) (lf 79169937997840) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 114912455614601) (lf 109956263641152) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 138004548485228) (lf 16040927463) (lf 16040927463))) (node (node (lf 6420178585566483398790) (lf 1008913529116033048) (lf 15838576728) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 7896161310237346398232) (lf 131403384971407) (lf 131403384971407)) (node (lf 5839151123) (lf 85221278679048) (lf 5839151123) (lf 5839151123)) (node (lf 16443547861) (lf 82472499068936) (lf 16443547861) (lf 16443547861))) (node (node (lf 117108257235077) (lf 107214463828020) (lf 1153035864956862502) (lf 117108257235077)) (node (lf 1396180759832051750) (lf 9371720695450234617886) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 12691760790363645214744) (lf 747682760227078164) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3318163) (lf 1153051256106614792) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 7231871355800711905300) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 684626312492679184) (lf 9003074085033454960744) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 95662612414510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 1107975678689460260) (lf 942147) (lf 942147))) (node (node (lf 13624270987) (lf 3187075) (lf 108862791794726) (lf 13624270987)) (node (lf 59926403964941) (lf 116557896908816) (lf 59926403964941) (lf 59926403964941)) (node (lf 1663115) (lf 954873077803089992) (lf 1663115) (lf 1663115)) (node (lf 7449976939) (lf 1098986071620747332) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316511015053) (lf 10469269532) (lf 828753601907441700) (lf 97316511015053)) (node (lf 3288719377) (lf 9371657643955939688476) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632900) (lf 747682759690207244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204310421719) (lf 17180983304) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080563219) (lf 10939367488) (lf 882802289893998640) (lf 2080563219)) (node (lf 1548467) (lf 963857187447767070) (lf 1548467) (lf 1548467)) (node (lf 2056415) (lf 1107970730417373204) (lf 2056415) (lf 2056415)) (node (lf 3408145) (lf 135249326424076) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1105927) (lf 3211609) (lf 1153049057888632852) (lf 1105927)) (node (lf 1351717) (lf 6641539514444890226704) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 116559910174766) (lf 13490512007) (lf 13490512007)) (node (lf 8929278100447367282850) (lf 1130533259983028262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 86321394720901) (lf 734170311808974864) (lf 17181311024) (lf 86321394720901)) (node (lf 130304007577741) (lf 711652308303462424) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027415751) (lf 15033172044) (lf 14027415751) (lf 14027415751)) (node (lf 130307833233580) (lf 138004279394392) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1543675923) (lf 954849988058832926) (lf 1098979475154960420) (lf 1543675923)) (node (lf 12148170899) (lf 9371729701549977747484) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254355) (lf 1130533258238197772) (lf 65426915254355) (lf 65426915254355)) (node (lf 140753999036600) (lf 7305703361494888349704) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 963857191877664914) (lf 109964249628744) (lf 1153056756349190192) (lf 963857191877664914)) (node (lf 4362575917) (lf 8265105202209998159902) (lf 4362575917) (lf 4362575917)) (node (lf 761933) (lf 1130537656955863062) (lf 761933) (lf 761933)) (node (lf 3359007) (lf 8707800028486463782924) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 828753600967917590) (lf 11208351879)) (node (lf 6912598055) (lf 9371720687753653223440) (lf 6912598055) (lf 6912598055)) (node (lf 57729259986953) (lf 8265042163909842763828) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676933) (lf 1044931880975925296) (lf 15906676933) (lf 15906676933))) (node (node (lf 87420906365067) (lf 1144003925214478352) (lf 17181474884) (lf 87420906365067)) (node (lf 61026184060943) (lf 95667712540696) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978771065159822) (lf 1130484879457419272) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1990771) (lf 1130537662861443182) (lf 1990771) (lf 1990771))) (node (node (lf 46732801155093) (lf 94563100811308) (lf 8707655927592038826022) (lf 46732801155093)) (node (lf 134702322573477) (lf 963856087936237596) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108007568553951382) (lf 1130511268139532302) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304358953199) (lf 8707745983091911983112) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 101715094446217) (lf 622627) (lf 936856480538820676) (lf 101715094446217)) (node (lf 4362592287) (lf 8264952087519248678956) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 13154607172) (lf 17114603743) (lf 17114603743)) (node (lf 3424565) (lf 828759097989267470) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3473719) (lf 7305793436785970806798) (lf 90117)) (node (lf 101165338640520) (lf 139651063988300) (lf 1062957271447437380) (lf 101165338640520)) (node (lf 4228243487) (lf 963864884029161516) (lf 4228243487) (lf 4228243487)) (node (lf 2089183) (lf 13959913552) (lf 2089183) (lf 2089183))) (node (node (lf 7305658333200028598407) (lf 3178857) (lf 882787996242837526) (lf 7305658333200028598407)) (node (lf 1035923583015338118) (lf 8264925050528321617936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 12080218164) (lf 48933166948361) (lf 48933166948361)) (node (lf 9003074085041038983332) (lf 1130537658700693552) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9731956871) (lf 774708756306296856) (lf 134153707094086) (lf 9731956871)) (node (lf 91277957943850287122169894) (lf 9371756720948718764056) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388905489) (lf 747682759421771784) (lf 44535388905489) (lf 44535388905489)) (node (lf 16309182643) (lf 6493884492663606050824) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840614172431630340) (lf 11543085091) (lf 936849888703545382) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 8265096193911231774748) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603593) (lf 1130531059349127182) (lf 48934106603593) (lf 48934106603593)) (node (lf 9408965512754617893054) (lf 8707754990291166740488) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3227973) (lf 107762072190996) (lf 1335435)) (node (lf 121506572181645) (lf 15033172003) (lf 1153056757825585222) (lf 121506572181645)) (node (lf 1614019) (lf 9371909854331165917228) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 747687708499165220) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900799099506311300) (lf 3482023) (lf 108862657576996) (lf 900799099506311300)) (node (lf 7181033515) (lf 900799095412162576) (lf 7181033515) (lf 7181033515)) (node (lf 128107132035209) (lf 117653516156992) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 17181925560) (lf 16040911047) (lf 16040911047))) (node (node (lf 26939175854089) (lf 1144003925751349272) (lf 134155988795496) (lf 26939175854089)) (node (lf 7010555477762724118670) (lf 9371909843336049639448) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16309215443) (lf 1071941932593037320) (lf 16309215443) (lf 16309215443)) (node (lf 69826975260759) (lf 90169080578056) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 117110136283269) (lf 963869287243235380) (lf 1153051258119880742) (lf 117110136283269)) (node (lf 12416614552) (lf 95668115193886) (lf 12416614552) (lf 12416614552)) (node (lf 778323) (lf 138001058529300) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 7674485122781442850828) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3178833) (lf 1153018271562596372) (lf 9463472261)) (node (lf 999903581552459918) (lf 83572547584016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 954873085387358340) (lf 1144009971319963694) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1876163) (lf 101166211096614) (lf 1876163) (lf 1876163))) (node (node (lf 42333143932939) (lf 3441021) (lf 135251071254566) (lf 42333143932939)) (node (lf 90671650296583557193433100) (lf 139647641436176) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928551710733) (lf 116561655005256) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 1130517868967493702) (lf 15906726059) (lf 15906726059))) (node (node (lf 97316510998665) (lf 1144021518205829148) (lf 1153012775078117412) (lf 97316510998665)) (node (lf 4362477585) (lf 7895981168451274506268) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 138001058463756) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577896633) (lf 9002749773083725561864) (lf 16577896633) (lf 16577896633))) (node (node (lf 5838725143) (lf 116561319460928) (lf 8560181059691454447664) (lf 5838725143)) (node (lf 1564843) (lf 109961766567966) (lf 1564843) (lf 1564843)) (node (lf 2056395) (lf 792718756635082774) (lf 2056395) (lf 2056395)) (node (lf 3162391) (lf 828759097855049740) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 107762206408726) (lf 1543626759)) (node (lf 125906229502117) (lf 8264852992934283558928) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 9371954891426951331886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 140748629696550) (lf 7047258149) (lf 7047258149))) (node (node (lf 702640716170477700) (lf 79169938022416) (lf 15570763880) (lf 702640716170477700)) (node (lf 8707709976289488486564) (lf 9371657641756916432920) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027382927) (lf 123159530176596) (lf 14027382927) (lf 14027382927)) (node (lf 69826438324271) (lf 17181139032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013723795) (lf 10940039198) (lf 891802892078989348) (lf 12013723795)) (node (lf 29140480991253) (lf 900805692213428252) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426781003799) (lf 1130538755796418572) (lf 65426781003799) (lf 65426781003799)) (node (lf 7852630109) (lf 882806691161735176) (lf 7852630109) (lf 7852630109))) (node (node (lf 13745439023113) (lf 13422362691) (lf 140750777417798) (lf 13745439023113)) (node (lf 499765) (lf 139648580960286) (lf 499765) (lf 499765)) (node (lf 14832803997) (lf 11006148635) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 1153051256375050252) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 548883) (lf 3473723) (lf 891790797451083790) (lf 548883)) (node (lf 253979) (lf 1008922877850550356) (lf 1153051260133146692) (lf 253979)) (node (lf 17114325167) (lf 900814488574951468) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 15570526312) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 4899086345) (lf 3342697) (lf 936831191771381782) (lf 4899086345)) (node (lf 3288653833) (lf 7379508356586416799760) (lf 3288653833) (lf 3288653833)) (node (lf 57729796874249) (lf 9371900851529957670964) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274567) (lf 107764488822852) (lf 7047274567) (lf 7047274567))) (node (node (lf 96217938911371) (lf 107212584779800) (lf 127557308317776) (lf 96217938911371)) (node (lf 105015240155303) (lf 10201071640) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206729) (lf 101165472743432) (lf 15101206729) (lf 15101206729)) (node (lf 7852679221) (lf 78074452492296) (lf 7852679221) (lf 7852679221))) (node (node (lf 99516339626131) (lf 1144008874291871788) (lf 1098979475289178150) (lf 99516339626131)) (node (lf 9002857885867424759956) (lf 9371909845535072895004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106505241) (lf 1098963530759962638) (lf 48934106505241) (lf 48934106505241)) (node (lf 3187075) (lf 8707800026287440527368) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 127553281785876) (lf 7158066364012550996100)) (node (lf 990895282651873420) (lf 17046683683) (lf 8707908152260916215888) (lf 990895282651873420)) (node (lf 1613893) (lf 7379508373079091216430) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 891802896575283236) (lf 827459) (lf 827459))) (node (node (lf 1138699) (lf 3277173) (lf 129753378816036) (lf 1138699)) (node (lf 15772000427) (lf 109960827043856) (lf 15772000427) (lf 15772000427)) (node (lf 1044945627757707400) (lf 963886874261880896) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15503777959) (lf 1130517868833275972) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 107212853215260) (lf 17181802604) (lf 44531361882121)) (node (lf 8781505959783715618958) (lf 6420178592157042720796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1744981) (lf 1107970729612066824) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 107761266884616) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230218758660702340) (lf 12080021539) (lf 101166881636400) (lf 7822230218758660702340)) (node (lf 516147) (lf 7822230222052832739358) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 1130512368053829652) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 90169349013516) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 1044936278552674324) (lf 10000375941)) (node (lf 319523) (lf 702640711002193936) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 954858784151928878) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 891803996086911014) (lf 1892547) (lf 1892547))) (node (node (lf 42334217707533) (lf 3359103) (lf 108863462883376) (lf 42334217707533)) (node (lf 97318390292645) (lf 7379400274593406222360) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 963886874261880908) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130533262130511942) (lf 1941613) (lf 1941613))) (node (node (lf 792713258540826760) (lf 89620801388574) (lf 8560081973902582349860) (lf 792713258540826760)) (node (lf 97318457409680) (lf 783712101364776988) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098999269653364932) (lf 1130512367516958732) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 17248985321) (lf 7231871349203642138632) (lf 17248985321) (lf 17248985321))) (node (node (lf 87421443301511) (lf 1335360) (lf 8560226095687728234544) (lf 87421443301511)) (node (lf 1466523) (lf 1008893184392658974) (lf 1466523) (lf 1466523)) (node (lf 6510321749) (lf 1130511268676403222) (lf 6510321749) (lf 6510321749)) (node (lf 3490073) (lf 8560081960708442816524) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 127553416003606) (lf 4764917767)) (node (lf 1026915284114751620) (lf 6641602564839673528336) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 954862082686713908) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 882802294390292528) (lf 7852564517) (lf 7852564517))) (node (node (lf 774704907479523460) (lf 963859940119330832) (lf 108864805060676) (lf 774704907479523460)) (node (lf 8707709976289488437388) (lf 7895981166252251250712) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040681615) (lf 139652339056726) (lf 16040681615) (lf 16040681615)) (node (lf 140203773485231) (lf 1130537662458789992) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 1144001175226966046) (lf 140748494929956) (lf 1220629)) (node (lf 11363464594523139899412) (lf 10469507100) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038389123694614) (lf 10403037198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1711431637323710524) (lf 1062950676256882696) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1261021641035644936) (lf 116553870311459) (lf 1062977067757174888) (lf 1261021641035644936)) (node (lf 12685058221) (lf 8264925065921484406828) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 16845684774) (lf 8523620447) (lf 8523620447)) (node (lf 3244331) (lf 96766553096206) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 8707908115977032499214) (lf 1204357)) (node (lf 1269899) (lf 1144030864524427348) (lf 8707800060372300988486) (lf 1269899)) (node (lf 1441187619047702576) (lf 1008900880974053420) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348688) (lf 15973179502) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 110510650499207) (lf 3260781) (lf 140747555405846) (lf 110510650499207)) (node (lf 7046832165) (lf 98965710602256) (lf 7046832165) (lf 7046832165)) (node (lf 128106595147973) (lf 123157382692916) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986798663) (lf 16845832280) (lf 7986798663) (lf 7986798663))) (node (node (lf 10671480967) (lf 954852741401444376) (lf 135253889826896) (lf 10671480967)) (node (lf 131404458762415) (lf 109961363914776) (lf 131404458762415) (lf 131404458762415)) (node (lf 123159329702032) (lf 891797947497889800) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662549) (lf 6124985639985762959368) (lf 16443662549) (lf 16443662549))) (node (node (lf 99516339658901) (lf 11677491246) (lf 891803991590617126) (lf 99516339658901)) (node (lf 7986372631) (lf 774706001621647390) (lf 7986372631) (lf 7986372631)) (node (lf 53332287234073) (lf 10403086356) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 140746615881736) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 828752501322055700) (lf 2483101701)) (node (lf 10551816850382935736334) (lf 5756068777307456864272) (lf 140753058463832) (lf 10551816850382935736334)) (node (lf 97926681115943860034904130) (lf 98967723868206) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843811) (lf 1062939682415673380) (lf 843811) (lf 843811))) (node (node (lf 9597722763) (lf 3252619) (lf 96768163708966) (lf 9597722763)) (node (lf 1417261) (lf 9664299024) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 1144031961552699456) (lf 5167996939) (lf 5167996939)) (node (lf 15638241481) (lf 1130531062973005892) (lf 15638241481) (lf 15638241481))) (node (node (lf 10035389090457605750796) (lf 963856087935901724) (lf 17181868148) (lf 10035389090457605750796)) (node (lf 35737416622125) (lf 7822131141761518780444) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 698139315498287116) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783975) (lf 127552476479496) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080579607) (lf 1144013269854871604) (lf 140749837828144) (lf 2080579607)) (node (lf 417819) (lf 900806791725056030) (lf 417819) (lf 417819)) (node (lf 1810587) (lf 1130531059751780372) (lf 1810587) (lf 1810587)) (node (lf 3211535) (lf 114358605185036) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 140747421188116) (lf 13221666949)) (node (lf 1368227) (lf 9371648630159615164432) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1144009971320061998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 137999850078246) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720907) (lf 3506559) (lf 129754184122416) (lf 86321394720907)) (node (lf 97318390243469) (lf 9371648634557661675544) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1008923970718318668) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 138002668650576) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 936845489248256136) (lf 86866519416862) (lf 101166076330020) (lf 936845489248256136)) (node (lf 1466419) (lf 7895990175650529263644) (lf 1466419) (lf 1466419)) (node (lf 9003002017000365523092) (lf 1044920335097200652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140753999134952) (lf 9002758780282980319240) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 118208171532423) (lf 139646432993344) (lf 140749300236336) (lf 118208171532423)) (node (lf 9224227824150015983770) (lf 8265096195010743402526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 1130533258909286422) (lf 6241820749) (lf 6241820749)) (node (lf 3473693) (lf 882782498684698636) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 828752501456273430) (lf 11208302727)) (node (lf 385063) (lf 7895981161854204739600) (lf 385063) (lf 385063)) (node (lf 44535120453641) (lf 1144013269854847028) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241477) (lf 936845489918836784) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750407) (lf 10939924496) (lf 129755526299716) (lf 25840603750407)) (node (lf 61026184060971) (lf 783709902341521432) (lf 61026184060971) (lf 61026184060971)) (node (lf 1071978771065159878) (lf 698136016694919176) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16040911023) (lf 140754334580840) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944596496389) (lf 94562496806956) (lf 7674638259462424887334) (lf 15944596496389)) (node (lf 101716973740197) (lf 8265042150715703230492) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804116066455) (lf 1130500273023090702) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563509310) (lf 7674728314962298044424) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 84122774184073) (lf 117653516156963) (lf 891820484265033796) (lf 84122774184073)) (node (lf 1564735) (lf 7379508371979579588652) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 1507483) (lf 8523603999) (lf 8523603999)) (node (lf 3457325) (lf 9530179598) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 90169885884436) (lf 1204359)) (node (lf 10478164998020038606868) (lf 14362001475) (lf 140750776631366) (lf 10478164998020038606868)) (node (lf 565315) (lf 116559775957036) (lf 565315) (lf 565315)) (node (lf 141302345474257) (lf 16510050422) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110511187370117) (lf 3244399) (lf 91270471270436) (lf 110511187370117)) (node (lf 1333122667527847944) (lf 954842291477413904) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 128106595147913) (lf 954873077803057216) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577798375) (lf 130854233006190) (lf 16577798375) (lf 16577798375))) (node (node (lf 1187857) (lf 10200834072) (lf 16375513176) (lf 1187857)) (node (lf 105015105872015) (lf 116558433779736) (lf 105015105872015) (lf 105015105872015)) (node (lf 102158438002440724053245970) (lf 137997836812296) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443547829) (lf 828744803935240200) (lf 16443547829) (lf 16443547829))) (node (node (lf 117110136316053) (lf 900818886352986164) (lf 1044926379995103270) (lf 117110136316053)) (node (lf 1396180759832051734) (lf 783713200876404766) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 12691792317210304249880) (lf 1130494775867523092) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3326211) (lf 1153055654153191432) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 747678907909849108) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 7379382255796850196496) (lf 1153051262549065832) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 954858784151830574) (lf 125908377215173) (lf 125908377215173)) (node (lf 106994141370981130044981282) (lf 140748495478820) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 114360350015526) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 9371900831738748370960) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 13422395464) (lf 15772246155) (lf 15772246155)) (node (lf 7315742763) (lf 1130537660042870852) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697059469) (lf 10940022812) (lf 747687704002871332) (lf 114908697059469)) (node (lf 35737416622097) (lf 6420241642551826022428) (lf 35737416622097) (lf 35737416622097)) (node (lf 102762089264516544363790356) (lf 1130494775330652172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204310323415) (lf 6493992579054663139336) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 47830836371475) (lf 5100822592) (lf 8560172052492199690288) (lf 47830836371475)) (node (lf 1548459) (lf 10603724830) (lf 1548459) (lf 1548459)) (node (lf 1826971) (lf 140754333892628) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 17181016076) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3277145) (lf 1153055654958497812) (lf 1006706695)) (node (lf 3557138469) (lf 711647910256951312) (lf 3557138469) (lf 3557138469)) (node (lf 127008023060679) (lf 9371900848231422787630) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1130534359494672422) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 734172510832263184) (lf 13154844740) (lf 95117487743109)) (node (lf 130304812884133) (lf 7379409281792660979736) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730827) (lf 1144037459110920268) (lf 16040730827) (lf 16040730827)) (node (lf 15906717868) (lf 138004547862616) (lf 15906717868) (lf 15906717868))) (node (node (lf 5570224147) (lf 963857187447529502) (lf 140749837729828) (lf 5570224147)) (node (lf 16308936883) (lf 810733699129049116) (lf 16308936883) (lf 16308936883)) (node (lf 48934106587159) (lf 1071941932861472780) (lf 48934106587159) (lf 48934106587159)) (node (lf 140753864818872) (lf 7674638242969750470664) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 963853893275631750) (lf 954873077803057219) (lf 107764488273988) (lf 963853893275631750)) (node (lf 4362575901) (lf 117658348077086) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 1107970730551590934) (lf 6241755165) (lf 6241755165)) (node (lf 3408159) (lf 1062926485121859596) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 8707610882799672016918) (lf 13355835527)) (node (lf 95668720124038) (lf 783705504295010320) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933703852101) (lf 109963242962996) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676901) (lf 1130531061630828592) (lf 15906676901) (lf 15906676901))) (node (node (lf 96216999387275) (lf 1143993478645571600) (lf 114362497499206) (lf 96216999387275)) (node (lf 25841409253391) (lf 810731500105793560) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065127054) (lf 698140414741495816) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 7986913395) (lf 1108016360619688046) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465157) (lf 107213927055404) (lf 9002803832771928522790) (lf 29139004465157)) (node (lf 103916265447589) (lf 1008892084881031196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 891797947900542990) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358887615) (lf 1153029265873731592) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 828746454143238280) (lf 1335372) (lf 8560226106682844512324) (lf 828746454143238280)) (node (lf 8523358271) (lf 98967589650476) (lf 8523358271) (lf 8523358271)) (node (lf 15101321375) (lf 16845930564) (lf 15101321375) (lf 15101321375)) (node (lf 3522869) (lf 7674638246268285353998) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3506487) (lf 7674728318260832927758) (lf 286725)) (node (lf 101165338624136) (lf 963886874261880867) (lf 1071964470836396100) (lf 101165338624136)) (node (lf 8523341871) (lf 1008900880973955116) (lf 8523341871) (lf 8523341871)) (node (lf 1826975) (lf 16846028880) (lf 1826975) (lf 1826975))) (node (node (lf 1122313) (lf 3211625) (lf 1153029266813255702) (lf 1122313)) (node (lf 3288653861) (lf 95667175669776) (lf 3288653861) (lf 3288653861)) (node (lf 57729259970569) (lf 1144013269854945332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 1130538758212337712) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 810737553325326360) (lf 135253218738246) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 900803493190172696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53331750395921) (lf 1130494775062216712) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 828739306377019400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 11544059948) (lf 101166210547750) (lf 86321931657363)) (node (lf 134702322458773) (lf 116558702215196) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 1130533258372415502) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067233) (lf 1153030365385375752) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1597579) (lf 3260741) (lf 108861583835156) (lf 1597579)) (node (lf 846763051944411276) (lf 15033720928) (lf 1044949469739286608) (lf 846763051944411276)) (node (lf 1630403) (lf 123156845821996) (lf 1630403) (lf 1630403)) (node (lf 140752589668560) (lf 792723704772952100) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900803497552822404) (lf 3178869) (lf 114360215797796) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 7822320286348798918672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747652) (lf 123151745384512) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911015) (lf 891820488761327684) (lf 16040911015) (lf 16040911015))) (node (node (lf 44531361898505) (lf 1144021517937393688) (lf 135255500439656) (lf 44531361898505)) (node (lf 8781505959783715651750) (lf 123155503644696) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1130534357481406472) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 91268592222216) (lf 7986896983) (lf 7986896983))) (node (node (lf 6641530511650192507012) (lf 963877534721294388) (lf 882806693846089776) (lf 6641530511650192507012)) (node (lf 516157) (lf 9371729702649489375262) (lf 516157) (lf 516157)) (node (lf 778315) (lf 882790749048438804) (lf 778315) (lf 778315)) (node (lf 3178761) (lf 82472767504396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 882806691967041556) (lf 10000343173)) (node (lf 8191210140077751713934) (lf 9371630615761105649680) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026930679425286276) (lf 900815588086579246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876131) (lf 138001058676774) (lf 1876131) (lf 1876131))) (node (node (lf 15944059559941) (lf 3473789) (lf 17181229094) (lf 15944059559941)) (node (lf 90673421238059478307651620) (lf 5829873772398985314328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928820162629) (lf 117661166649416) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 138001997561926) (lf 16040943819) (lf 16040943819))) (node (node (lf 114908697043081) (lf 774706001822973982) (lf 828759099465662500) (lf 114908697043081)) (node (lf 97318524526737) (lf 94568469331996) (lf 97318524526737) (lf 97318524526737)) (node (lf 134705007206597) (lf 882790748511567884) (lf 134705007206597) (lf 134705007206597)) (node (lf 17249001705) (lf 1153011673687425032) (lf 17249001705) (lf 17249001705))) (node (node (lf 84023517438318590189256710) (lf 117653516083264) (lf 8707755012281399296048) (lf 84023517438318590189256710)) (node (lf 1564827) (lf 9371846796239801221150) (lf 1564827) (lf 1564827)) (node (lf 1663131) (lf 1130500273559961622) (lf 1663131) (lf 1663131)) (node (lf 3277079) (lf 7305703363693911605260) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2617368583) (lf 3490139) (lf 108861718052886) (lf 2617368583)) (node (lf 125905692565637) (lf 86871082516496) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 139649654702126) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 140754334040102) (lf 7852630117) (lf 7852630117))) (node (node (lf 774698310208405636) (lf 954852740864573456) (lf 15839199340) (lf 774698310208405636)) (node (lf 8707655931444491223180) (lf 6641602569237720039448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 139652204838996) (lf 16040730767) (lf 16040730767)) (node (lf 69826438291503) (lf 1130533264412213352) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 10603749406) (lf 8707755005684329529380) (lf 14161207443)) (node (lf 64324987412517) (lf 85767007764508) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426780905495) (lf 140747891376140) (lf 65426780905495) (lf 65426780905495)) (node (lf 208914994790460) (lf 936849886690279432) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 48929945346069) (lf 13423370312) (lf 1062963873617641552) (lf 48929945346069)) (node (lf 4094009373) (lf 6641611587432091074604) (lf 4094009373) (lf 4094009373)) (node (lf 123160135106716) (lf 11007123492) (lf 123160135106716) (lf 123160135106716)) (node (lf 3195173) (lf 81373390077966) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 936826793724870670) (lf 77978150488493595035746308)) (node (lf 1286299) (lf 14228414548) (lf 1153056757691367492) (lf 1286299)) (node (lf 17114325151) (lf 109962706092076) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 16846225512) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 4899151881) (lf 3178861) (lf 9076734915458884042774) (lf 4899151881)) (node (lf 7046832167) (lf 810727102864588816) (lf 7046832167) (lf 7046832167)) (node (lf 57730333745161) (lf 8265105214304626065460) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274535) (lf 138001864130628) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 900827138058944536) (lf 129756331606096) (lf 10671480971)) (node (lf 97318524477583) (lf 1143997876692058136) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027399313) (lf 138001058430984) (lf 14027399313) (lf 14027399313)) (node (lf 7852564533) (lf 6493893499862860808200) (lf 7852564533) (lf 7852564533))) (node (node (lf 117108525670547) (lf 1144008871808360492) (lf 7674728331454972461094) (lf 117108525670547)) (node (lf 9002839869819446395028) (lf 123155772080156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287332425) (lf 698140415546802196) (lf 53332287332425) (lf 53332287332425)) (node (lf 3195139) (lf 1153035862943596552) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3211591) (lf 134150351650836) (lf 1089541)) (node (lf 8117414155484147122316) (lf 17046986878) (lf 1153049061915164752) (lf 8117414155484147122316)) (node (lf 46734412161093) (lf 810743595539005486) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1130512369127571492) (lf 876647) (lf 876647))) (node (node (lf 1006739467) (lf 3309941) (lf 134151425392676) (lf 1006739467)) (node (lf 11745452171) (lf 9371846788543219826704) (lf 11745452171) (lf 11745452171)) (node (lf 1044949476249747592) (lf 14227767360) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 107762542116932) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398541) (lf 85767007526940) (lf 135255903092846) (lf 44533509398541)) (node (lf 8781505959233624260750) (lf 711654507326717980) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 1130538755527983112) (lf 64327403610195) (lf 64327403610195)) (node (lf 13798732086116386390102) (lf 108860778528776) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 7822230220957683957892) (lf 12080930868) (lf 1044936280431722544) (lf 7822230220957683957892)) (node (lf 516139) (lf 8264952079822667284510) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 85222083985428) (lf 1810643) (lf 1810643)) (node (lf 3326217) (lf 96766418878476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3539285) (lf 1098979474081218580) (lf 11074117765)) (node (lf 352291) (lf 702640711807500304) (lf 352291) (lf 352291)) (node (lf 12027736550504451858498) (lf 963865983540887598) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1892515) (lf 1130512369261789222) (lf 1892515) (lf 1892515))) (node (node (lf 42333143932933) (lf 3383707) (lf 114361021104176) (lf 42333143932933)) (node (lf 97318390292621) (lf 702645109854011416) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 1008922871206674508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742797) (lf 1071965573368102982) (lf 7315742797) (lf 7315742797))) (node (node (lf 936828446616682632) (lf 86865915412510) (lf 9002803831672416895012) (lf 936828446616682632)) (node (lf 97318457409680) (lf 7379481341585722294300) (lf 97318457409680) (lf 97318457409680)) (node (lf 990909030104334484) (lf 936833944040112140) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17248985273) (lf 747672310840082440) (lf 17248985273) (lf 17248985273))) (node (node (lf 118208171548823) (lf 548928) (lf 8707800048277673082928) (lf 118208171548823)) (node (lf 2056371) (lf 10603823134) (lf 2056371) (lf 2056371)) (node (lf 6510321741) (lf 85222218203158) (lf 6510321741) (lf 6510321741)) (node (lf 3375389) (lf 936849886958714892) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 129752439291926) (lf 4765048839)) (node (lf 1026919682161262724) (lf 774698305040252944) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 963869282075672628) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 1130511270421233712) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171471) (lf 963877532305375248) (lf 114362363281476) (lf 1171471)) (node (lf 1433647) (lf 94568200896536) (lf 1433647) (lf 1433647)) (node (lf 16040845511) (lf 139653010145376) (lf 16040845511) (lf 16040845511)) (node (lf 16040943791) (lf 1108013062084804712) (lf 16040943791) (lf 16040943791))) (node (node (lf 15944596496403) (lf 1144021518340046878) (lf 8707908128071660404772) (lf 15944596496403)) (node (lf 11363716799950764785700) (lf 1144000075715313692) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 135804116164807) (lf 738675560569667598) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 1098979473275912200) (lf 2089087) (lf 2089087))) (node (node (lf 1261056275853262868) (lf 116559171977292) (lf 140753327554668) (lf 1261056275853262868)) (node (lf 12685058205) (lf 95669054717996) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 11811553307) (lf 6510338079) (lf 6510338079)) (node (lf 3309867) (lf 12349194254) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3440961) (lf 82473304375316) (lf 1335429)) (node (lf 1286173) (lf 1144030862041055299) (lf 1153035867104346182) (lf 1286173)) (node (lf 175926223028284) (lf 11543347244) (lf 175926223028284) (lf 175926223028284)) (node (lf 1585320401457315920) (lf 16846274670) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 110511187370119) (lf 3309933) (lf 8707908120375079010326) (lf 110511187370119)) (node (lf 7046733833) (lf 9371756716550672252944) (lf 7046733833) (lf 7046733833)) (node (lf 110514274869385) (lf 9371954894725486215220) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798631) (lf 127555698122856) (lf 7986798631) (lf 7986798631))) (node (node (lf 11745222791) (lf 954870333587488792) (lf 17181573200) (lf 11745222791)) (node (lf 131403519221903) (lf 10201169944) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 828743704423596040) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108525703317) (lf 13087653934) (lf 936839987864404006) (lf 117108525703317)) (node (lf 7986274327) (lf 7895981169550786134046) (lf 7986274327) (lf 7986274327)) (node (lf 12691792317210438565960) (lf 16845537300) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3285391) (lf 8707908112678497615880) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 9002749779680795328532) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 5829855753602429288464) (lf 140753461166168) (lf 10551960965571011592206)) (node (lf 97926090784102505085681668) (lf 9371756733043346669614) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 942187) (lf 1071946881670430756) (lf 942187) (lf 942187))) (node (node (lf 13624254603) (lf 3277175) (lf 12349390886) (lf 13624254603)) (node (lf 26941055131685) (lf 1143993478645645328) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328511995280900106) (lf 15033172032) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 128108541542600) (lf 1130533261996294212) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10035389090457605734408) (lf 963877533110681628) (lf 17181884534) (lf 10035389090457605734408)) (node (lf 26941189365777) (lf 8264852999531353325596) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327403610133) (lf 10403020812) (lf 64327403610133) (lf 64327403610133)) (node (lf 17114783959) (lf 129751499767816) (lf 17114783959) (lf 17114783959))) (node (node (lf 47830836387863) (lf 1144021519816441908) (lf 7305793455477668479024) (lf 47830836387863)) (node (lf 11584834534455200006170) (lf 86866519392286) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1827027) (lf 1098963531162615828) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 9395961868) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 8707908119275567382548) (lf 13221798021)) (node (lf 1400995) (lf 6346391609265000529936) (lf 1400995) (lf 1400995)) (node (lf 14430052551) (lf 7896161322331974303790) (lf 14430052551) (lf 14430052551)) (node (lf 1990851) (lf 1044926383417786406) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743115) (lf 3539327) (lf 134152230699056) (lf 95117487743115)) (node (lf 130304007577765) (lf 6346391613663047041048) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 14362001484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906717924) (lf 1044949473161969744) (lf 15906717924) (lf 15906717924))) (node (node (lf 936845489248239752) (lf 107212987531294) (lf 1044936279626416164) (lf 936845489248239752)) (node (lf 434227) (lf 8264925057125391384604) (lf 434227) (lf 434227)) (node (lf 1098999269653250196) (lf 1130531059214909452) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140753999134904) (lf 1153012773199069192) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 711652314142883974) (lf 139651063988288) (lf 1153049059767681072) (lf 711652314142883974)) (node (lf 1548349) (lf 116558836432926) (lf 1548349) (lf 1548349)) (node (lf 761941) (lf 1071941933532561430) (lf 761941) (lf 761941)) (node (lf 3490077) (lf 8707754992490189996044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8707601875600417259542) (lf 13355786375)) (node (lf 319495) (lf 8264916043329066860560) (lf 319495) (lf 319495)) (node (lf 57730333745223) (lf 900818886621462580) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 96767425839152) (lf 15638241445) (lf 15638241445))) (node (node (lf 9961376916589078724614) (lf 9664225296) (lf 134153572876356) (lf 9961376916589078724614)) (node (lf 26941189316623) (lf 783709903146827800) (lf 26941189316623) (lf 26941189316623)) (node (lf 999913480043151502) (lf 1130481580922486792) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718383) (lf 1130534364192292972) (lf 17114718383) (lf 17114718383))) (node (node (lf 29139004497941) (lf 94563100622883) (lf 792724799788285990) (lf 29139004497941)) (node (lf 101716973740181) (lf 109961632350236) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 101165472792590) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1720444884026638398) (lf 882780299661443080) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 101715094462613) (lf 117658683621452) (lf 8707755023276515573828) (lf 101715094462613)) (node (lf 532543) (lf 810742496027377708) (lf 532543) (lf 532543)) (node (lf 15101321431) (lf 2056376) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 135249460641806) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 91269397528596) (lf 1335431)) (node (lf 10478164998020038606860) (lf 14362894422) (lf 8707908146763358076998) (lf 10478164998020038606860)) (node (lf 581699) (lf 9371900847131911159852) (lf 581699) (lf 581699)) (node (lf 1153045214564942032) (lf 16846340214) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110511187435657) (lf 3285391) (lf 96768029491236) (lf 110511187435657)) (node (lf 1333122667527831560) (lf 1008885487811166224) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128107132035269) (lf 13422362688) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 138004682702958) (lf 15638257863) (lf 15638257863))) (node (node (lf 9346855575561) (lf 10939990040) (lf 16509747288) (lf 9346855575561)) (node (lf 131404458746023) (lf 9371900836136794882072) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 1044920334828765192) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 675614716802023432) (lf 16443416757) (lf 16443416757))) (node (node (lf 99516339626117) (lf 98966985867316) (lf 140748629147686) (lf 99516339626117)) (node (lf 1396180759026647062) (lf 783713201681711134) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 778333) (lf 792718756500865044) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 1153056753664835592) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 8560036929110215540756) (lf 2483200005)) (node (lf 855771350710796430) (lf 684626313297985552) (lf 1153055660595642472) (lf 855771350710796430)) (node (lf 117111478853765) (lf 963865983540789294) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892581) (lf 792724797103849499) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3375485) (lf 11140792358) (lf 1155085)) (node (lf 59926672416805) (lf 117657408552976) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162635) (lf 1144024264971223112) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449960523) (lf 1107993270875504708) (lf 7449960523) (lf 7449960523))) (node (node (lf 97316511015049) (lf 10469531676) (lf 8560036937906308562980) (lf 97316511015049)) (node (lf 4362477613) (lf 774704902110019612) (lf 4362477613) (lf 4362477613)) (node (lf 102762974726248130400632852) (lf 792718755963994124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144050111280365782) (lf 828752500516749320) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 5838659603) (lf 116553870213155) (lf 1153029268558086192) (lf 5838659603)) (node (lf 1548443) (lf 1144001175226941470) (lf 1548443) (lf 1548443)) (node (lf 1728715) (lf 10403102742) (lf 1728715) (lf 1728715)) (node (lf 3490065) (lf 7305649320498383061004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3293529) (lf 90170020102166) (lf 1543577607)) (node (lf 3557072901) (lf 7379409277394614468624) (lf 3557072901) (lf 3557072901)) (node (lf 118210990497927) (lf 117659421818926) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315726437) (lf 1098969578946330662) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293082253) (lf 810737552788455440) (lf 13289062470) (lf 95118293082253)) (node (lf 130303739076749) (lf 711652309108768792) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027415695) (lf 17046683724) (lf 14027415695) (lf 14027415695)) (node (lf 130307833233580) (lf 130852286480472) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10134659219) (lf 963859941058854942) (lf 7305793448880598712356) (lf 10134659219)) (node (lf 16308920467) (lf 7379508363183486566428) (lf 16308920467) (lf 16308920467)) (node (lf 65426915254343) (lf 1098963530625744908) (lf 65426915254343) (lf 65426915254343)) (node (lf 2089211) (lf 792708307113869320) (lf 2089211) (lf 2089211))) (node (node (lf 963857191877664902) (lf 954873085252239432) (lf 1062957276547874884) (lf 963857191877664902)) (node (lf 532541) (lf 9371909846634584522782) (lf 532541) (lf 532541)) (node (lf 761885) (lf 1130538756467507222) (lf 761885) (lf 761885)) (node (lf 3440927) (lf 140746884317196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 891813891356016662) (lf 11208417415)) (node (lf 126455515504802) (lf 7379481334988652527632) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729796874309) (lf 954862082686812212) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 1062946279485440048) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956875) (lf 1144021517400522768) (lf 13288276038) (lf 9731956875)) (node (lf 61026049810471) (lf 7379508360984463310872) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770662473870) (lf 10402988040) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 140754334679156) (lf 16577896691) (lf 16577896691))) (node (node (lf 46731190509573) (lf 954857689941966892) (lf 9076590809066900946982) (lf 46731190509573)) (node (lf 103916265447573) (lf 10469605404) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 1130512367651176462) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445881521099734106334) (lf 7674737322161552801800) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 84122707067016) (lf 622659) (lf 8707800059272789360708) (lf 84122707067016)) (node (lf 516143) (lf 9371756731943835041836) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 13288128539) (lf 1827031) (lf 1827031)) (node (lf 3359031) (lf 8560081961807954444302) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 882783598196326414) (lf 548869)) (node (lf 1269787) (lf 963886881576763476) (lf 140750642413636) (lf 1269787)) (node (lf 8523341855) (lf 11543248940) (lf 8523341855) (lf 8523341855)) (node (lf 17114587295) (lf 1269848) (lf 17114587295) (lf 17114587295))) (node (node (lf 1677860873) (lf 3228009) (lf 891795195497594902) (lf 1677860873)) (node (lf 2617548809) (lf 9371729694952907980816) (lf 2617548809) (lf 2617548809)) (node (lf 57730333810761) (lf 8265096207105371308084) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449944167) (lf 140749300785200) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671497359) (lf 89620398735384) (lf 17181491270) (lf 10671497359)) (node (lf 97318524510375) (lf 83567984508952) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750363153) (lf 792718755695558664) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 7674476113383164837896) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 11543273516) (lf 1044936279760633894) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 9371900838335818137628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348809) (lf 1071941932995690510) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249059040) (lf 936823495189987336) (lf 17249059040) (lf 17249059040)))) (node (node (node (lf 1335443) (lf 3293509) (lf 114359142055956) (lf 1335443)) (node (lf 990878240020267148) (lf 15033172035) (lf 1062963868517204048) (lf 990878240020267148)) (node (lf 1663171) (lf 9371954890327439704108) (lf 1663171) (lf 1663171)) (node (lf 140752589652176) (lf 101166076878884) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 900803498022609030) (lf 3195253) (lf 11006574628) (lf 900803498022609030)) (node (lf 11745468587) (lf 7896107262643771342864) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 622656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16577781959) (lf 1130512371275055172) (lf 16577781959) (lf 16577781959))) (node (node (lf 44533509398543) (lf 810737553593761820) (lf 17181769832) (lf 44533509398543)) (node (lf 8781442908838841073806) (lf 139648178307096) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16309182611) (lf 1098963530357309448) (lf 16309182611) (lf 16309182611)) (node (lf 69826975162455) (lf 96766150443016) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 7822122132367603810436) (lf 1008905283517022260) (lf 891813893100847152) (lf 7822122132367603810436)) (node (lf 499763) (lf 810734798640676894) (lf 499763) (lf 499763)) (node (lf 778267) (lf 1130511268542185492) (lf 778267) (lf 778267)) (node (lf 3211529) (lf 828744804203675660) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074084997) (lf 3342675) (lf 891813891221798932) (lf 11074084997)) (node (lf 1335331) (lf 6346382602065745772560) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 7822320302841473335342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 882796796832153638) (lf 1925351) (lf 1925351))) (node (node (lf 24740957921293) (lf 3506557) (lf 12349472816) (lf 24740957921293)) (node (lf 90673421238059478307651596) (lf 6346382606463792283672) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 123158724870216) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 1044943975603830854) (lf 16040943787) (lf 16040943787))) (node (node (lf 114910844559501) (lf 810737553727979550) (lf 7305703376888051138596) (lf 114910844559501)) (node (lf 97318457409680) (lf 9371720694350722990108) (lf 97318457409680) (lf 97318457409680)) (node (lf 121510330671253) (lf 1130511268005314572) (lf 121510330671253) (lf 121510330671253)) (node (lf 17249001657) (lf 6494001586253917896712) (lf 17249001657) (lf 17249001657))) (node (node (lf 87421443301523) (lf 117660831105088) (lf 1153030368069730352) (lf 87421443301523)) (node (lf 2056383) (lf 954849988058906654) (lf 2056383) (lf 2056383)) (node (lf 9224371956932425629850) (lf 138001058545686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3408153) (lf 7674638245168773726220) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4764852231) (lf 3539291) (lf 114359276273686) (lf 4764852231)) (node (lf 810742502000967812) (lf 9371657637358869921808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 900818886352961588) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 101166882185264) (lf 7315693637) (lf 7315693637))) (node (node (lf 774704907479523466) (lf 954842291477438480) (lf 16510287990) (lf 774704907479523466)) (node (lf 8707709976289488486540) (lf 774702703086764056) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040681671) (lf 123159664394326) (lf 16040681671) (lf 16040681671)) (node (lf 1648378493627318318) (lf 1071984265065775208) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14161436819) (lf 13087522846) (lf 1044925280483475492) (lf 14161436819)) (node (lf 64324987412501) (lf 954848888547180572) (lf 64324987412501) (lf 64324987412501)) (node (lf 103366625961301253300994070) (lf 140754333827084) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 208914994659388) (lf 101164197281800) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 48929945346057) (lf 1144024267454660680) (lf 140751448506448) (lf 48929945346057)) (node (lf 499757) (lf 783720897457799212) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 16845668388) (lf 1826911) (lf 1826911)) (node (lf 3309861) (lf 828744804337893390) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 8560226076996030562318) (lf 1106053)) (node (lf 1302683) (lf 14227767363) (lf 936857580050448454) (lf 1302683)) (node (lf 139650795946142) (lf 954857684640301100) (lf 139650795946142) (lf 139650795946142)) (node (lf 12986944728738600517712) (lf 15838961772) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760533807327459983364) (lf 3195245) (lf 1153035863883120662) (lf 79791760533807327459983364)) (node (lf 7046750217) (lf 7822230214356251344912) (lf 7046750217) (lf 7046750217)) (node (lf 99135164195684672269221896) (lf 117659824472116) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7986864231) (lf 138001998348358) (lf 7986864231) (lf 7986864231))) (node (node (lf 11745222795) (lf 89620398833688) (lf 130855843250256) (lf 11745222795)) (node (lf 131403519221927) (lf 7822320290746845429784) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101206673) (lf 882790748243132424) (lf 15101206673) (lf 15101206673)) (node (lf 7852433461) (lf 7674485120582419595272) (lf 7852433461) (lf 7852433461))) (node (node (lf 117110136283283) (lf 963865983540641827) (lf 882796792335859750) (lf 117110136283283)) (node (lf 9002857884217955877012) (lf 139648446742556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 1130485979774369812) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 1044909887320686600) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3227975) (lf 135249863294996) (lf 872488965)) (node (lf 1302559) (lf 17046683715) (lf 1153051260938453072) (lf 1302559)) (node (lf 55531042086981) (lf 7822230230848925761582) (lf 55531042086981) (lf 55531042086981)) (node (lf 942183) (lf 90170356072484) (lf 942183) (lf 942183))) (node (node (lf 2885787659) (lf 3162487) (lf 135250937036836) (lf 2885787659)) (node (lf 15772016811) (lf 954842291477512208) (lf 15772016811) (lf 15772016811)) (node (lf 1044949476249731208) (lf 1144030862041055296) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1621353597059760200) (lf 138001863344196) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 44533509398537) (lf 954852741669879836) (lf 17181818990) (lf 44533509398537)) (node (lf 1450033) (lf 7379409283991684235292) (lf 1450033) (lf 1450033)) (node (lf 64327135158293) (lf 140747891343368) (lf 64327135158293) (lf 64327135158293)) (node (lf 17114783987) (lf 114358336749576) (lf 17114783987) (lf 17114783987))) (node (node (lf 7822230220957885309060) (lf 12080144436) (lf 1071957878195994672) (lf 7822230220957885309060)) (node (lf 516123) (lf 98966650126366) (lf 516123) (lf 516123)) (node (lf 1810635) (lf 137998642118676) (lf 1810635) (lf 1810635)) (node (lf 3195149) (lf 12349177868) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 882786896731209748) (lf 13221601413)) (node (lf 417827) (lf 7822122127965194256400) (lf 417827) (lf 417827)) (node (lf 12027664485213765386246) (lf 1008901980485681198) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1990891) (lf 936839992360697894) (lf 1990891) (lf 1990891))) (node (node (lf 42334217805837) (lf 3408255) (lf 11811881008) (lf 42334217805837)) (node (lf 130303739125925) (lf 8264843990133075312664) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 14227767372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315693645) (lf 1130537660177088582) (lf 7315693645) (lf 7315693645))) (node (node (lf 7674638247921714299016) (lf 107212987432990) (lf 1153018272636338212) (lf 7674638247921714299016)) (node (lf 11879694480) (lf 783712102170083356) (lf 11879694480) (lf 11879694480)) (node (lf 1098999269653364884) (lf 85221547114508) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443580601) (lf 8560036922513145774088) (lf 16443580601) (lf 16443580601))) (node (node (lf 118207768879239) (lf 1597504) (lf 1044931877553242160) (lf 118207768879239)) (node (lf 1400987) (lf 1144001175227039774) (lf 1400987) (lf 1400987)) (node (lf 794717) (lf 137998776336406) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 140749837533196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 135249997512726) (lf 9597689991)) (node (lf 8412526040113556504708) (lf 774698305845559312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852103) (lf 1008905279020466228) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 891809493645049904) (lf 15906709733) (lf 15906709733))) (node (node (lf 17043571204107) (lf 1008913528579162128) (lf 13154058308) (lf 17043571204107)) (node (lf 26941189349415) (lf 9371720692151699734552) (lf 26941189349415) (lf 26941189349415)) (node (lf 14966907023) (lf 698134917183275016) (lf 14966907023) (lf 14966907023)) (node (lf 17114718439) (lf 1130538761970434152) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465171) (lf 810742501865848876) (lf 1153049058962374692) (lf 29139004465171)) (node (lf 11363716799950764785684) (lf 900805692481929244) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 118211661586583) (lf 1130494775464869902) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 140749837500424) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261056275853262856) (lf 116553870311491) (lf 140753864425588) (lf 1261056275853262856)) (node (lf 12684992669) (lf 9371729710346070769708) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 11812429872) (lf 8523604055) (lf 8523604055)) (node (lf 3375405) (lf 107761669537806) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3473729) (lf 8707538824106122330132) (lf 1597573)) (node (lf 10478020865789331144716) (lf 1144030866671910996) (lf 1044943972181147718) (lf 10478020865789331144716)) (node (lf 1441187619047702576) (lf 1144008871808434220) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401323098192) (lf 16375832692) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 84122371432581) (lf 3162479) (lf 1153049058022850582) (lf 84122371432581)) (node (lf 7046832137) (lf 900799095143661584) (lf 7046832137) (lf 7046832137)) (node (lf 128107132035271) (lf 139650057355316) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 138004280049768) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745353871) (lf 963853888912908312) (lf 15570108504) (lf 11745353871)) (node (lf 131403384971431) (lf 1143997876692156440) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 936833943771676680) (lf 5839167571) (lf 5839167571)) (node (lf 134706483601589) (lf 1153002877594271752) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 99516071190661) (lf 98966985769012) (lf 8560226090190170095654) (lf 99516071190661)) (node (lf 1396149972701069334) (lf 94568603549726) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 12691792317210438565912) (lf 738675560972320788) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293443) (lf 1153049057083326472) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409392645) (lf 3457353) (lf 828753600833699860) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 6641512492847125954576) (lf 140753998102616) (lf 10551960982613777399830)) (node (lf 97926681079912863791333380) (lf 900815587818078254) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876611) (lf 1130537657895387172) (lf 876611) (lf 876611))) (node (node (lf 11476787339) (lf 3449251) (lf 107763280150566) (lf 11476787339)) (node (lf 59926672416811) (lf 8265096187314162008080) (lf 59926672416811) (lf 59926672416811)) (node (lf 1925323) (lf 17046683712) (lf 1925323) (lf 1925323)) (node (lf 1925227) (lf 1130534361507938372) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 1008913529384468508) (lf 6494001601647080685604) (lf 79724190736521)) (node (lf 4362477615) (lf 86871887822876) (lf 4362477615) (lf 4362477615)) (node (lf 64327135043605) (lf 738675560435449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 135249057988616) (lf 16577781975) (lf 16577781975))) (node (node (lf 5838675991) (lf 109955995164736) (lf 7674728336952530599984) (lf 5838675991)) (node (lf 1564861) (lf 954849988058808350) (lf 1564861) (lf 1564861)) (node (lf 1827019) (lf 1130537656821645332) (lf 1827019) (lf 1827019)) (node (lf 3326223) (lf 129751768203276) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7231862348606289805445) (lf 3178841) (lf 9003056024455457079316) (lf 7231862348606289805445)) (node (lf 1466531) (lf 6420178585559972954128) (lf 1466531) (lf 1466531)) (node (lf 15503794375) (lf 8265096203806836424750) (lf 15503794375) (lf 15503794375)) (node (lf 1990819) (lf 1130531060959739942) (lf 1990819) (lf 1990819))) (node (node (lf 95118293049483) (lf 116559171977283) (lf 135251742343216) (lf 95118293049483)) (node (lf 130304812916909) (lf 6641539518842936737816) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114897932) (lf 1144031961552699468) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130307833233580) (lf 127553751547992) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1204243) (lf 954852741804097566) (lf 1062950678135930916) (lf 1204243)) (node (lf 942131) (lf 95667980976156) (lf 942131) (lf 942131)) (node (lf 1761367) (lf 1062934733606715404) (lf 1761367) (lf 1761367)) (node (lf 135256306679992) (lf 828759097586614280) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7895918115861830975622) (lf 109956263641123) (lf 1153051258790969392) (lf 7895918115861830975622)) (node (lf 4362575925) (lf 9371900839435329765406) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 1098963531296833558) (lf 6241820701) (lf 6241820701)) (node (lf 3522845) (lf 936825694213242892) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 6494001593950499291158) (lf 10134610055)) (node (lf 3154436103) (lf 94567664025616) (lf 3154436103) (lf 3154436103)) (node (lf 48933166964745) (lf 7822320306140008218676) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 138000521166896) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448974183116652550) (lf 13087408144) (lf 135253084520516) (lf 9961448974183116652550)) (node (lf 61026184060967) (lf 8264925054926368129048) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071971074081079438) (lf 698139315229851656) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1144045712696983726) (lf 1130537662727225452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46731190542357) (lf 94568939356204) (lf 8560081975002093977638) (lf 46731190542357)) (node (lf 99517816152213) (lf 954848888547278876) (lf 99517816152213) (lf 99517816152213)) (node (lf 999917328870719638) (lf 882790748645785614) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14093884494345342271550) (lf 8560172030501967134728) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 101715094462601) (lf 117660831105100) (lf 1153030369411907652) (lf 101715094462601)) (node (lf 4362592303) (lf 7822230229749414133804) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 13153894427) (lf 1843423) (lf 1843423)) (node (lf 3457327) (lf 17181032462) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 96766955749396) (lf 1597575)) (node (lf 85837127663780156267462668) (lf 1144031964036055126) (lf 1153049061244076102) (lf 85837127663780156267462668)) (node (lf 614467) (lf 8265105209906579554348) (lf 614467) (lf 614467)) (node (lf 123709958095056) (lf 2097307) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 684626317392527492) (lf 3309935) (lf 12349374500) (lf 684626317392527492)) (node (lf 1400875) (lf 9664200720) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 1144024264971190336) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 138005085356148) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175854093) (lf 10201096216) (lf 2097240) (lf 26939175854093)) (node (lf 131403384938639) (lf 8265105198911463276568) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1130531058946473992) (lf 16309199059) (lf 16309199059)) (node (lf 1103514964915290292) (lf 8707538817509052563464) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525670533) (lf 98961147322420) (lf 8707908129171172032550) (lf 117108525670533)) (node (lf 1396180759831953430) (lf 7822203200455068467230) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 761931) (lf 1130500273425743892) (lf 761931) (lf 761931)) (node (lf 3449251) (lf 78074720927756) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 9002758786880050085908) (lf 4630683653)) (node (lf 999886538786652302) (lf 7822104113566684741648) (lf 1153056760107286632) (lf 999886538786652302)) (node (lf 125907571875973) (lf 1008901980485582894) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925349) (lf 792724804284579878) (lf 1925349) (lf 1925349))) (node (node (lf 15944059559947) (lf 3391869) (lf 127554489745446) (lf 15944059559947)) (node (lf 59926672416781) (lf 123154966773776) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388921869) (lf 7896161336625625464904) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235))) (node (node (lf 114908697059465) (lf 13087506460) (lf 8707610890496253411364) (lf 114908697059465)) (node (lf 3288702993) (lf 774704902915325980) (lf 3288702993) (lf 3288702993)) (node (lf 102762974726246480931749908) (lf 1130500272888872972) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17249001717) (lf 738665111585325064) (lf 17249001717) (lf 17249001717))) (node (node (lf 2080563207) (lf 116559171977280) (lf 7674737344151785357360) (lf 2080563207)) (node (lf 2056381) (lf 900806791993557022) (lf 2056381) (lf 2056381)) (node (lf 2056403) (lf 738675561106538518) (lf 2056403) (lf 2056403)) (node (lf 3178773) (lf 738667310608580620) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 91269531746326) (lf 2617319431)) (node (lf 88255274414894044026257412) (lf 711647911062257680) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503909063) (lf 9371909855430677545006) (lf 15503909063) (lf 15503909063)) (node (lf 7852597349) (lf 1130537658029604902) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049477) (lf 89619861864464) (lf 13960151120) (lf 95118293049477)) (node (lf 130304812884109) (lf 8264852997332330070040) (lf 130304812884109) (lf 130304812884109)) (node (lf 14966988999) (lf 117661971955796) (lf 14966988999) (lf 14966988999)) (node (lf 15906668716) (lf 134150821412952) (lf 15906668716) (lf 15906668716))) (node (node (lf 12013707411) (lf 963857187447791646) (lf 882795692824231972) (lf 12013707411)) (node (lf 1089970077883973778) (lf 8264952078723155656732) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 48934106488855) (lf 1130537656284774412) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056435) (lf 8560081958509419560968) (lf 2056435) (lf 2056435))) (node (node (lf 963857191810515078) (lf 1008916280780783688) (lf 140750643200068) (lf 963857191810515078)) (node (lf 4094074925) (lf 123155906297886) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 140747891458070) (lf 15101305045) (lf 15101305045)) (node (lf 3473695) (lf 8707908114877520871436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3260771) (lf 1062950677196406806) (lf 13355901063)) (node (lf 1035923583015338118) (lf 783705505100316688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 963869282075770932) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 1130533260654116912) (lf 16443547813) (lf 16443547813))) (node (node (lf 87420906365063) (lf 734172511369134104) (lf 127556637229126) (lf 87420906365063)) (node (lf 61026049810447) (lf 810731500911099928) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712209) (lf 16845438984) (lf 1712209) (lf 1712209)) (node (lf 16443662547) (lf 5239505895649074839560) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801187861) (lf 963864884028997667) (lf 1153018272770555942) (lf 46732801187861)) (node (lf 101716973625493) (lf 1144000075715411996) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 85221681332238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 891787498916200456) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 101165338640532) (lf 1597516) (lf 1153035866970128452) (lf 101165338640532)) (node (lf 516127) (lf 94563100786732) (lf 516127) (lf 516127)) (node (lf 17114587351) (lf 13288824902) (lf 17114587351) (lf 17114587351)) (node (lf 3408183) (lf 8707655914397899292686) (lf 3408183) (lf 3408183)))))))
set_option maxRecDepth 524288 in
private def p38431 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e4a9d1c4930d69209e45d887b0c751e663cc8826915f22e445753a1a652023a9cad395011d4e7e20d803508714e763e787daa73713c40a95329a65220829ccc0350af94e5e34f8544a72b1eb4407883526654e4e20e86930aba114a9c8c30f25c54e3e206860709ad4e36955882ca71320cc9c486ae8f171e2c40f538b8c9e1bda9c4c86911114e1e98c88828afb106c3348531087115ee2bd85b50af94e1628e8578a70714cc21c5269884649a29c0c6930aca114a9bfc6a700ea118a9bec043026e4d223dac8b30f694dee009800f03a94de600781d68f8b22743e243918a1e4c3a1c6c39107720e329bbc20b0bd6101c3b99259046d4dd62fe84550ae94dce2ef93718bea187a954c08125514dbe0e686010af14db60ca85e30a9d4dae2fb8622916318ec396887b117622c2958c40b25614da6021809f003203920eed02103d243820ecc1dd003607629b3cf2921c60a5484f5365a26642c41b49030a6c709440268266a6c30fe42f692faa6bf438481081e520c11b7e0ae81a48db7177c30f463f8dbe18fc36d535d8bb2032c98086d1058e4d6e46287f391461fca9acc4fb09e602e408c430585420c12137c68104dd150e2a185c684870ef41db85fb04854d5e086802aa6ab05740eb53538c7a18fc37b53518b7213d29a7c15d03554d360598118a69717f42e3534981660392941c20f2506171a99fc18d267d0a0e12986a90505189e2d58626a68f17dc30f86278b5e13ca224c4230bbe1122120c6050481189631385ab0c494d162f0930ea6870e6c9a0c8d1100322dc400533f8bc6491a99ec2e305d60aa407152b388124aca115c20d04554cee2fd861ea67302cc07153378a3e1c12453c8bb114d20ae12a82a900551de63bc86f68f171e2c4158450a66b007432c53338d2e114620e84508ef70c4c3bd86f6a6631074036845291572274455532f877a0f3c170532d84a61a9432c532b8bee13d213fc6a500e609fa994c8bb0f4d4c9e41588b90f494c9629c93239186212e45b884aa6431bd408c84f4a63f092401c866304bd22fe1fb84128f3b22fc3ce886d0c214c761ed8414a6370f743b24437883610da226c41d08994c6645c882aa62f4c5c98c90bf050a42a298cc293051a426a98bd09d21a20a24859531582ee408a989c06f00ea13d237fc75f0dfd4c4620d866108fa10da987c5f70c3d1bfe37f85c6a61b0a9c05b8118a6174c2c096811f1fe14c2e7cf81271f654c260ae81a681d7181c206878081cf039c00880eaa60f141409952fba5f61842982c20b07fe06cc11b530387ee216a980c3e70da21da297fc3dd0b9e17a497ec61325f7105c2cfc87310ea206226bc20f04811346268859f09ad4be62e5858d0c194bde2b4879f0fb906be10486110a6a086a0d4c1a9002606ba054c251008e19fc1c0826c814f02a400780a6a5eb01c405352f380a6110a978c5250f1f138c2bb478d801a1e3c3c652ef8c264bb63ba92eb919621aa3e4c8b70f914a86004800125414ba62058782a5cf19cc22052e58cea1ad23d5d2c90f55151612982808a8315042a285c6a5c7094c34f827ea5c31c743ab52df884a125c34e846290b70f7420b47958f2a216c2cc52dd82ba076a3c1c75d0f054b6e129827aa5b3108c22452d78846094402a802a9b1319e422048ad8cf2112244bc8b9112d1e663cc88ac89bf136426f856f0b8d361e6c48d870b8d4b56340805508894b4e4348826a5a321643f2c8bb0fc94b3e2ab8598a59b14cc58752cb82be0f4a05dc21301750c2e185830707a54a862cc92a108714b2644e885aa58f138c27083288f471f8c30987a310ed4ade01081de8fb34adc3ec52c58dc20ca2961c86b0c254b063ae82830d4a1aa43c152bf8d520a0295ec2530505058e0b181d4a57705740ea524f8bc2493a95cc3ef04514ade466886aa56b067c0c6802a833306240cc802a8453178c11452b38c0a083c08b8242a5631d7430186f50f014abe12986ab05051ec641188b30f614ab641287c1913a1f02448c8b311211fee3d187faa55722ec41052a98d560a02953c8911166208a427c8cd109d4a963e7886c8fe323043f84853a4be21b2428c87510a51e7e3cf8850900b214c43a8804a5471664950c8211176216294fc8211176221294ec7f9116e230a94dc2a706494a6692588c6a52f02f4365928ea52b021c7935293919622f2948c25504ae0f4a947c2a705cd4a3614490aea51707f41ba8202a4df0fd49375289a4ee1052943c8130f9f23043e747bda4ee104a3d0c7a10f794a160888242a50705941205281884e10a42e3527f8a2e15a293ec16b0e0e153a93dc2a707d60f4a93cc2090bba086a93bd25f102549d61f68193248d49ce1a782e6a4e308ac11383ed035549be1aa839aa4db17743b3526b83360812934c67d088d499e209881b8f46206a43cc78b10f218ea3fbc8a30fed1fd646687f4a4cb05740155263841e090a930c51d0a9d497e46088bea4bb204492dc8cd0fb1496646987e190ea1f82465c8cd1195495e05e82e6a4ab0fac1715253882e494646588cd1021493e1f7822aa49b0fdc1ed82090666105c0638819043a492e3d087d4a49304cc3dcc7cf11821ee2114c20d032a08a2923c20d0451491610485d107b6086a30bc20b0bda0fe411b46158c2e167430a441987ea1062921c6c9079e171a920c4b709e5) (ReplayFast.packedGroup 6 0x4cca56dc60724c52a9e01d941691772a9c97a88bb20ba2f0456d4b118cd210e256dcb1103862b6a5e0d429036e06cc5e04adba8522b6aa0ed41d01ed50ee0249424a86f049c84e543380ea0292553caa711764bd4a198cc4a8570d640b44aa780ea22dc45a8aa72856050c854909b051a4272a15c07527a7010c05148bba14a4f4c45d54258ce61112a0fd15522720a348a2541d8f6a1e42553caa71fd149a62db861e954f4294a0e9419154e22ec97a93fb27f250ac338854b214e428c85090ad24d214c465f478b8d161e2aa0ed425154e50dc852942111764bd427b941f283a0544a1cc30f04fd50de55392f500ea22dca0e942583f2427aa0ed05d214e018c854901b21423eac84d881d02b200dc20d80ad0496509245dc8bb00ea22d4a0e915f08fa459a553caa71fd150aea0c942a91171e6c4454aa7a862427c0fc8aa6a86b17ec11f4aa7a14a50849e992f5154e02440a884f7286a233484d5435a1461074999882d00ca092c80d8fab20ba056401b80ad0f192a9e5539433a14649a6853855f20b915262a49268a86301d4231863d00921112a17c74d2161506603a88b4a7a7506403a93d3214950b63038244a833506445a86732857219c27b4e2d9c5638b42e35419a8324292a14c605047d509e03881daa84b1e2440f54238026076aa10cfe902423eaaa0fcaa727f64fe4459854d15522a942c090a6a5eb4bd4009807103b607dc84f541d890e11ec8b0541b8d46118a97ac07125ea427aa0cd0a9090e429aa0bc4c72621501633c8444a7fb00dc3c653f98b6a16f427a53d3a14e11bc851538381a600aa9c0c5fb24c54d762f083ed04554b063c28624a50b178411352718b6a153a921d30f0bee4ffa8aec4f7119b0c3c460c6a5257922ee45d916308ce457a45dc47b08de457245cc605081a498a006c7c1001922de3558462916b1a7423148b3a61e17dc9fc41af8ba206ba2a3d2810a8d228e21193d2913b01f496d427b80fa09ea440c20d24e121fe1f3935c90fb094c96048758ec2490a439c043280921a603793fc90cf1a6435a4865883a4e0210dc209043508ce10582328473082c11c425f8492097a10ec2090439087e104821e842f082410b421984120862219c41b086510d620d84348477082c11d4237841608da11ac20b0469114e20e845290c71024942481d89024e0a3f1c81d0fc51f5e40e87d6901b21d4406484190ea21ca407c87510811f2e43a87ca8f37203c3cd47b7901e1eda3d6c80f0f59202643488088f2f21a43cb485d90d22172419c869106520fe451883e906f228c41b47e991461fa23ddc8a30f751fe645b87f89017230440547eb91821faa41cc8cd10711ff646687fc90c3227445a479391661e4a422c8b310891ebe45d87ae896b22e425a478991721e2231dc8810c75217e43f863a908f21f431d45a990ce16a241dc8630b5120e642f85a8901b21942d4480b90c216a228dc8470a3512d641c84b4901320ec25a43b5901a0ed23f6c80b07691fae40483b4854b1fb415247938fd60a92006c79300191e463c8800c8f131e2400647978f2e00323cdc79b00194ef610693bca757019c9d554158bc24cea9bfc42526fd4e9623b93a484df0944137427f84a609fa99bc75f266d4cce0369332a5e7108c9794d8988463622456c42311594b9e21192e6a82701f42a254118d3e4b92927c20d249d05a610881688e0b1d7c38242b184aa0ac23bec75d0ef91dfe3ae877e8f031d743c0427d84a609f2112c20d0449089e1068226845b0834116426d84a209b2134c25104d109ae128826a8887108c22146c98ec21b22231c42508c50d7e12b835e8a5310a4294426784a2099a11fc20f047d09161078244847b083c11e526d87d249b2222c423088911062118440a81f01f495f53d78c064f5a9eac6a727a9503603e9396a76301e49d840eb8eba03aaa05c081255d4b5621192d484f7094c0ec810504f5502628e8574a80f071c01554058286027aa01c0f90055500603892f583ee0292175c1f725e90b9617283bb05d54ffe2d784f8a7fb04f404f5383807e4e0a9fdc5ab27f316bc27a53f78cf24eda3eac7d5076a21d440653f580e60a0612986a505014fce03992bea7e317fc97453ef80e602929f6c78d10594fae2de857ea7d3094c354827ca57f094c95f5383883619849c153e7a50e10429efc41d27bd151e37f85c702ca14a22a1c5470a8510e620d8438a7cb01f414153e38d1611429f0c10f00554f7e2af8452a7bb02d42e353db8d82171a9ecc6bf0da94f5e37a92e8a78707e49e144ef89de171a9eac42500fe15cc23148998d7221ee373863b113222ec43d53d380a61112977c3fb111f17ac97744fb9176223a27bc4f70b6e13ea9e8c6690a6e1c4244dc8b311354f3e15f866709964eca403c8cd100e0ed29e6c15903ca14cc01f8182a79707a429a8598a78f4f1c04753c98cde1afc36c53c78f5a203c41a844f883a113a954c253255115560f980a48aa315442d68554a78b1e6438853c3808a0292223c423088d4f061808451277f03dc3da882ea77b178c11353bb8b7a16dc2ba47c391721f0a9dcc5bd0ae94ede211804f08894ed617686e69043208429988bb10b2166a9d9c6b90da50906120934ca7630c3497153af8c96193401553ad8d221b9a9d5c69108a14ea60308450a74f1cbc32c53a580c2)) (q (ReplayFast.packedGroup 6 0x553e1f6954eaadf1cd49eb556d85420b1aab5c1950a9955a60e78202aacf206c2d455658bf21e142058780aac7178493a5251a4a21dcaab0c2a1066a21faaafc52502d1557602280a2aab716b42bc555980f24b6aaabd2a909ed54c6a9888c2a9bf05aca6f8154aaab101c2f98774aaa717e43105551897202eaaa7c1930449553633d826aa9f305aca7c554b87ca534438787d7119254f29c5c649271555262f08390aa8f0a84a5552c581da4b123f7c8070fde0b12aa2c3a7072d550e3f587ff072d550694e836caa7f177ca69553d8da217643b5553b8bf21e1431053018bb24c02a9cc3b1056a0db2a9bc3552a6b1c3c1b755338826204c92f9300aa63212c29e551d89725472a97c7970c7554b61fd8772aa570424191552987c61c3c3b3552790a215a2a92c3ef01ba08940c28191298616bc048802b1056541409e80baaa43036ca905523854e0d1408486f508160ca2a90c0d50055547e3c294f2aa3b03f405d551b901a231aa8cc7bd0ecd545e20992770ed1133640784cca6830e6c9a08772aa2b066c2a755138bc2493c923804b01ae0614015436f87c60dbc3b3551190021f72a87c67d0889543613e940b0dde13daa85c6a504f954261f79508909b0a1c8bb47fb909a1fec1b855098bc2530aa82c0dd044a54141735503aa060b82a83c5e11005541617081912a0719ec136550187d217743658768a9ff064c1c554fd8a3a15daa7dc45f0cb153e6383838aa9ef09cc1cc54f581ba0892a79c50f0c494dae287936aa9e305ac1c654ef83360e2aa76c5df072153ae03c802aa9771904a5d48038bee18823fbc7f7100553a646388410c19539e03f92ba8fdb0d5413987ed0fee0c0aa66c40929995396203877324b208e2a71c17504350dbe94e836ea9c30f2417154df817a087aa6ec1a1248d536e4288776a9b3203446954d78e521dcaa6ac3650591534e2fa8620a98f531c26754d187be174c06794cf82fe087aa66c1052701532e2ef8620a9931a7c13e47c78f8e07aaa63c83f0fa5531602380a490a32144469480f901e231a269c8c5107e134aa61c0dd04551f1e3e787c6a9830b8415586d4a97f153c2a594bd80a65012a5dc64f0da952e60288266a96f2e5c0678b36a96b19d413453078bc208aa3efc0cb01e20cd411c93070f761f7a2cdc5330b364b2401f882528e152ce33a94b1808e09aaa0cc49b2831088e02581ad041a088c2e348a38ce6228a932c07724c952be0b0802aa95b17e43bf4b118a6e2c4218fc079063d52ae40387ef058d52a6018848328e1529e026826aa94b19fc13453a38ce64e8a223c681088d5276028949ca947014433f838504d90c760278442862f0c7418b46c78d02015496c42b18d8e0ac21a5c30d069552860ae837f0355527e1c0826c888f015422354898ce612749db454980a61522277c673291113a627484eea93b19d4a4dc37f04d952663368436a92f23243b55495893a1ad2a49c69d0d690d2e0a0834a97832f043d2549181021512a47d48b0a8a18f4136948d86e60c2c96d548b85a20dec133548989261112a43c2cb07a50c46188834ea90b00bc08e948380b64eaca40d327011d51fe33f826ca8fb16ac2bc547b8c7a09aa947c3eb251d51e60e48168a8ef01cc9cb54758cea09aa9a5c51d269551ce2da861ea8e314cc21c546f8e3a1542a36c1f3013d114e2af846f08a551ae340826ca8d30f0c173546789461ad2a32c049093e028aa31c68104d54ff633093fca8c30b4c135545f83ca51767f4855f0f2b1e5441853ed82b202b401b93eca8b701c40fb809ea7db10749f68fe8a8b3011c13354578092028aa2ac03f0836056400693cca8a701cc04f54518bfa15d2a27c0750936028aa26c0490942028aa01c6ab02124af29efc15d28064d5218fc31f11813fa603593de8007000c7f4542f8c22202c43653bf80ce4eac17c93be862f0c5c1e954218b6a16f427c515d8b76171427a50a1a71a4eaa45dc07322b9000ea10844b000601cc45d90a108564e5c25250a1a85e22ec85084a1215150bea1080671176119434584512632220c84f88bb08ca1a2c357865f285e42b2a25c44b09ed50de32386d4a843000c95490a2a7fb207494fd29f0d5d000e0018fe883031c742a54003a13642940c0943727fa22ec232944b0942427485090a700ce4ccc17a882f0f6a03dc001882d255615f4a10544ba8960a34854544b830242723d8c667015a00ec15f80d10f6210daa24c5b50a994ff645d93fd03024c5aa23c5df261d51161469166a8831314988543fa87e4c420c0c18121621d4484f5421a15a1d2c85853fd8936428a0c0cfe92136060484f90a511761194a22944100e221cca1090a3083a4ccc416882f0f6a01941258fab015a03d411781d726aa055c9fe901aa88b07dca2054438cbe1abaa20d05d072a42bc3a390b0a87b19743574181a1363fa484f90a7117601d423290a5287a0604439942121523eac55384c7287f208c4228508a82f0e0c2a54181917607dc0fc90a900ca092c0f0841b08ca4294a0b80bd20ba378c80d803f103a14cc0ac881f104a1e243e092c901620602a0bc465214a41747d59417203550f645d84952141505e01f80ad098e505a0c0d3cd0302166c2cc83e10ba20874305855b10721f32410c8211039505e20d81590a661e2440f8434a5eb18243c34bc1a632) (q (ReplayFast.packedGroup 6 0x4b5ca4e8e470a9a366472884c70a66055455753a99dce37bc68e828b1ca9384e9bd8dd091db3b9c70588ed1bde1a141e783bd0cde4efc1708e1319de57249d48d131a460f3c1e286b508ca397467995bb0a8a0c92ae4cd230426084496b83cf078a1a7c34e869b14e6340c192805105ee33dc6958d131a1e16ec2d985c11a3215d42a685330aba3152709ce1311da17142dd95c90d3a13f2ae4ce1311da1a1433795c52753125c35a4e138d0a384c2328e178cde50dc35a4e13842608441de83cf277e0b8496b88ed1bf200d4709882d255637cc3a7949d2b7e385a709ce1309c637fc34893a8ab8f14cc3ca55c58b8a16ec27e55c3950a2a7cae0c33314ed56fe58893991b5956f61488e26ab77084c107850d02314efe31f868491db1a1435f93bf11da56be33786d6a82f00cc0178d3691db3b9c70548e991da160447453bf8d0a1afc1de83cf275f0b849d6c67b0da93b9e6f7829719f939ce09781291a9939ae2e285bb09e53976056811f277d1b7e02986de9c730a247124e358a1a0552719c1df255215d248ac2110b6617041098e6b1aca36742a6853303ca2454489802a9acb084410685b30b82069ca0b81a49a0f09841704c1180c2017c73792a91c7d2fde14a8e6729363892539c21104264eba4bdc5c50b761a6434e84f28c8f191c36e46858d0a37ba3d8c12d098e29ba342ce0f077a0f3c173897b0d0a33f43d880491bf20afc71949759bfe11ac70547b199de012402380451a0e34dc1498d530f621d2c6b247b19a6634dc6a283bd0b660f2c2e08d5d071e154c5fb46859a6a1a144bd87b112ea29cc608829709ca3602608c29718223ac402a8d57852238c2608c12908da1be2539c4e1052e3b1a4bac7b102520afc04283bd079e0b9c4ba815514dd25d626482971da91ec63d880852b660afc4bd83bd079e0b9c10885b30b82084c96b80510cea25d4ad485530516391c6cc8e5d099614dc60749758516390a3d8c6850d32151237cc4cb0f611a164bd8015002e0ef41e782e70b8a16ec1e285b30796170443a8d57064a1a14148829714e61be471a8ee712ea3a6a539c3cb0b8234dc6a98d4112eb19d434f92bf1c711be62d985c512f616ec2e08875079e0f146ab83250d0a0a4414b8a73065200b400a8017077a0b9c09486f912ea132c7394975857e042453746f98df23ac433393cf099611b444ac89525a610da37cc691083a0afc35c869f1822389c74586750cce4f3c2658659111a25d437c887898231a7c1e585c1281a4afc60886751c731964ad48704982316ec22585c10afe38a46df8e39099615946084a73802a005c1e585c100aa38c49d68e268d0b0f3c1e28d57064a16cc2dd85c50b8221d44bd8015002e0f2c3428a7308563aa41498d1d1a164eb634f8673257e19643a7870494e71a1467782bf077a0f3c17383c51aae0ca470986b905da343c9e784cb111a225c0848a6f275a56ba342c3cf078a355c194810912f6011c6838049077a0f3c17383c51aae0c94709820d0b7617043428ea91a8a0a4c75893f3281a3af46e48ead0af215845a18c11019229ca342c3cf078a355c4bd80471a0e16cc2e280450d720c9417683bd05ce16ec2e086851a6e4f3c265888d14de225c09686e7214a1a449638e2c8d0b0ef42d983cb0b820a4c34284cb1aa634cc6a0874f1aba153c1c78bf78a6e0da45fb46858cce1ae4369888d112e1b9c3428544ab5f0f3c1e28cef1a2604b49638d169d533aa402a80491a013aa668780471c5139ce75284e31d51355e6ab8e732b5e3404ad98297257a1a7c71855af9ce6355cad9829105264af434f8d1cab5717b4ac34e739ce634d273ec213041e56ba739c97b077a0f3c1738d571a0e01247398e331c5139ce0248293050a30542658eb125c6391a6abc21304224b5c4bd8047077a0f3c1738d5719de0a2c69c92bd0d3e0a5c6a94d57857e355c719c4cb1829355e687828b1c8e4af434f82971d6125ee1de83cf05ce56e41de83cf05ce25ec6838211042656ea683cd072b56355a683c2bb057e38ca4bdc3bd079e0b9c73e8d3d1c4a0b04108821312f613242658e731cd6108c01582530c8a38fc222849f050e341aaddc989130a00aaadcc211042609ac1288643005556de1fc841492f70844109897712f600aa754cea9099213146a24ea99a9a132c75455b5ab621284ad9d5b3050a0a4468155b39c460a2c68055b1ab620a4c1468e22ab6338c41428e54ab5f04fc08c55ad8526354aad5c2bd1a6d1e562ae8795272556a61c08268ab4f033c10e55a58cf219dc2a555a38b9e4a243b455a187ea0e5c20a959f90022052acec7610d8a171a05cc5e3017202cc2e383bf0455566e2e894e2a8df068ca37559983a2074c01555978bd608242e8880aab2b17a42f58cb2ab2718040e6823eab2318040e684d6ab1f1744abf558d8ba255fcac5d2a50c2556262de85b70af1561e11c95858fb21842ac1c8cb24b6101caaa82390dc203b427e53eb8bfa4fac27e55818a3a17f422a93750aee4dde39081b126ed55fe1f280c7043955f62f585ed177955ee05e80ed02a155b62ea870f0ed64c8c29ec5170b0a14f294ec193071944fe1ec83332ad93d067a0916d051e44fa1b8d29d06e155e6327871eaaef17f423084fcaaeb102c195c7350bfe1dfa193c32b07860c9aab9c5fd039215e2ab8c1952779) (ReplayFast.packedGroup 6 0x4afc77685790d0a35d43d2808f08ca11dc45b8ec69aeb4c649d292a91d8d1a160018a731a2e083408d86851ada04746a98d4985b2039a6a0c2110b761704107807d281e38ca691c1410d09345e14a8de48697000c1a58d491a150d2e0018d171c8e0b54028804d005a0154691834b19fa35d474a805b1bde36846a08e8b1d2207a440e811d2741348e68b800f119a348a68bcd171a1535366a68d0a9b330b5431f40e1841a084c0704d9782120532691c5bb0b8a39ac27c4a739a4629cc68e47998f324f426b6cd81052a35b26bdcdd1052a36fa6b8c00319f9359616a86d69a9b390c1438e269a933a5414a8e269a47348c72a82871c61348e14782951c45345e74a828f1c8529ce68182891a01245634f89d68d0b084c107830d0231038616c80e0850319ec16e826a80d3129405140039be616ec2e0800303c207e40fb891500d2094c95f8d170af24e5c14088b70d0a36f46ff8e071b2637e470d806b2b8d0a0604d8a730a8901a600181f70b76170403482811a46506258cc7430af101a614089151632352403480029a9304dc09e817080d31d240fb81f903c251346de8de91bfe381c6c98df91c3601a423495c6963324542e285bb050213d433783cf078a128c77386b502e21a640a4832d069d2456037807300ea2454140cd4d05021e9c6f249158b76171469a84fc8007000c108820f1b7a1ec603881d48f4f011c72345538cde524a001c003008a01246c98df90b6617042a68e070a66079458d40038006154c36a821104261ec22a9c21104261944329802a800701d400188690aa64572140cde90512382a001c5531af635c458c8553036216ec2e080a5013e0a0409b87a71a92126c2bb8d651b32000c14289151ce91e9e2e282110b76084c12987a69ae32c642a98d7b014a345c1298d709af717142dd93129a9356c46a44d71894256d46a4ce791c7238fa58cc5530b8a16ec33d8e4704d60b7498981708aa735c40a2814902e2024c0398b190cf609b41bf855296334cbc6a6866f0c8e1ad22a9cd71028a05240b8807500e604fc25485b30b8219ec054826d0aa605c402c81b10b7617042bb8d990496381c1b08b191af63a946d48d49015a515258ccd93163237e26b8c4a9036216ec2d985c1014e027c23284a30932016403780730aee35942a68d991b2e19ec723826b05ba35c47588db11d8e2c6476b4d7184961a341468d711a7a39d473793ed1b39365e2e085b30a9a16ec0d885771b2e38a47158b191c5e0a2476b4e2b9d8e0a247154e299c520a247584d979b620a246cb4e4785aa55326ccc5c10b6615342dd81b10aee39447258e471b322c662af853303ca2c629d4c67f293d4ca643384fca5af0f3c1de820d0426038c073804d05c54abe23684509dcf05149e94e6b861a01e44668e6a9dab527c1368e7d86fe153a739c5f3047139ae2e285bb281613ca731c5dd07d21da2727ce870516398a716d25d0829384e73c84791cdd37be242848d1d593756056869100ce4f026b5c813082135366f78e0b051a37a269bcd371c7e0a5c72a4d3785160a3c73c4d35803a007c34c8e4e93b319bc433400d801a060a4ebc66f0d6925d639a857491db05c46f78d35023e04a46b5806f19f91ec63218645005512a633c8049093e11120b8c17111da011c25487b11bdd23b62548def051a29cc2a28de88d0b25d46fc44a99c160a040b886850b8a0f3c2dd83c50cde128c35a86990d3e1a741928e7d09f90a06476828109511ec61498de48f4f00ac21284f4895335340b888ed04a637bc108821309523b5473584250056011c14990a4895305c447682530b8a08442dd82130952011c3d344a99bde05c44768d4d0952094c68b83cf077a0f141708e6b255e0ca469b89d702121ec24ebceb1052638a23d3c02b084a13ca254c2b30f4e27641298d1713ae12a423e8d53057638c2254c2531a2e275c10882130952384c212802b005a34dc09682bb098e50fc7184d37ab5a34da6a6d39711d927666a682bb2149275e4eb8d4492f705e4ab648ed82e237bc34288ed13b239acad8866f12f631d624d86b493b331d44ec8dd49c2717142dd85b30b82352415d8e2c9bab13c46ff4d178422084c2118049005531d66f783cf077a23b417086850b8a16ecad893c909f1276622588ed1bde39acad886850d7e0ef41e788ed05c256ba4ebc2bb1c5123b670181711bde34d4109821104a2011c01592d71bf216cc2e084c71bd20a347058df3293a15347038d930a6627c23d3c0472b7112a62258e6a82e31a146f78ee711da345c0b8866f27b239aa21ad40d1ba905c6108820d0426083c6a98d1d1daa3b1c0178e7308e6107403093a918ea0aec718825125ae12a47588b6f13ae2764060802b00a236c40b887a7011e07840f18e1282e34aac3c68171086931d66a98d1d1daa3b1c73993a900c211cc0178211041a084c1488e3104a24b5c2548eb116de302c4ec802b00a209846d88c7502ea05fc047932908694ea61088213098e3ac496b8d569a7319bc9ec4d17a552345a691c7490af1345e69c8d0311da345c67793a90d3a1a142128def079e08441e285b30b82084cad98d0b04a24b5ca4e8d0f19ee153468c84c70a66393c1928d2305ee312a727c66f0796170435f86590e9e1d243824d39a75223b46f782110b6617041098e73051656cc69c8e4f1c86)))) (q (q (ReplayFast.packedGroup 6 0x37463f982c69b9b0fb49234dc98bfa13e26e1c4550af536fe1a184108fbf100c3ef4dbd9a2e54923c6c48d0f1908c624182308173083405c4db987ba568a6dac3df2a71208624088209b6319f42204d1d8bc634725fbc5e917ed36b6343943c9b530cecae0406180c24aba4bdc3e312f5369629295729b431474ab546f9823e1be26cec5f329c936661f694fe9b1b0f84a714d8b8ce65252229c06b08a5361e04094029b0300fca38451b8842146a152c24d05491e4e12687929013107c40444b5883e12d26a9c3e51aa534de2f98d369a571004695493387d224ca48ac60312291ade03a86b69aff0104a4c4d7b8baa54a26bbc69d274535d62419398962300fc5884d7187ce54f26b6c3ef298535a62f194dc90cb01ac4324d658d220be435c86e690c7083c4314d618c0a349a6aec05528c5356e250943a916f020445b426f80aa09ba6abc40724b6232c2f98d37046e1c840d885789aa7176cad34d4f8bf618826a6c5db082a4a1cad34d49a5aa4fdc1704d45a48e08ac05992b49a83067c1164d3d8be622f4464925b1196206c11c955505f24c0a69bc4070ee534d61f485dd0f9e497c10d94f924d934ce2ea817707d2086a695c5ef29ad1efe2ed87be9a4f102408b82449a4717ac3084d1d83421c742a74d1987de544a68bc0dd2a9d344e0d986169a1f17a42e886109a1735446a785c69a074bdc11b4d0187da08a2006c0ad006e003267ec5f1036a08da67dc107029933de2c4861499e71814083926299df1844608d2eb0ee52fde2c0927e94e7181c206877e94931c74a8a4a058b3e184a4bfc325065202cca75495b87d653841c449338bba087248ac6ef0e661df2476c7350ea920d63c285f910531cd43be47ef8dd219623dfc0c904391eb62828c988f531ccc9d3439f881a50b21cec39f07560e723c6c661253e4e6235bc4991dcd1a5624d943a8d0b010433684388c6701c40ae81f303b5154e6fc8e0708d237fa140c01f266908c60f492cc81c3038451b8177149103860bf8179146500be2489404805b383c01680e11ae234dc118820702e202040708d710462081c0b88d3700f200ba118c2311cf20a547124231852e355a017cd710b8a16ec27e86bf01c20f2c2e08d370d4a08c4a098281052e0a447638d811ba238c420e8061024619ec10381711aa6007c007802f015a4cb4136837f070236c438281e302b24fa417680f70f661ed43c6882f0f5218cc957808f1d6210d623292d4850303847098dc31cde39e460882950d163894228867b040e20d40b888ed1a7a1eb4007802f011e2fdc0f18d9c84633a5414b8e6681c319bc9ec80e1040e05c40018cfd050208c403c80812b890a063a4828086970e840ec42818502000c67e869f04621d44727428181c2081c0b8800319fa0a043a88d351c9e0f3c1e28079065209f2140c66f01c2081c0b8800f04da007c0018cfd04a20f3c1e283cb0b8208c403c827d06521afc32c87150e0908c6721828b1ccd084e22c84a6840f013414040e181c2000c1188d0a81c3038471295bd0ea238ea070c2911cce1d44743402d9c1e00b407082071b3237941438de8840f17142dd8685122a1efc10385530425081e3df834b040d084e1a587bf1d9a000c48a82131dba171434285b30b7617046c3846501c21a54a0b86b703ce10d23dfc69f0f570c3c13e46b780b6356c77d811d29024e4a34ac69f1c8e003c2a2434b8b761b8448a86850b8a0d2c2a9c49709f10d2e34285528427083410982d90696051c253804f01d1154e2e285bb0dc213f21a5c20d1a91081e3a48e9a81c3038434f86850b8a16ec954827d061e13f2070c00301c2342c67d8d030e920e5469540e1800603841038d4d00a2391a103c74903ea16ec2e0820f2576076403f857481c3000c07082071a9a08c63a88d2e840f015472340e18006343c070874f1a15038607080031a3233dc01f841b1a06092c3378d270cd215f440f88251156081c3a48d2b0d2a1bec9e8887906d21adc6b28d00840f000c1de83cb1a9a0e2c16a94b481c3000c68c846508d2154c689402d9c1e000c108820f01c2096433d8e4705aa0144007802d04d20d8410382311d52347468c8cf70cc21204a388533104a1f0496493cd19f607540ef81e1259d08c6705828f1bd1081e70780e10cf60b541348361069656a4723805500a21544016800f009a096419780030b7617046a08685257e15e43df87ab040e36046bf8d691b1635dc6f7823127311eae6e88dc91b1a37346ed8dd70cc252a429986fb27891e664558710840f016c1038ed71d5a353c6d68edf1bde04740f193a12b7d081e10385611dda3af46dc8661295208c695693cc840f081c106820f0f320934127897f1266256c1f282310fdd1e663cc8db90f5635823ccc05b0aa2083c3cc8db11b6a36946998def273214c420d80ad10522f440dc879a8f331eac6a98d5d1a8a37bc9cc86fb0f311eae0f3805b023a02b4a2a8eb11d7237bc9e587ab011d1efe2dd85c10af200b47548d1919ee33bc67d8cf31a56106c9e6853302b202b403185610f7e28143c440e181c235c2342ce6b00f2348a070c00314e6345c342800f00f235b46ba811b023a03846a94d75800629cc6a08d7b1a2e3b5c34280811d8e157c23b8e310066079c02e93c68d0b000c5398d411af6345c71880331dae079c02e85bb0b82) (q (ReplayFast.packedGroup 6 0xfac499927902da02f401b80bf05d209641308e7905320a7404f8313049601648978dad144e222a3f3c0a708ca38841598361081249ec73c8375216240c4335803d04be1f9c9698b1121f20124a2d8869047956ee43a950d8eda1e1ca8652af82d64aba567c1b70e520e7243acced159e4acc20c881124b621d2adcc0871e5121d61fa8874959f046c1a7951306c216ecadc80a7252a2b3aadcc3db02360d3c867841910261f3ca8983610b7649e40538f2703d22c92adac35902ba0e1aad9c34f218d56c61ee87668b4f169c3b955af8e4234daad6c3c106b24d5c93155a98362370a17ec2fd0ee1569e0e681feab4717f445b55738e3a066c1c64ddb87d6376c1c3556d8de24ba2975c1c726ad0abe15792ea8d9312dc37486c8aa9b1154253553da7ce1efaa9cd3d724ce1aa419255298e424f5a43ec40d0c0e21f2a92c3c305d154561ed87beaa270e846f4550d823638a2a7fc5ad0aed53e6027854ca66b01bc03b81fc9bd34cd46f454eb9c7e2352a72c45509ed538e954857aa9c3073c22e857aa9bb496411b54d78f9e0d046b554c384ae4b3a99ad3350eda52d63c390e8a9530fec94452c5aaaa4b14739549f839a358299acced06864cd2a4cd29912654cd61fa9334a92b497c3e785dd12661da405e86cb251d4cd61ee84171022496c99a949510eb1bd443a5495a66a392e37a8e4aa4e7497c3e783eb0bba34d44998769079249ca99ad33527421e1c08d834f2365521e2e49274a9031d8415583d2a8e30fac131871b07113a6e2f98e9aa80f072ca0353d380de028a939c0bd0d9649ca99ad3a102360d843b685bb069e144c9e99334a8c74f9c93c546184c61c6c1c6535782264d5aa2ad399082150fe28e936ca87717743b442fd87620bf41cc542d880608e2a0bd25f0ed121fe150887f19494f8608a93e0a80708441ac927aa79b17741f493cd04354cbe359871b0ead0446088932ea7ef09840cb838c9ff33fe4aac9170a7e309641c353ed81e2100c71953d3aab254329e8c27321694f3694c926ca27f44fc3f987d2a797098499c53c5a69a003c9a453c18e0e1d9a9dfc5e50b8d4a9e95386d2a74f062c0ce802aa733497411952ada4ba08e256dc3f707f22e822ddc5bb255a33b49cc8adaa747076c26b4adba7461ccc9d0834f274d21f643e807915b54e9e13e9334a74739ac9d08c6117be0fdc98180f11022496c1198239036217c46e18ce6a7430cec6305399a55a16ec630833b069e542c99acc611c4b09cc8b845bb99da324c95685bb1c4a2c7e1a890c695bf2c7c0e18adea65f042c015532d830e00aa989c4d72506076a985c35b0e094bde028826a8f971f2c40c4e23944a28a432c4de99c4a33647118c2492ff1c1c38e876724da17545c145bb8dea102c1ee875d0b761b2c2e292f70c82190c322867704c60e340b5860312fe2dec3b488c72496086c5c6497f87d60e241fa8359071a37a42d782a707d6067411582d912fd4bde37a85bb25621714365840b07ba1d7436a864f0d82180c9eb873f07ea37a45bd8769118e492c66c87bf17192dee2ec85dd16f537a636583dd041a37a493d83590a52171c2e487691192206c6df4e4b881639ac15381171ac2503c1964de987d606842f1822d05ba0e322ddc6f5054e0fac1ee83430b76190c322826305d21c6c1c4838d06b237a41fa84171022496c43acbdf0b8a37cc67345c58e6a4fc22ddc6f507d64ac472585c1079616cc2dd85c510ea4ba439f8a29071209443d44e4b8eba102c1f592911452392c15392eb896e1b22967c359005537a6025840b0c0e37a499c92629bd3012c06b8de8a59b0f741fa84151022204c92d925f0ed216742ee8eeca55f1c1c1c747a18f422062956cced0262324a933c3251d9a0ca277dc04f095d3b1e9238ec704553bb6567930516693b7e19d834117d53b7602694749daf01ec2554ecd80f21512763c04b01c93af6115924700964d2275cd28708313ac61a08e229d5b4c2c7d690cd02423faa754c12b1f593a96169838e9d3703c411c4e959bb60e3a748c3d325220aac32c4e8b9c5a4c12743d25d082139e61f58373290d38ae02792d8999b00840ed4131826232d25e5c27322fd1d9603992da826304c436583dd06861064409925f0ed217642ee8b7b07ba0e841a184191026497c71587471022496c36587690baa17642ce87650e0e2c946669305034234742a88bcb0b6a19e420687830dd21b52715c3431c5539d61d883029cdf0d3486c4e2786a24362712c341184904c60988e271c5e0d0c20c88110fea496c1a88c2518c20fd415082731c4a43641818bdf0e8e1b84735c607081a1e0a733c1a10459389e1d08b2482630e84717834f164a0d0c20c88170fd21eec408925b18c2021c1fa82731c4a0a645ef82590c0e103417280bd1c4e04c272ac6f10cb139461b982e89c9f0cec9814d458bc63512725c7a927ad0b1e36882c69c870fd49444e3f9036105271dd26d1c7305ac38385509c6717c411c4e3187f208e2717d3d70e8e4ac2715d2b11c530d3c86c4e2781da498a712c0f1036608ca711c3dd260221fc46483ad24cd384e3f9913e9c170d0c20c4dff809a51826b4c3ed1ad137ce0e185f1046d37be0cd85509bd3218c0154de59aba09ac02384ae9bb70f24174437786ee0ba2384c709104d375e17282e9054e0d3a163c0cb058d) (ReplayFast.packedGroup 6 0x3092b51ceb91b19567e1aa83f5053a567c1cc566386aa070c1cb5279acc649e2b50c73527095a7e36582e4ad3b0ff41aa87d4ad374a5c40956998e0614941af4b35880e2cd29ffc5ab27fd58f61fd963c8e0b126405045278a4e1c12b4bcfaf21be04b486355a186aa5682b4ad6890ee95a4e010801301c54b1692d88cb25895a4638785d502f20dbab47c51309e91dde2f78776ad1b1b2c383876aaa7b0f6ca9e568b88aa12b2b3dd27924da05acb3d4b8382f22e0a94cd661253235eab44c3e929d55a1eb028d8cad0b010c07156838c7a1bdab40c1b7268559c6b388810acff1ca4937567d8572201a674c5f119d10d8e34e865885870d8c161567b8e0e4982b14c27101da0c8a18cd6290fa102de18c80b6856b0ad4403534388021ca49a18d2a8edf1b84390876eacf30fe420b567785c259d633d966eace719d41365671a4b62c7ab37c04704d959b611b85610ee559ae33a82e4acd31c1c3aa56678bfa4e12766c69f1d995996acf8410acc70da4936566187c2175c0bf821aaa6b17740bf9534acbf204c14e529787d217743e7925f252d4b1620392c49be70ffc6f9529792664a5c3b4565d8d361cf2b2dc7cf043559661b49036a8d70154a35436b8fa21fe41b55511838617c41cd9511046d595e009801b013d595638c8658a92f17741f49497126551fe17382e3009a51faafad5f521c5594e21484230a955946026804b070d593e0928f26ac3358644084e558dd63952a11d4a728460392b26c4fd08aa144ab25c6c109f9590e00781a6ac230e2c0288388a94f006400780e49ce717cc2038236963f101c73948558fae2152407d625008e0e1a098c193294e553a02cc11b163e04c402c811b06a25842268c4d1101e4c0259ac41524ba2cd258fc0590236590c58f5611ac865842b24c6d119b153c638394f0ac8f19d4338838cac8b1154445c5fd1115590e1a1833f18092f660db81b317b1590637080ed064d555eaab8326ac7f01f4193563da9d61dd2b1dc4b7269558e6a888396ac4b0e1cb12826aac6f19ec36b47778e521ddab1ac6ed0de61962b19cf0d2c6301f419155f3817a55421c9c4010be634dc1c982369e47012c026838c9e1b57cc19442b19e663c941448f22816f02dc1584f039e063c3408e81251f8d58beb0784f6ac5b14942e3562b87b2105ab14c7c903d953ee27c84f7096e53eab13c5ef0e5234ac2c28517036e549ab0ec71d0bc65872a53d625294e0e1a43fcedf10fe30fab12c3870cfe0e2ab11c63f21a521fe43f8c04ac431c842bf55ad8c0a56b2b0fc3ed033a0e340268224ac1f01fc0ed4edf9dbe583c61f55f7abee09e2681c5f10b0a340ab0ec1a124c10ed63f083b4ac370a846b85619919634da13cc3fb082d09de13c82772a5d585e03b81d485fb0ff446587fd05fa201ab0ac18f0715584e1a696118f0e43629add27724d935c61f38d7126b60b1ab07c3351849525e3eb9496ac1b16fc2d8854cac171f34202925b1d35582679490b5051e438ab03c1b103d9572634c95c8ac0b4a1c20a56038a264452b00c7b9026957e62eb95f8abff4d340079338a2970d0c65a4f3b839650a2426cf3b229621347af513781da04ca79dcf3b051e0a5489b55fd9122221aafdc5d707b657e60bb821aabef497474d55f5851242d2af9c6f30a8a0c8a1bcc3c906f20b8aaebc343067230fa7a3c3eb06e6575a79dcf3b05123d1aa86c3eb04c25432af8c6a50ded08660648218abdf16dcaf6c0d7017557ae1f487beabd30a5c1459186abcf4d5ca1455e587d249e2af1c5230e621c5498547918f261e42af0c2732189340e28b8d0280b3016465a55df8dea0cb2aeec0eb0e8e39aaa6ec4070be65374aaa4d61880e3582a4ac3e92929576e21691f8abb3079478b55d7859e0f4aaeac4d700ee498aae9c3eb033a037c11255d1813e3fec0228224ab9f22f4ae6c8cb1a553fee021809e9f434d5c11e4f0d9e1a3e840958ffaab9716ac2d784fc9e073c3478181211eb5572634d8782a61b4c349a682e6ab8f11542fe84f2ab8b1f3c4994f55808602823f3c7e71ea957064678d2aab7f004408c55bd8a6a00323f7c603122a1fbc3c055bb8be2101c69581c329b91f1e1f487c724f156e60b58200a5d7181426b92eb24c549ce1f49272aa2720041ce550d80860b826b0c2a706464a6c07686e11ac239ca4adc26312b5496619493f5064537a603985449ac34964aaa45bb8e421b843b840598b7637a43b687872a1a0164a898d60a4f714d43b34d6187f60f7420a881324be2044465925b164a34ac59a8ce717be38842048a29144a0a9c10683eb24f60dcc66c85d90ed21b2c17480d701be56646b04e2f8a62477a2ddd5b90236544c1b085bb2a1a029c59280871c5e1e1c79c55b9aa26046c1b085bb014e56e4592550dab764e84a8655bba742046ca8983610b76029c1a79295164907c62c881f0a5a7102493d527f8b0a49fa966c1b307353bb644b888c9ccf178c7334869aa1621a259ac5f3260925fe2ec84c90ed1222e9fc857690eb4fa4a0592db00fa15ea434d40b2ab213da3f3cf4505123e5a02cc34300b10a761fa841480b3544c43a876d0f0e387cadd90d921d2106440b87e91026497c3e7881124b6046c1ee897f22662c940438f390fce4b3402c8b350be63bb202cc6cb21b2046c0438f39014e119487482a71c42))) (q (ReplayFast.packedGroup 6 0x5dde1fc8cfcaeeb0cdc98152579a6a24cc1e49256aee70fe498e5771a60229b2a16c0f128593c1e7818123023e049c783576f8b72170c27c576d8bfa15da77fc12f025a3bfab74c5b52dd15dae03f8462ae135c2430957698d56196296bc5ed0f9a1f3c92d886d0472049c3094fad9f5a4b5c78581291f3d5cf66e4846294775cf451d5337a81e15d27f5cfeb266e3c2c0978ff0a70f36b49c380609d2b3a5422157678ed2497c1fd8d6aaecb17ac97e576387b64bf2bb0c63d08c55d7e2de85af0a9d5d76b7188d298233044309575b86760d045f75759993e1634657575787820edc1c45755832608129dcd3b909f95d4e8e7828f22e95d462cf8418ae9f008400980e4ae9b132c7d9574584a25d129e5c3eb05c64f2c1735701ae0239a2b0ac5b90b8613ca0d1c3eb2c2a0e241c68257034656b2b0ac3eb02260434128826126ae530cb0a4b6f8a0a141c5b74e6787da399ab97c08903dd1c5e1ad8716adcb12148fc438587d60b4c1c24a3badca28ea1c2c38504495c0668682971d2d3d36b978f4c9ed33da4b80574b8bd6184aba4c3eb04c24fdc1bc8386ae8f0f6c10e574584aa0b8aba1c04f01c55d062e685cb19415cfe1ee8278ae7b164c2c68a3eae77163c65c5739956a140455657379472163c54d57359e4e434414790b2a8f31494a3c4b3bae6a2cf419d8b3aae6b0d0419a8b4aae67354c3eb88c926013f6615e82bb1fb15cc696a844125e619f41c64a6f94de2a62b97c28b052e466a7a6cf4d051a3e3ab96d0cf217a0a3488b572b87f65462b94ca79150e0ccc55057278ba217342e58b76ae4b17ac1fd83dd25f53a5602a8e949e0b3c147ab812d1ec90de61f583789a9b0f946a65703946a163c5304cef8bd633baaf4c3ed033a013c1124ea9ae063aa27b4d5e91ed20a347a44f69abd23da2b91c3a104095c861ee95b6846b17b43d18234ae3f111400a8658ae3b19eca58547986b251e2323c63d0c8d5be61bf96f8ac9f038cb2753379fd6048c0938f2e94f730e45a587bf14f51c5e38b9336abeb57d484f571b9aba15341c2854a823300440078118ae33180c735840d27aa135a748c3eb1d215c5e0218150a65b012c9965715a41e489423c8f869c5719e47155711808a4cb405252d78246047c7804171a5ae05c2b27d64f2e1e5c447d9571383865612b88c11d1e5d5c3e09081251e015c3603a970b808e028ab84c7d9046d593e7f88f9f02563c2a7f5cfeb2c9e4332ac2c5ed2b0a08dab83c04727a55c160fe837f040545568aa970505120a547a457059e7a0a3c89c5155a2aa461c1438f68a2cf065c0c393569e7f459c79f8289052a3d3279fcf3f051e44ea8b3d1671f1e0a1c8cd4e9587d6013c0298e94ae075c0c7d981291e5d5c0e096812f1e013aa68668ea91e4d5c068b88f57051e46b2324c4630c9214a2b7fc3592dfd15b62b684e8adff061c0b456fd8d8e0e3ab7dc1cd0aed29be53f833314dd5b9e28e934b09b215da5f3d6e717cd5be696a83810aa15bde1f6820d259f4a4496783d2adc721043095277a4ee10625f3d6e317ce0cfc53d56e786865b9ab7ac3dd082954661ee951897375bd41a18b9aadeb295c19b8a5a97370ce45cd56f3a4be4c025c8d6f317220cec52a56f386660d0452b4fc99f920b048a456f18bda0fe4b77c6130fb208e2b76ce2d047153de1fe94f6add716b40b455878bda0fe4ac356e98b7a13f2b73c337067a29a2b72c58f1549123e2c980890a0e123a666c01919995b8e19c833114d95b862f18d6cadbf041cac956558036003c0d642fb8806082c17d47138e265952b6ecd53250e58aa5f0c3fb07f22f82b6dc10711715b6619882a106055a7e0cc8204a8770fa43e7925f126650ec05e969e85f7496c3fe880704660bec1cb5579a5261da28a5c677213b55e436a487b90f6046c8a5909d081638a2b6bc3552d4d427643d811b2562180c1a7909d0efd5aa61ff96a89b43178c6d056cd8bc608aaadfc06f2b7e02825ecd6cd2c2d2b7e5ec8adeadab037cb69c19104495b46206832b03b54276b68914b00b21d241d190cf21a2078484e96d321660a3c79381f9008e407c13688210d024322b69c87b25624fa284ed0d1262e42749f982951e4d5b468a590c69f5b3eb4793811d1fd55b3e023809ead9b008400d8118990f05dc64356cb89e2139425256c98cfa1c7a001c00305d11c06380835eaa230d541ff9510a99f0f842eb94cead8f4b6c3b2807d03f55b162d6937486df0894387816b06dd5b0e9298d2aad830f746bd96bfa4ee22faa77c71d29dd5aee0e19342abef073c037820290f733b402c8c932d7657dc176914b196a288c5138bdf07f60f5c20b88111026232c92f8d372aaa1a3c66c85d90ed21d9c36786cd0e1621eaafbd5f719695af60d8872101da1b84ac483649a83178c1f780df1a815aee08d914b21b25ae6959834e8eef10043bb4e9b880a3a6a5c1c17517055ade12d8c249f5f3ebc9b1909ead6b17f46ab45a787ae0f645fc42fd9196169c17e55f7a7420fec02c8c9318c22f7c1eb95f6ad670f743b456b1898a32ea291c7310a4615d2b57c5e326950bbe17783969e774d5c79d802aad5b10b429c56ab8a0604d229ec1790a795aa63ee880125995a9e15083df0fd54b361aa92ccac9b0f8c3b543658bfa59346e442c58fe21fac1b282c4ad4b18fc8959649ac92) (q (ReplayFast.packedGroup 6 0xf4421a81410cea219c1e392e50d3e0c942548df12e7a0a2c6f544a98cea10ac25486750896170c2dc84a32966219c407970709f910d62dc844b0cea219c21a480f87a20efc40744a98952346c69687451a61346e6948d110cea112c0ab87610ebe16e42d885bf04a21c842a58d1b0aea14c42ae8cbf140e1ac432c44a98e9e3432215c7610da9055e0ab842b1c0233fc23b8e0882af10ac02381572ce651ac25497c51d91203e0a2814905cd12a6215815728d6011cb3984a908d63832254d7c51d65055e0ab842b08ca16c42df97c52f96111c0548e7c82af055c70644358b8613f20abc15700de10ac23285c30b7219d49944157885611940ab84230c86192cbe286b51db23b242348eb282af119402380a307a2170c0ab8ec31dce04fc05d4157808e119405281e1014610ac1e883bf078e0f342df82510056055c7698ec31dce04fc21a83612e2205a40fb880f1e1a0b9cb6384a91d265f6c7268d4b1afa3a9c6d5824b00ca106c299800cafb711a47464ec388ca011c052842b0b6216fc761946b1492111a769c42b08ca052496a8ec3afb63b0c76284671da53b0e23d84691d855f6e7538eab08de3aba21ac3d1077e099c136867b05cd10ae21584351bf55f2672b828b1cf51e6644986fb0f3110ae21597db08fa120424284651a360944bb4970d1da6052473b828d1ca510aebed8481090a10ac23297c92fba01d468d57ddafba011c68d57dd8c7a138c33d846319fe1ade21283d10b860efc128970d0d6e02940a480bb05ce00aca3c8266afb75f647064db384960d8405281e108360f442e1813f028a360c6aa80bb00ca00acb8881571b6600342998ed8afb3094433a8362aed31d843af84252ed15f5e2ae844cafab173cbcd48278d9a001441354a180a25282be9c46b16214e7e3308485273d0d8e3b0875f084a0d8abe8c04d05a604e49a457cf899610dab1bc76105aa58dabe6ced908f2346abe4d7c91d5e11f476957cb9d2611d474757c98902121c75557c78e6e15d2be2d7c508d611d475757c59d8a120475357c18cca14c42628432af7f198432f8eba9f7f0af47df570b80e65c2abdcc67d2f41114623384c50cce11440008436af4b29dc19e8a9ead630dfc9b1509b85620a54147909aa8df22dca31c4d9269550ce1fc83d706aa104417d8810a79f348c998c59f053949460bb83192bf147be1fc85ed25f919ae40988190f9e497c42081af835e49b201ec03d0cd6097a317d45d0abe18bc2cc8711114e21622aac071008a15528f4c1a123cf1a6c35a51e383c2029a76ec2d31db91a5e34b9330a3bf1d143a490e8912b132c01d8895279d46c684f90b5050e3ca2020c04104bd456e8d885312349456620684d69f9f45648a8853122a53dbe1ee94629c5f4f9c92248258b02343a3b1c3fb0bde4944b9f425d8f9e57920d0c25d0e8a1d2435986750ce647a48ef81a1104a38bc656957328de1d8a717d1df085a329a0d0c7450e821d2433986b323d232740d08e2f198520963a287410e9219cc8f488251c5f38bc8f748258e921d14339866f23d206848ef91ed08f611a42418fcf199d0686339825d28de1d043a48675071a0684ab987450d6647a48ef83dd071a05ac3b18b75053a4a1caf2476388d2120c8f194331edd097633986b304ba31ec3a287490cde47a48ef847b08d2120c8f68fcf190509763a287410e921acc33a866f0ce6479c64e825d2f7e330a12ed1ef0a5647a48ef91ed0ec65ac48ad825d0afa209496497a50e425ee42ca975d8bd65d74a9657a58aa205acbd285890bd22c4c0ca8b752b164912bd2d7a5198d479e8f397c0af87052405151e78e8a1d043a4866f0d6619d433991e90aa2477c8f6915b2d6211a42418fcf04b6479c8f18f6f0d6e01d40228c150146052417257c18e8a1d043a486732f7e333c8f491df0e9219bc3a2847b08d2120c8f68fcf89963dbc8f391e30d6e3f3abdfc70f23dd5adeb5b8c929edb3d8c2988f6caf7b177c2a557bb82d61542b58c47b2d615ee6664873519895ede60d86d1199d5ed655986d114ed5ece2da861caf635ec4555850115655ec6283850519755ebeb2a955caf5b2c5457680cf15a1455e7b59157050e4622bd5cb1b164a163458957a9880230462f58c10af4f303c5fa9299167d590e00d9642af4b177c2a585b50c415e8e0d983ff2b095e862ef92609ca30fac1e48e50ab4b0044007809b2d3d4f6ead286d50ec24f6a9ced5e5273a08dabcfcd8d273a33f2b40c3552d015e76285930eace359c420c579b8bd60f741fd97998c2638fe71f8876af2f167c30a55319af61c3ca98579587c2086ab9ec07925c508ee203823aab375cf427b42198bb60862ab5c5e32ad538ce1ff8e3296f7173c5bd452787c2566a1aec35d0a4d0abe37682ae805b0f3c01686cb077a0b9a3f6c3fd0fd9560e2f99582aa0b0fbca8253df80ee4f7a582d7951936163c58257958b261634584578387b65e0a8cbc293050a465abc9c10702a5256e338895a9a7b0fdc69e52ed8bd64bb430854af8e3a594ca378181295e1542bc8cf7508fa3e3abc7c47b1e555e361f2821caf1752a4980578987ba4d82bc3c19704c20e1aa0bc3dd282d55ce1d09572af0b006400780e8af07581410e5479830e51e2bc0d18105163d8abbfc5eb0bda17a45ee577d8b9e1842bbdc67d25b15de62f585ed14cd) (ReplayFast.packedGroup 6 0xc521c0c49902925c3218ac3d1078e0c546f8828d1bd50c56963940a85034a9c0a0400187021654000844b0ec2170c3af85b90eba09443c588270cea1a641408659002e51d4136842b0dee13d4084831f062a045c42c8e7f1cb20a2c6908e990742027a42cc3c70eba13145018d6112a9209e2ca8859098a131c4138ee5040e3552413cd310f16165442c84c7104d34c62ca8859098a131c0ab96371dca35646ff97d10cfe36146cf857c90b300042258157094a32ea413c0010896170c2dc84f50002112c18f878d009a21647208297104e341242cc04d0002112c147828d1a12209e037813700d11e3669f828d1a751d066c18d73051a35ba2cac7610b2a3acc33a87410daa3ad23a0c7410f17112c00096148e831d0436585951d6619d40008eab0ec21d7c12886990cb21e2c6a384c913fd1e2e2ca8eb30cea09443af87610d32196400b826d04d60c7c724828107a216c46ff8e6d0516344409b96cf24ea4f2a3a0c0010896170c9a8459582ae1a2c2ca8d790afa20cc44487411cda58dca1e8eb48e83055c14b8e8d1a2202a4bdf86ae8b2b1a2c0ab85951cda0a5c1468e8d1a22392403780a9257e5efc75f86af11064c64226855d1d5d1656356800108961654688828f1c920c7cb0a4595808e01bc09e80688afb019c9f1445185a6050c9b44439877e16c41bf81f91afa06a40a1822a87030004702414180765f3a030c88511064aac98c8450800305043af8061000219fca51960d0e3e0e0474b40018282018475980011a3e38247758d75103e4c649d28eef1d2e1d1c77940618d160004704815700c2344414782971c9239b418796371d6e3ad46d6888326324e947f48ebf281e372a030c68b02823824225800109561d7c2be8061086b19fca5183812c1a1c7a030c1411c12000422584ab0d1615f4330815700c219ecb1b8669104e0a5c3c68e8280c338240a08001089612ac345857d083a055c03084351a520a5c74144358a621e346988747087234b2030ce090d16000421a8ef700c2348221ace090b7e16c42a581410002112c2558595086a055c3a045959c1216fc2d8854b0282112c2558157061e165469487418a62330a2cac68b02ae16549c38ef88b2b1a2c3c6457dae023434b1b8e990afa1e3474f457d82ae19fca518dff2c1a368c6a18533099632e2000c001294602a42ca857d1b45165600080a91d1915f60ab81411c1200040548e0d0d16207440f93190afa1cfc751457dafae3a82000c1411c1a38242df85b10a96011c0ab83d1078e1a2cbdf80011d7615f47f48dd90b2a373ca2d8e5f02920a34741459580023a7a2bec157105a4aac6c08db71d3e19a41bf8d7d0cf6203ca5c40019b8e00042be85950e8e1d04744828d1cc91d060ab868b1c123fa441692ab0b7e16c42a581491afa1d022cace0902ae1a2c7f48833111216fc22585b9036215dc3af875d0e7a1a84722828d1d3a39a46d696371d3115f66e385bf0b62152c6fa80471c12055c2be85951b8201b41468dc5029235f46c7878b10391656023807103ee516c28680a48afb372c724945b051a052473640019b8e38242df85b10a963b0c00085310a6a372c6d38e8d03ee5282000cdc71d8616e42258e090b7e15d42d8854b008e05040ab87571bba157465f87530002372c73e945a800315740ab859510b2215c95593190afa00049c945958b72112c2df857502ae16547604ddd9bba3984a2d828d02923a12760c04702ae32fc76085988b2b1d740388ddd0aba165497a87529d8716e42258e090b7e15d434585b10a96011c0a0815704a206c42af8ed30a6251745038ec30366006caf38bd09da73afc1ca8e489b8f382434585bf0b62152c0a0807327e6371c76185310a6a369c6f48e8d0c7a19a2761c55f0b72112c2df8575008e055ca2e8cbf1d833b043a94dc78b72112c70485bf0b62152cbdf93f30aea01cc023814102ae0f441e38dc71b9e37746e5855d0a6232fc3a987951d83078473e809e8f2b157495087949cfb1d7428887869b9f01cca2d813f02923c343b24dc7a7e605043ab4dbb861a1d926cfd7bf0d164e226bec04706fe07e4b2b81aa9acf055c35748279a5233e494f8b10886b10d469444398cc21bec357888525564e7c21c8433104e34826b1c8851b590c3e3b0875d061e57c268dc13f2e0d342e3b093ac8e833bf476097d31b7519a6028949a8c5f58dc70844a98292029a21ac28f1cbd05060a0850d028212a421a862f0b72112c2df87210aea19d43b0875f0b62094435886590502009400b9673295e19a47368e770aba281c29985311b3e528c74146698b72112c2df87210aea28742ae85651b9e0a2ca068e528c5f10d40a084a90cea055c3b0875f04a21ac432c8281002e59cc3178ebf0e923a32317c3611a161d043a4862f281e39a41458e448c5f3a7c7498dc70cd214c40f3862e9a171514742828b1cc101866ba881f2632018221ad637028212a433a87610ebe09443588659002e09acb3982d30896170c2dc85b10b7e23dc4ff8087124210d42ba8a1d1a36157476d8eaf0996342a68dcebf2252132c6b1443587420f343a287411b3224fc0648d66828312a433a844b02ae170c2dc8867028210d427e80ed069e045c3ae832f19922f0cb388c9c886b19d4433815707a20f1ca08832518922aac19c8e690ea239941458e888283))))) (q (q (q (ReplayFast.packedGroup 6 0x179c2148425104e15d42f5876e904f17a450e474189fe108c21284a70bba18443a08826908b28742c08a10904f27fc407c505143a23dc2c4809d12411d063a0880e90470fa43e7925f12fe24ca407c42926ea1dbe39a8a308e8313fc211876f14221d043c6c7cf24be38ecaf2476f8ede0fa43e7925f035d1dbe27f8741919e109c21493750ede571a384c4c7098a18ba35bc7cf24be579429b926c8c6b108c21485df0c6a1534383816b279918d621184292f7918bea4c8e628c5b14c429993cc8b87108c87c4595af02469227dc0431df5116e553847d253d1146344848127f910de0a28ffa886b221427d88a70da618d4388443380e64f0a215d0cf1e62048c7f941418cce050217bc2f7222e442423890fc879b0f34832856122090f362af855d20dd0c5618a90230a6240b218ac5350a6643d2186c54d2a1e153a17bc2f7221611d487d42f7890e11bc87f42818d7e5a0c36a4157a8d61c74223403b87d24a247314005892a4b52000c0010d8e37d4000868100aa16c42df8ed4800310ac954800108565f6400297c9051e37aa002c00508565f64000831502ae00ec75980350cce131421b8823108a142421597d900020c54092812b1b065f446aa403b800200ec1478e4880770c540028001098a0a3c72284350799001621597d9000200ec7728005051e3962002c03b08560a0477a8081119a0012140c00500760c5421582811cb2502c37084ff007d0a0601d842b2fb23b941478000807758dc002c00508565f6400082511cf639fc147867b2ed23902002c42b2fb2000414b8d0b1dc9000618a84ff0002094400286752fb23a9c6858ecb098a58543b0875f0d3227fc32c400580023804002803b0502384421287610ebe094433d96372ed219643518432850309441408eb50cf658dcbb4862f1cd90a060ab8687062a1984357888525562a9c1288e11040e19ecb1b97690f1900ee0028425062a055c3b083d10ebe0f1c2d885bf04a23b947598d1f040e19ecb1b8d552ed2196473d84c71cae1a8c0968ee9064a0bdc6228a7f08b6027476c8c4d15ea3a5c2c284350a96312a002c0050502383401d8dfa807f0c34bb7403b807600fc12897690cfe386201fc25100765da433f85bf0b62152c18a84c5199e14c4704403b862a131421281570ec21d7c2d885bf04a200ec21986a30cb219fc228803f1cbd1146346828d1d0639dc21cc7092f8110ce72d828d1d0100ee70a8315098a197401d8dea879b397c2d885bf007f152c4078e5280771a34128875f0ec2109435186590cfe0c540ab803b253e4c4201dc157007e00ec94f8157086614ac1e685311abe36dc2e181431af90f3674984391b5d0a060028425062a055c3b0875f04a2347c6928d110d46131432c867f1a520a0467883cd287a221444392ab108a2c4467c84511a0a0a3468482d326c60dfc68644518102233418f8d0919ea049c28443cd9a3e1a343448d051a5a020495f4281898a197455388232556224444286af0c5a1a343698d05057e02044668d08800b0c540ab80051a3e344434382811a120f346788709154d0f3618a86e109fe5f44bb74281862a001468884c50dc20f441e3832f0b2a31449548324800b0c542128157077e16c4128804700ea0a0432e8005079a131444a874108a221646a8867f0d6e357a3a0c32f0dc20f441e383292816314417c8740879b0cbc03a86e1084a0f441df83c70b620f342288329281618be1468e4888a304dc0599339013e00ac0c29246879b0cbc36583d1077e0b9c6a384c9057e3052002cdfb02ae0c5444b867f104e0a04343862f02ae0c5400286b70b7e16c42a584c50cba011c1e684fb25564ecc553881d0566357c6db826708a2050c21c8d9901cd1ade35b97c0800b0c5426286870cba055c770800508661c26955862e800b106c343865d0d72055c6d6888525561c240029440904f16c42df8e6d1d0613144138e76912f0a040238315084a055c3b0875f04a21964135885905a639b4262845719752166023826b0566197418a815710b2351c2648dad2bfa4eca42cc04704d60acc343865d062a055c26293b309f618be442943c8503011c18a86b902ae3acc33384c50c5e39ec42c826b1bfe0acc1408d5490b319fc77583151d6613142d885bf104e3b62317ceb30b6216fc76c862f0cfe3bac413c54b101f14c4667462f82ae0c5427f8cbb065e1b841e382512ed2379472b929b05ee314218ac315000218bc764880f0ea23b42407c0011d1d18bebec8e0d062b0c543178e048f1701c4a36462f800238042708e148b873a347498e9f103a528c6d143159c0a170c6fa842b0c5e1a1c18a86b90cba055c3c5888511064aac44b8df1086a21644138d111a5205045888cf1101e33e242cd3b52815209e21a92ab062a19740ab828f1c92397c0a08b111a76366c407c2d32d6110d63af84348f170c5432e8d668c5f0c5432e800102ae16c42df862f1d4e39c47628dad110a4aac0a0881d1a9636ac16994a326c65c6c767853108661b4460d46b7a556358a317c3811be1170e70283150d9610ac2e1804700ea1264b86813f101e1adcbb0826a8b8710ac14b828d255234122cac2ed05ee502c682442b8002380218ac001062a342c765431584a21094bec83151d663b9433d96372ed239ec72b828b1a3e011c03a84992e1a36cc13643158c5e) (q (ReplayFast.packedGroup 6 0x4142048329854e0d14194494f87ae1052490c4150b9a2812384c32f06511b7648589d5129e360c4e34655ab0e4d8417c92ec8c87180430c45538aa628a401286430f0e19522a9c5530c87190c2e146518bf21df2321c9e508521094321850d0c4d190e01286090e1235b432886430dba1e1c4904d2987b61d02486c5eb1a511ade35b890c9b07101c67e4d7d8fce0a1c14a91a0926324c485849dda83e27741498285230d35e696292c2912b0b0415d91cc901f199c44a43d187a2203a2e1c5c31451347e2ea851702f254c2518c291050a0a4c7a749ffa27245141458f3c93bb45c414491ac921b27742c7890c93ef3a1cbbb49f18da248ba4c4c5052229259e8b7828d22851866082861892c355e4aaa4955898e13147db4921931244aa488d0ed2e9a4432407c00105c5192e04e81528c1f0f9415f821c88531b8430786510c961bdc3848d1f2566170c5148425084e108c4b385eb12c2234c3f0884108521734308861309fe24842538109101e17f427a44298b8628a42f58425084610a44aa8407046e06c4bb689f719fa2444ab589f112db172c4b649678c1e28c24b0d55512cd248647b850513fd1dbe2f196528c1f170c0128a288053041445c40258ede00942068607104e00a400f93a28aff5ddc92e95b6804b209c3078921104e00a400f81d50afe258483080250ea21adc4f28425084614342524a1d87b64942307c8270052007c0ea860f0aff109421485ff0e6a15fa4cac5cf2f45183e49089610052007c0eb9070804b009430789ce804b13fc012460f904e259c49088f70bda173c30796f1143a55bc4ca4d758ba20f6c8f74d738b9e0f748f746558846195487c40258c06109400f8427004a4c842794d6fada24562307c5890c1e5dda6b3c33d2c55358e0bf8d429ac3103419547d9850e4292307c7d90c1d357e0db92509ab31c746f74d5584b60cf48a24d518e1e40b26a5c7872255351e0d990149a870c548144d3f9cc64a4caaa4d3b834a1542696c74f0aa12846206959094174374794847921c5281e2368f32935345348a0828b1e8526961f187bd8f7a35ea4a1c6012df524de04e8204926b4a1c10d49319e720a1c8624827904e273a474d11f21f214cc818484590da497c6bd4827912e209c2e184230852204c92f8709108a26a4ab58d7b1415211638488191082204c92f8827128610a42e795b10e0e4db442285e9140e35ec4d24845908a1842413c9430c5a170c2118827126e24d42e785e9112e204c40c925f108256c430887070b0237bc498489787ba0a72413c943074210a468e889714061c1c00b929d0c8609ac68b81930b9e277c41388e893bf0f7499848e988461844309831511d214144f8489786c2170c35b89df1a5a225a501c3dd0b9e390cad849b590360a724b6c5810c21250e3b783dd0c5a190c00b8423085234ec2e78a11128655ac50b829d1026206492f88412b6235ec38389b50742064c94e95a704d625b468b85ed140634a447e4d3b87ba18b42e186b7084610a44ef89372ad6282c14e881324be35ec4d488971a630e84696c09d2ea928462f583dd142134a6282861294230a7440888cb2a5a1c845084d258bd654b268fc6b713c934462728624932b259c0788994931327fc36889889a1b0f348344d0b85260a148cd48a18bea15da3dbd1c5228e0b047e2478d91421edc07b46b78f1a342c23a86b708ca192c32184230d6a43c2685c4230d6e109487546b78f1a11a424084250d6e43fa684c5fb19f317843104cf58b56491a678c787223d1e3632184650c961ad421190ef0f1a109487e4c4585763f6a57ac29322bd25860d981b712c12a9e2ff85c69423109421494508edf17fc3b74975a1de43f42368f30923317b41ff970891df4a7c0a048a78a8a4302384c62d127d186620492628b8718b42e185e1127d170e987850b13ca154e21284230b861c242a986188e131094700846b0d6e383230cc7090c32109435b82f68c33109c21486190c36171a384c5c30cab10948838469223d170e2e1842508461952316c62d084a108c35b870921d643c423a90ee8e1318b435b870908d21e3623591168e1318b421286b721fe120487e46b788ca192c32186b48cab43ac23790ee8c6b093412787ea8c5b279438488a70d6e18d432a8a0b253218b444b878d141608542128029002e108c253809d1232069c0bb90508f1b1adc32a863514164a6444b850d13c9195631a88a70e1219543c6862d14211e36884861b223d195645386550c5a382470385f72501195650886358c6a1adc32a476f884a10a44ba46b78d6e229c3b7886d0f9e497c49984cb1cc51dbe38485dd0ede184a35bc7090bba1adc30985e7154d1ade453842310da1adc3c689f0914f1c244f285c3114e143432a88ef13fd2a9e21284290c2617a42f589f712ea280a477c5dd11ee57ac06487d30f9e20fc43684cf0b4a184a42cc0c9298d14be29788388b8721642e184230c32186c6fd8df92501229e3848859884643b2384c70913c91f463e8884b0a751d061fd84148e131d0442c8655042a00a400b8635034e108c4ff8a1112421c2498a485989fe108c21284a7013a08543288643002e009436a80e313fe1c2442c46558ca2192c32186551c45225e4778059135121662118859110f1324879485988463ec23a0c76f0e8221b441189fe8edf) (ReplayFast.packedGroup 6 0x1d441584fb78e0e0074a32855113d90ac684d82b1217e0a1c8544fa38c4a1934322825304a242c48628289050e449ca338f389e9f0d044c248eb89be4ee2472c9cb11ca23cc4b194cd135a264419b96c111d52396b9088e504a2427c409925f0f9e204492d83dd21d21e144d68a2d1af649e47398a0d127606c40ca81fe91cb0f744728f4f13593e8622483909e9f204c92f8d7b11d753b450648e59026497c408925b11ba37cc4758f4f11b61784a69874d1af650fc4724f4fa4be1f3cb3088e50bbe59ea58cc5df0a3a2c649304f43a876597a79ec92f1cae284a79dc7851ac125761eb8f3b12ba2cd450f4f3b87ae15fc4b14f2587f20fec4b44d5f8b0a357a787c3fb1e0f3bd46bd4f038bbe187277fc905253223fa493c17702f2249a0f8c08903e13bf62fb850b0c393bee3f58d6a9df30f84b434ef78aea15dc39081b126813bd64648ef39036253a777c4950ae93bae2ff96a09dd30054013825704a20e241c3871d034d3b8608e8f3893db267438789ec8fb31f6485d4edb84a6094484f90b5050a431a76ccf031e0e3bfc78781291f453b5603b807f27f52aa602c8aa89da7006400780e286330c64af24e2d9c5a08da768cd5925aa55ca749c019001e3a4a767c19b2f413b2e2ed80c92f053b262ea880a9d8b0fdc19996dc9d870fe419d8e8728593b0620493809ccb1e142fc8e598e6a3964a9d86250b5a399275fc3f907b6233c46988d50f9e1f8440d821d163e047c20b4ebb85f23fda75cc1b50b12561275bc10728513ace204810504793abe2e683f90da239ea755c5050b9a47ba00bc409002d3a9e2f0953a9d47355c4084ea181e23a7e0d882329d3b222c27b81b11d2f1b84a6e4e938bf6371c07f823e9d235bcc4364e8f8b121842746c63f0da244aa744c6051d0b498caea8d449d0717a47064e818a4a07442bc47398e761ce432c4e7f8b12343a73ec5f70af615e427085ad0c3939ee1ee95169cef0f6c06394d72f191e762f585cb0f3a35ea738c4552ed939b615380d7021e5542734c3a103fd399627085748f1b1e34373493587b624d469447a18f9e497cb3d425d82d6097236fc54f0dbe152a09ac50301125cfc3d081349cc306c472fd25b0c2d396e28e93749cb317fc3be4e5787f639561eb85dd2d0d005e2fd9381002e135a729c50b0c4933e62fa8cf89c9b1f3c92f95e524fa1d9a677c3fb19dd340e2f095528ddf06d468142db8dde1ba432c42cf859e0b6c1e94e49813602540154e45a7f24dd2720c68b0cc211ac3574e3b8166012c00b4e37a4c6388e1db822a9c330d0475c957e9c2b0a9c94d83b705c5384635f86a30cb11bfe37f85410e3d15ae1fd85ef29b615aa092d1131fea049479b4e0d8b961842006d5e5001a24ca704c5f52811381693894ca8f571a943d54017802e4992700c0172b4937ee00b971e9beb005c7484df1802e530a0d1c017034537be00b91669bd7005cb4f4de7802e4b3a6f2c0172ded377600b932c9bb3005cb884dcf802e4e9a389c0170e25372e00b8f3a9b8f005ca034dc5802e579a6e0c0172c6936f600b8e549b6f005ca7d47ef802e1fba6d9c0171f4136be00b92ea9b5b005cad64dab802e4f826d3c01726ad044600b81109a8b005c6a247a9802e1ea268cc0171a31368e00b95988333005c0cc4d9f802e4ad26cac0172a41345600b8dbc9a0b005c9ef482b802e20aa32cc0170cb100ae00b802a905317fc4144cff8092125422249cf939e3cb42348f2a939f120c23b90ea938f1754a9849c38092110a2dccbfb0b371b44641403f807e37d2254c04500e205740ed937303550c3eaae81fe807f367c4e78df1138e0a24710875d007e1e1c30489c7061e270c2dc8deb1c120a5467f8073086612a40a48d9503c251942cd8dfa8b73341472985b92f9a4aa47624d0588ea12042468d050b724aa468a45b980e612a40a481f728ca16e4be24d059c9a3924682807500925f0a187c74d061d00fe6cf803f000237ac1448de685d704f41754d9f93863832501d6a710250c3e00086630cbe38da01fca03007e0c3c6f8403f940637c4b0a803f281536162ee97828b7316e42df93f30af222da501c9c3139e38324eac6450da9273e14989c78002379a4e1c7511c4126660a28f54927f011403881f3014124ae0b09283076e491a492c3f907b6174410e87cf25ae35aa47ec51d0a9523de727925d1d35209e1e483bb070d1dbe0d086b48d6f005c06c93828c5b0cf460a45e780264de22e1c5c30bce3f5c2628fd28bcf132426591f88b87489c7ed84c72405154e28684ae884f5cd42138f33051642fa213c297051a3c92212c33d0831005e41380168847159487e4025868258aa00fc4ff2dc5005e2e1862d127e23f43b784270bce009449283fb0bd61adc2a98425003e005c21185cf07ba027c25384ff25fa0d0c47b48fd8e0e23f2485c8112b6d23f650184268dbb56c446484299036225a213c5e70c5a242c49585890b1e00944e389c313aa58743b785eb13321c1c1f185cf0ece22f4463925b1082184c2148425084e13fc36e84f28bcf179c4e746dd8bfa181436e45e79b0a154c01288fd0b9e0d0cba885e69b37225c6c7c5052f2d36161fd85cf07ba38fc6914d838b9e5c922f3c429084a109c2f34a298ba2285e6918a058b3e34a22f3c6110c2a179c27f84f2924b24942c78a1693cb))) (q (ReplayFast.packedGroup 6 0x34461ff92cc945b095c6d64a298a3a39c2012c3f90049287e408894e940355cc6ae8d58930b38fc308493b876e33ca14cc985065e0a64ba283ef13960cbc49d8251140118be064862e9413102c1e94a0187b63d0a17ccb1f05f255524ffc5db2f0527ee1428293234127d64ff828505223d224eac3f913633a1c6f9412187b60fe42f68d75082e048495649a787b638ba4d1c5bd09ce15d24d0c3fb2ec9262e1f087be92fb1154722496fa61e0734ac984e30af5251e28289fa92470c0488748f9876e0954128829905d2050c35d48d7834e272a3e3c1f70af11e461ed85db04351aee129825105621d448d842998ca6275212ec5871a1d017632286570e3e24ec12e805d13420a6446d92450f9e0c66409889685330f6c1fa82992c0a491214cc247128e0fd41ed89bf082a14d43358a290bd226c450889a2848f0f6c1fc85ed015f19ac20a405d804e00540d6825126ca0174057902104a2427c1b4828524ee273a057c25304a244e4b2c918a80bb4a6446b85d107b60824129824704a21d441fa829d06aa00ec4df97831022204c40b88070cca1c2c3e7925f0fd20ae405786bb248a49e44be803702de3d0c19783192b3e568414c913d00ba1a24a97431984e609d43c8425d8c8a195c38f8027002a06b40d3893b04a609444d38a090e1e05fc81a903f20b60a24826875120ad069e49d88d9034e248c77483eb076e0c6412887c70656097447c898a84bb24ec18c81a71246236477483b707d609743e3c8d90f0a25ba12ec8d904a20cac500833d04b9069e491831912760fd41ed8015004e287c4df81a70e0e236412b8251071e0edc4fa87c711b1287e1ed85df0f42597a4c8c7071321284eaad861c94032804b99898a8f8f247451683fb0f8e26e41be97a11419248e18c88d9074224ec46c85f512461e1472c496f92de094412e8a2c93eb1e14195431986321e147d149e781d625c668888b892df094c12a832f12de54ac4b8425d8bba5cacb9f8707102609741c64981820e25a62879242863324ec18c88d907422364491c251145a23e61fd83db0bba37ea18cc8d9127626041f588d912d21f1c4918319143d1f1e1fd89f4863317ec0db8e0d0f8e0c64043808d0b0a23e44f3892f1425383612b82511c1925a612b82511e4a27d450f892312d206dc2f8939d1c1b05ac0bb838f0e3a284a4c0c027003a076c49d83db130238347928edb1246262c4b4833d13ed3b6e20a8e5bab9a2042706c5fb11b224ec26b83f5076e27d44c58d4d140127d61ed825704a217744df92af1269260649d898107ea35344fa4dfb937e53c449a4d6f8e424dd26a8c7351cb5351e12982511db64c5c3a890d89a7717e436d43ab9e0e0eacb4849ed86aa5a424e7c5cf2b6126fe9ad841493730f6cb0295fa935b2c7cb20955493533e4c84981e320a526762f685d1082a5e0c4088819017a496c42082390c2603b427f814e932f17d430e499182d65e82493c5eb0ee9244e2c78e0c91bb173ca8c48db91ba236c48948dd924e23744d0497587ee4bea4b8c9cb1e9e23ca4b7c991130a0ccc4e542f39196201c179877492bb17b4a1649578faa5342483c907130924be28886da921f005401381f9034923964c288e5120f1b444fd49058c224a9449948df9352237c8bd82871ec1240ea22913a91ff27fc7ab828722e12396329864511ca23fc36b90d291ff194c3228253050a1b5c86048e584a2194c32286d72155237e14882851ea5236e482817f11fd236647280e511b2237ca768907132e191400a80270cae1c7c0d58903137d236646c80e5121d23664728645002a009c32b81a511b21c7c77f89ad11b605e446ec175125d236e00e8027205a1c3c79e87851ade07546a3895691b3039447285df2a7653b446e88d911b6395c47c490f8bc20e44479490382f2354242dc9cf12e904ce2f0979c81cb240c2fd820f13da1e1408d895d0c3e25bc099803f0f0a2574329864d0c8a195c6fd80e528c6243a099c8e50236005400e896f0142240c2fd89ed0f0a257430f84ff0ca6193432280270cae008c6fd80e503b650d426b80ed076e0fcc0998ec71fb634ea099c6530c8a1b5412a82512e8a0ba419780bd02661eec40b885b139525be4f687852f3a257632280150892177c2f08fc481cb239400a8027004606ac7eb8881248e0fbc072490f91fa1cfc70449038c8a005448184492f3a240c32280150889240e481811b002a008c07185e12f3a3eda481c9ed0f0a046c4728015003a009c2fb8fd3041a1784440924f260e5e7498783bf0142007401381d52dce243c48180cb1e023ed47d281e71239240e481896f12ba25c2487c9b9121e25744ce4fdb84a609443a6874b22a93f4e4f68785023623941298015003a009c12881a51f8a177c2a8979d0e9602841584fc5804e239400a81a50c8a195c38f8eff1f8a3f4a7ebc02711ca00540d286450cae1c7c77f8fd325b23f127e9c9bf1e7a26827e2c9271a853bfe4728eff122527b6326864513da394c35a4d6f803a009c2fd8d6e93db046c4728015003a027c1298251056123964f688e50236142c7dbc64d0c8a094c00a801d04a2028c35a82b093db27b49a2893a93db3e8c3c28a2d11ca272c1ed834307f6105c40987cf24be54549368fb7288e27b27dbc8e51f46272c3e7951524be046c12982512bca49b40b58fb7040a) (q (ReplayFast.packedGroup 6 0xc489242eba23a0e048618055224a13bc85790e7086640bc14990d7287244b422991050d16001487b881d103e4c647f493ab20de0bac7fa44ef88a60e048618005008e439c88e80a9280210cc1e68551062a15ec65f445387024aa48614435808a155401581610af10e0602a9125000a43dc3468435215e0a3487390d701521e9c898912908a644141c08439a22610e488e4453800a43dc21a90af00aa449414690d70f4e44a42298fb90282207c98c804721ce5004837868d1fd24472229c435215e0154892828d21ae001487b8453028644147e3911c88a70154892970d02860a3486b443580aa0a248924125a14244b202fc6750d3a31d202ad0e70ea244d2002c05f1e6e00146ad9124800b017c79b8055093e04940028435215e0a4c86b84531176430a229c4352519001621a90af00be3cdc14990d7000a014c037813d1f8a027a092c05f1e6e1a5424a80552249017e002805f224a0494857949d21cd049634b805f224a4474019940d20de079c14890d7276213bc092405f80be10d600286810cd2439a02fc295215d015600290e700aa42bc14a82891e6e10cc86140558d0219a2018c68b00be4412002c031224a001479b8055220a0c46954828f218509ee14a8f3680bf1a3434390c3225a02044664055a1ce00c4892868b205e44740028f37091a017c86b8e1b052a42bc02a93a9226214d4a2f828f20de430c03e8dfa800b447400290af04f6441401891250d160c4433190e7271200c4892868b0092017c86b8fe920de5004a2d849f027a444c2be8ff484f700148578031224a017c86b8049092a09ec8738075014604f40528289218650e4ad188b728421f1a188c04900be435c018912508ca11d42439105222609ee03a97c2800b447402f90d7006244940028475090e44141c09112800b447413d8005220909ee02f90d70f4e44a43408dff1f7209ec024826d06c209ac1598031224a1974817868b21ce02a48988535086a510a13dc4c90f49017e0189125148242bc1888bc1220a1a2c02f8557223a11d422688331112510c89880a921cd017e52090af0d8e00c4892831100be127c8898bc1220a447423a868b0d4a3fd452090af0d0201546b280a92262197c35788832632114c837945b03ee09ec454405f9482017a6b2d2e104d92f061888a41000a42ba188c3111e6d2906018829322491a9601891250d4a0a4c85746a5806244941888f37148201cc9548545220a1a94033912d25aa11949f18e5d105e3ee444d82071aca44a2520c031224a22a614690c28f4b444c24f92d4862300c414b912480630c4486b8031220a1a5479b90350f4900c618890d70062444c24e8d5b25aa3cdc3d2c291215d017e96a90ae8063017c7fa80670622435c339902f024e29040188866811f22444544031889611942508f37223a00c414581e92186023c3d29319089e50341e64a4180be13fca2543118622356c79b4311a23a017c817803103d20c44092cff50ce60494a44849d10ce35dc7dc912d220a11dca4241259fea02148898125091229046bb91049483016c04787a526324ccca4190c3272244b2188d02f223a07a4018805f1fea016c042831120de01fc03e9105218611dc5208125272929063399489093a219c7dc948522590c46817911d03d200c402f8085036207f488e8311215e13bc34bc287218513be7fa805b010a1a7c0408d8b220a0f340928477278d0c460078085223a3fd476e8fb9023a13bc041857b079a1a7c5208d8b0299017e8178311001e01dc037807b00f241bc79b91052186078c0188fd3215e0a2c86b94752ce644747db847700be4c9c34b4311a23a3f5c8579035220a4e5c8618055205e3fcc79b803103d211dc81690d728ea59cc5e0805f80be386c04790e702360c44706503580aa13ba816cfd7215e3fcc79b93970516430a7f9c0550942029478083a121cd3f5e7e990c31fae4ec486b8ff30522515c79b4ff3a762435c25082911e6d3f6e18f912c9faf0424b9e4fd3850a435c7e9806f027a51327e9c2871e6d36ee0248075092a028a030c0611c8121ce88e86ad08ca43dc4399105094a05247e390c321ce50e4896868b1fa60114817881d103e4c649d58dbb1fe93f4ea29945b03c207e4837945d0a6640ba7e3c68b051242bc87380470f4e02a4a2d9129226241bc2988fe928ba20b40f292ab205e05041bf8fb905a65162439c4650932444c43990c30d1a0a2485790e70f4e02a48948439226121ce03a8661287244b4343845b0d5e3ee44428873255620748178fc583f2439a7dbc07700f60f32268c6d109a1388e11f823d0b56388a7d2c013001e076a7d1c04727dd00b61088d9500593d861fd85eb2d293d4e1ed92fa9e9f4a743638d429e930f6c408881324b61f3c30b81e50435225644a8fc69e8f0f5cacf4f439a2e54124d1c5b713450b3e00082ce9e7b0f5c2bf4f25841e4b4a3efc5ed0fbd265e2ef89969d03177c77e478b808a1e2a47ec6011d0119b62ef88fc8afb11c42be40418cda010201ec369007908ee2f9823a9e0319d4b3743d1877e0f42162c3df05893bfe1f4967a84ef092c13b4ee9abaa4c4a17ec3fd05f93b6e1f092789d2b3334a114db78bfa36da743c1972e9139e66c48e949cb30f5cad04e4580023d1a163c3e7058d38360008e789bf70004a47495b8cde256a6d6c3a129dd) (ReplayFast.packedGroup 6 0x8e7ec8894803b007401143ad830a1ada036c06d08d24e4c9c6868485730eb415c82b7123b4f9c10e490f841a24ac2e3490786764bf247cc5cd121923ce1ec89a091df331c6dc8c9c91cb2aa463c48db8286236615680ba91af3d9c1439152917700ac0d281ab01ae5b32454c0512ce5221e1f7822a91071754a9b4873854e0cb2432c105064d207e2ec8e7a901f13fc4d047ef8fde203c565817f161d203e0ba817916e11fbe5ae8afd02ee31da3f3c6bf2c951f1e0a2804300de4ce412b89988f571a6c0d09466840f04dc7fd40038006081a21ac00308691ea60018e88805b000c01647a7800638ea3d2c0031d251ce60018e488e27000c70842db80060b6a37cc0030e71005e00180168db3000c74246b780061ada36bc0031c010d8e00183628d77000c6f746ab800637aa352c0031bb91a5e0018dd88d2b000c6e7468d80061c4a343c0031b951a060018dc68cd3000c6e246618006370232fc0031b7919660018db68caf000c3f74653800636ca326c0031b5d19160018daa8aab000c6d341118006044222dc0031a890e0600187a886f7000c6d1419980060662167c0031b3d0a660018d9484d7000c68a42578006346212ac0031a09094e00186588057000c0154251859e09aa001c25105660a640018d4684a3000c47241a7844a089c1db80e58b56135a030c7351cd501767a0805d233e0a1c7ca405d852a0a247a8402787ae2752011c9551f610056067913f1aa5000e07286610286008c001801480470184330837b004e005200ec91112aa221a00ac0e50cc204f41a4855500c20e041bd81490ca6193432286d70f0e23644838e99002a1dec921401584a6005412a801d00460cb46f286e1034e252c4948d3f13a1009e072813d0292194c32686450cae095c47c8345004e1bdc3c3976f1bea2362013c0e511f2095c32686450cae1d746fa80e5027a116c326864504a6005401382512bea1ad43a584a1013a069402e437b81ca19840a1813d029201843268645002a195c12b865f0cd21d742aa837b0692000c6fa890f0e9a017467f93fb27f2153c96c405d8aa201744e5400384aa09441de80028cd301840728661027a197c46b87868cbf039432f845b8eba15541bd845b06910dee1bd80e48cc31aec030465faa921e1a1c0c0e5256633cc1bdc8f906910186072825304a20dec330806086f70394326864504a609440a4850d0d6a15f2030c6530c8a1b54129825100c219a46ad868080c301841bd825104aa0ba41f5838101ca094c128813d0cbe1a0634390b08cbf19343228015004e1ad404e849b034a4fec9fc90310a9a236a030c0e50ca61934322801d004e19a40a4813d02861a0432f86b5013a126c25086d923be25f40ed8907245e3f8c90592212252018484c465f8cbe1a02343d1270512431232fc6530c8a1b6432f468184a242c2334c25104a624c2330c1431261197e3308289245a3f8432f923a8cc3094c3304663a33a45ac1438f928cc3468c8cc8fc10cbf0b0426489768cbb3c241608f988afb35f43f39143051e45ba2aac25304aa102caef44ef883206cc9cc44c78366515222dc20d07de4a42229c505134110e62f68ec2886f173ca748d7a81cb03941ee89ca81cb23cc1978437144a272c0d385e10872491c0b585e113960394ab18d69123a28341fa8411102a1f240f8979d13c110e60d383ed11b110de4e5832f086e35ccb5c8962886f251c4794433836258821c0c25304a21aec498437b84aa09441f782e88637173c73d42078e26081a188cff71dc23eea175c51d0bfa117cbe3427b83ee109c3a890d91e720a2c862426987ba2cd2103c5e31b3e49820a0d2a9266d0496a8593e90ef902a61308df080c3131c2338d7f271a219202ac15900c61e22018c063015a5072002c00521ee015489280310902447201accf509ad00c601a912900c200c479b40618152430c02a91251c36387414b829521ae439c13490ae806300c402a9125000a0184857829310e6435a030c035225202a4861807300c244b470d87a7040e19ec023971d21ae3ee413685450d56439c8828e451cba1d9418d8ff481530154892828f05120a3479b90af0f4e435a030c055224a018486b80a921860a3c1448f370f4e42ba054c06121ae01548928e1b1c3a439c134943904f642ba030c055224a0a5c1468f3727ea430a01ac055224a001487b803521ae0a5c14682931e6e430c85790e700c23ee437c880f1fb63fd2030c0a9226201cc0188055224a001487b93f5225a1a1c0309105093210e2030c055224a1a1c00290f700c2444c21b911d03c207dc298945d20dd018602a91250d0e001403090f6806b00c40028055224a00d4861828f024900d6018800500aa449401a90af052a04964398f36806b439c00290f700aa44943308e1b006a233489686871bf601344778fb8806b001487b8e1b1c3a003c03c80811fea4414873803505a63ee43d58125028100d6a45826704d60dcc31e830b04f900c600290f700aa44943308e1b1c3a0bac79b8297051e0a5486b90e7218642bc0188035222609a489486af110a4aac0a08fb9009a0b4c0a394a71bf509a633d82d51c8e09a4007837b291900d6188910500aa449414b90d70062001487b80350cc2116c7208fb9110a0e04955944122510c4602a831122490e0602a9125052a081c857403180aa)))) (q (q (ReplayFast.packedGroup 6 0x362c3e184550b9e266c4db88578e1e1b723e1c5eb0842107420f857b0e421dcc4678dfd1d911bfe05981fd266a010c01543af8b1a0ebc93a85ab0b5a51e43e186ff12a11f0e2f5876d0b9e108420f820b080e202c46787db0ee61c842bc81b114191bfeaa780bd0326173c4a283a101ae0ece39c8204875f17ac2e783af0842107c4cd89511af6082ca8d43af8bd6173c1d7886b117a184c6bd84ff129211544c543af8842107420f86fe8753064ca3c954f0d6e073c04881fc86db106c21083af0752082c1d98949129a35ec38788bd11861ff43fc884b0a7e05ac0fe81b1134a0db41428396801723d4ac98191030a03e2004c3bf001227042f585cf07ba002c6d1895880170fec2f584151032210430996df0a0e239a004c3bf03c2155c29c859910ae21743e1888913b607842ab85eb0b9e106c00580090c6218ac20e89c107ba368c4ac81c5039a418c83284930d5e41aa6d1c421083e082c4a0c80b12810efe29c891f0b260efc2c78da3138128563b987750e421b8450a4da38b1e164c4ed85eb0b9e108420e841f112e204437fc83908aa37f21dfc5eb0b9e108420f83bf0416101c40588cf0dfd0efe20083be9b2b0d5477b43bf8bd60efc40888cb0dff289c3b943bf9ad2365405c899b129e26da05cc6011ad214742f1820d01724984923854d044e1c641db83bf087a1bfc26b80b506f502e6300851d031a067c6cf80b906f600ac22e89629b3f180428e85e3041a08fc9318e3706f60f1c9ee4d959292253c4a644cd8da213326a2c3ef29e923d60e695912b26069c1e083b701fe491cb7586b68a7323d43b6853919e1289e390892a9397141447d4993aba6155247aca2f139a14e44c98a271a8a23d44b2499393fa14e45138d450a0a1854436887724be206c72789651326392c4e54d8b839a064c7344d7fa6020cccb5f4d7d8a4a07440c5942a9a8b17b46a244d58836107c26a96b29acb0fbc1124d4781f2388a512c41b083e28924a2c41b083e2514512895281f303fc07c802a9a8b082c20f84210b9e50ba11ec409022208f269fc539144d346616793bc9a2b1e1c43d4d0b80ea506a682c273073914e629c89cc899b106c20f85d9099a4c0267ac8b909e25c6247ad6db11e9264692f87cf2bca26449364c758bea4e125e0d417119d1f8e3f18aa98ac234da4f1c03f0b8d2166206864c8a7314e44fe45678bba2aa229cc5391d4e159c4f1893d19ea23d4a8f8538907b111433645398a7228bc4b285f318e914e641e85fb0a72177c2b386db09fe143c47a885913c624f49598d69132655844c392b91a820fbc48f933f248e162c33488bb03a6286a3c7d593039a14743c7483d8bf614e42b386db1782278c67a893d2566264cab08987257220f448f45398ace278c29c8a0e802f0fbc92780d7248e037c00b4bc18a1e23d229cc5391782174c2b3841b1a0a26bc1d0973121dd341620d84211af631de3879324978314e42b38c770bc2247c41e839111e920f608d841b083a022479890ef178243f229cc539141e20f468285910b0623d448f8a1b19ea564cac8893d076e178475e811304ad34162b389e2907b159c4f18591123e160cb6f8a1a8a7328bc29c8a0f1a0a17841c8841f0842259410585d30be6202c3ed8839107a20442b3841b13c623d42818b1f099e047cb9f4d058ba60fec2b38421083e278c4b2893d0b22082c2f9891f10721f8c3e681b12cc21e444d7816b1cd114e651785670836108420f8a0f12ca174c10585f310721f3442485390e0e341449e96611aa626bc4c38e7921dd341620d85d30842107c1058839109214ec0b585390bc2373438789ae99eb140c42c4c7798ee24f265fc1b11d6d31e62218441001e5d8263bc91f0fa2283a63ac20b0842107c2ec95672e412f06024807501412dc60c2868696bb108420f85ef29b234aa4bbc3db27ce36322b5c45526ea1d1425645678ace15acb6d89768acf159c4b2456b8ace259451789771d6e06c40838511139a108420e898111661b8422a8a1b0e5215aa4bbc50b12ed2c3e26b85e107de493c57ec7a7248d1f4620d84210bae05dc3e895fa92ef23d44bb8afd139a0fec76589fc95fb18943c28a2e959716b4bb64aa987f60f7449a8991137d29062d68e70944b4c0436884d5918a20fc26a46238bf6178431148598836107ca8a85db10b11f8e1058421083e16a43f18236942b11549dd95c6941b39cc11b83f913a527862f0861e93ab1cd49ba49d1867654f22b3c5671399272e98089868acf159c7294999813a07f24a0c8132b6d159e2b3894114365e742d785ad0bee142c36d841b083a1154ae39375116643ac3a2831f0d8e43fc85c828921452506bce85e10b9217dc28586db0416108420f85f110721f3445e95b113321e1450a89410a6a57924ccc41f04165e742e484210be2202c3ed88cf07f259b24bbd79d0bc224f22b3c567083a25dc50d498b8416108420f85f31d3a3b2407687db163d25de22a90fc9077115474e456792ee17c41058421083a107c41d879f0386159a4bbc5c92f39258e30094fc9207342c481495587f60a841ec8efa85f3496c46582f8929723e44a3d2a5131524a617585e3041a1154494492b85d617f42f1820d0a3a15d49ba892988c200fc9a584b70972000a44ac41f0842202a2d1c58f1af6271c46385a31082244a342c07b1169) (q (ReplayFast.packedGroup 6 0x1ea692489328f33079c83845a1863a4bcc9424117822e339a162d25f2d664c6c2d082c4822f045c59047099c9e5cfc62f4117957a238c6588117157a3ac466a411799621e6447a87a9022e10241ee85cf124a308467582a70e124bba492ce4b18411ea61ee8abd0b9e1ea448fcc5d19d60cec4d047a9881a3174610891f07ee0fbc6478f070f51247e55e8c5d1c9e206442086150b1e35a466f4917897257b2484c73f1cd523ce1a088f28f332c8447a92b30f312386a0181da8f33317447a8abd0f322e2465888e107d2173c1fb833b1c9e25dc46e831b1c5e204c38386cb02d61f3cba380bd191e22e4086840d0c0e57541f58dd7069e02a4b67838b1d521394aee48e1957a173c610924d18b91e6695988e1121232c462e833b19d6173cb5183e90bd60fecb958d832e7e0c6ca9e858f10221994465963d27661e64692490996d22e2c48483dd0b9e0cec4d0850516f124269598b5292030d54a7b47a98f52337a47dc4052dad23d66738bdb0bda32c41fc83dd1d162c82047d3b3011e1c42473c3431ae510e61ee843882430f741a18eaa823f2494090811f025a5bc2471c50519a923865c488afae66335244cc86b11f1225646595ae910b102476084d7038e0442072d5d324ea553c0c985ad01ae1a0407283c102d21a1a177c7db0fba1fac40082ee90bb09cc19b91708caf180c32b483fad524c1232bc77f0e5e195a405c3a128c11f4696a838e81a300dc06847c3866e5cfa384c9a10dc21c2231cc785256118de19993028727101c105925b11960e4c40346318bba1f3445e860f1cc518ae00385f3080e0f5c20b881111961dd43b9868f11ba0c6c385870d1131135620389fe877f1adcb694007877e28bc0038897139910861ed829c883f1f3443588bd126625fc3094007883e247c0038d3f1032210473f8a1b0c6218e469f80071032210473f83bf0c56108429588130f9e17446c6925f24da1c4445288af0e5a1cd40024421883e204c3e7800707d210844e095f912111086507841f09aa247a20fc8110c6e10340038d3f0ba20824210841f107217a4ac88a1a8c6f18dc4b246fd8ce60b6a357c1b11dd518de00383e9000e34fc2e885ed083e1084104880d118e398c0038d3f0ba217b420f8421041216a43eb821d112a21b430984c91376001c104841f084234fc2e885ed128114fe40d95b6877f34fc2f580070ba2108420f959710da184c27f8209285e233c1df8637121239fc2c989c5136e100450a43bf8a7e18dc69f85eb000e1744210841f2b2e21b430984ff041250bc3ed88cf129a55541df8b1f1ce634dc37089c501da06c439083ae8c6f108420f8d3f000e565c305c3fb10264c7229fc53f1a7e001c210841f2b2e204c6948d3f0bd6001c2e88421083e565c436861309fe082446788e108022d7428389c5142a26da29fcd3f0bd6001c2e88421083e565c436861309fe14fc3eb88cf0c0a3adc0838cf307e61dd437084f909721a0404b8cfb017a036cba3978d12e514fe0038d3f0ba20824210841f0bd616a229cc7370e62094a26acd3f000e163c3e844cf8a3a5ad2266c3db038617c4716449187ee2742110c5ef2c79001e0038d3e833f08840cf8d9f0f4e116c03d8962883b3bd4b594007800e24f220dc5010c250ebeac48dc885271184bb6426f84520edcac84009925624a49bb976c800f14e4004800704de247c2c78a0e84df09bc48f85930b120a4c50d860701721cd428e836d99ea15d2149c9e901722882137cd690b9e108420f826f12d6274c4d9820b0bda0fe441c8a1e84df09bc2e78421083e0db410585ed1072225440887db052637cc48b436d920216244af42938b125c844e2426f8e6a24aa003c00713fa283c95c9571017a27342e784d50da2261a003c9cd0b9e001c0b58193135e106c210870f1af6002e991853e800f14e4004800b13fa0f742c0858d0a56173c20d8007117a2314464883f10360db41d790f504de1b1c856829308310ebe20e867d075e4b6422086fd0136013c1028225044e1d341db85ab0efd10762e7841b0842107c87c8df70e9a20e40ff8a1b0bda07344b243af8cfa4b64af4871e84df106c20e910321ea09bc891436d8b1a173c20d8421083a107c383870f0a6a0c546c890251072182c2679027017a1244aa7899a800f14ac00386310c56107498087671af61c1c29a8315204a1b1c80d825f0fca2214357902b04df124c973400b87ba14ac2e7800b0ece35ec38385351366064c1d08f4e801727f42e7841b084222f446188c5109620fc005898d07de09bcaa782250c6e26ca137c41b083e02f406e89cb099d002e2c08a210b1a27a44fe85cf0842107c51284cd1d6202f430588fb2a9e20e4005809d06d900262e78539083617ac0048a1b0b021f0c1df885d13de202c6b492b9032a26ec1d7899f12f20fec6fb8d91068209bc46e83691bc521762e78a1b0f86217495c9571017a28944c3485d94361604507480b93de254c47187e3927608a23e1c589123d0efe210841f041653641df463782d61c3c29f43bf880e1f8a1d7c3dd07f617ac2e784210c6218ac31b841f1072202c408886b117a233cb9f8e4f11f21da43ba83410dce3bb49d94009877e17ac2e78421083e002411492b92ae250fc1db83d5017a1c1cac88767117a20e4105894480130efc29c80090b1a0ebc0e6959107e6) (ReplayFast.packedGroup 6 0x2c3465485050b9a239e309889990d6496c98240098a3a002241bc6e501de20dc13485cf11322c520d5c3ef0b5a1494443924701be06aa02ac5cf11ee21c4282805515fd21c62e78a1a906f1b9441b85cf10e21f844698a271a6d21c658f80ed10e213fc283850510763262438c5ed0c26133c435483781de1b94ba08a2f10d6496c4658e731a6e1c844f5448fae8228bc43588cb2aaa1b8469b872124b639cc0d88b1f01da21c441b886d24be239c24749eb836203bc304857b19e21154582470580ea1c12247cc6b15f631a49f584550896319c216848e91cf35ec0d98b0881df1b9407788e713d5287e672858d1991239e2e789d307de08a44738505190a215c66849eb81de274c1f782290dca17b46399741195232bc4e5c505143d03be37280ef07de274c15989cb0452173c47b8a1b190601562038055024e2374315870f13d5015658f8d9d0fb61f8492f88d3139e5acc6bd95550df61c3435c93b313d61a3c02a4a1b8bda214c30949cb8b9e2266486885390ee206cb9040ef8dca18240778cf08f2717b4a168ca724b62262077c9d307de08a415988531ce606c458f80ef12ba173c3c98ca118d217f42c68d7b193222f44dec4551aae16f4ac14793880e1414486888f10d621b4465925f1a6e1c84347857b0f2631ac2c6845518cd1e4e1f18d7b0ece1da44de870d0e161b343c948538fb6496c92f886b11f232846bd8c688dcb272c42986e517c6288428e8d6907f617ac50d8b5d1752173c1ee894f1022261446585931a4a35bc5df4b5d87f6173448688771036253c5d74a1b87f617ac56e85050b9a286a510ca2107f617ac5ae8c2f178e0f742c78984985f28844ef890c96bb28841fd85eb15ba141450dc3dd1435272e4298bbb0dcb2d74372819f185e272cae98c8b190a2c0c2c78d9a939704444e58c8b190a30d45818e4f0b1e363a617c19f07ea3c1c67246e58dca574c61744538b9e114a617c6090f0e2bc61d190e88dcb2d7408886e50222067c2e789cb08a72bc46c88c2f08a631f26c8c5eb13be244a578caff08a62bc269fc3dd13411b960cf82b30dbb0f5c1fd85eb0b9e215c69f89eb18961b7420e963d0e1a1c2c3724d3f87f62434779887696bb2d7469f95d318e134fe5ae8c71139718046be89930cd2272c5d9c3c32baa20aa088c6010812498c26b81d102212d760cf8a24945f17ac47c86111942163c5834a25961627b46564a218b9617345e34853938a2f8c2e789d30bd6214c5d38ba907ba0fec2828a1b86864bf2429c3ef0452214c1a18a1a943f2114309445387ba0cec2294a1b87f617ac1f185cf25fa5cac2828a198e1e2f1a429c5cf176e2ed46bd88531219283e230857a941b2ed43048bb30a26276a4f4c02b29c21d1c4f449fd8a024be24f7c1c90055274eae989d293d300ac39c956893b71634aed49d3832651e4aa780d70056073c734419f87de178c443819f248d27466be95d30cd215540e989cd86f620ac48b49cb922e0dea4c9cd7d132527164c589ba9383262cac981cd0af623f49b7807b0b5a00ac0598886937756441e09593039a04343438b712abd26de2f687a312b926ce00d800f035526be2c78ce0933f2c842c78cde85b33eec16c90d8923b0f6c48e480f865e203a161c7f107ae0fdc15082c32d4d266e06f802a931f4acc5ee498d881a195a397c72f0cbd25e60bc81ec923f177475f8d36826b04d455e8343196108f6af592a511f100d620482a707de262c01a823d02221a04af79262806b071c0c280349223544c468490987c20872471c2db12111eee3aa91e90eb504d647181350c7232c417692b319d6286466a895317b51c262f0898b07de095c923801916e1131e2ea85d9199504d665884c7123e238c09a8abd0e1224446584709957a32c438488170f7625e45ed8ceb11ee263c4a98c4c92f3178444380bd04ae4cec0e584ff226e50d248fcea711c7339c4718cb112f22af2471d2b319ce32c455e897919622af44888cb1157a26342e783dd11c6247a4c6ccb1026a2634263c4c717112636206864d13170fbcb6a46e58dca1b8c4c3c055276525e62e783dd11c647bc5ed439984ee0e624bbd2931af525ce06b85ad0d0e1a040b4463b901218ea3cbc7970c750a963cb82a492d7173c7488612908f1f3c92b479387261e4c42342d185960b441e9496585b639aa4afd60b2bd513be1fc84ee826b04d459049598686254e2f983f90bb20f7473d9519082e1b3c3668811119654b4aaa89518d1e1bec44d49458d721a3c37d86cf11371b9c44d88469283076c74a815d250922ae332885f8e2222ac42f41359962250408b81350c7225124a6c169005525261fd83f917b925161ee8ceb166a2f6a4a0d2b30269005e2f080169123098c12940559122211a003c00700a900c60038030801b001c0064277800e09da49ec0072b791e6e003879a8f13001c3c44847800e211a31dc0070c75217e003885e90f3001c43c4797800e1e5a458c007116104d66588abd022e04d4488ccd51d62308209ac135098f2af466a849118b904d655e813507ba2f6c62e840301e20cec2634135957a24445c485e107de08ac05e979d19aa31746758cc5067604d2488c785171210343ae85fb0bc2188c77484dd117104b609695c4803b0074488493b8baa1c3cb2642c7866a0a84163492581125aaa47ac1772739))) (q (ReplayFast.packedGroup 6 0x4aac3f28b11007a43e436390b0831b2b842c78bd480ab007c304818d08aa1b743c39107035240c488f84650566155c229907102b20794035844f10621f140e285ed139601542474453803e18242f2818d08aa1b743c38e1f1c42447c2fe85230622114c9bd81d50a4a15d42e384b70d620e8ca07809f2c11114e00f86090bca063422a86dd0f0e441c70f8e21035240c423285fd0aae4acc2298629226a4f942b890c50b8e4ccc25b84b9105a14e41bd92ab0cb610fc6c090f88c531a4c226882d10624aac43086290e590c46769807700e20c42229c2b32566114c51fccad0b1e2c2a314c6290df6360489996c921f10386070878720611b760c684550c1217f439a956f1b864dd49dd852302ca282445c836503aa1ba403e80710d621b7436382b094132f64735855509ca1ba416d843f0d621292070c0e1149e28fc0ba8a8e831b007c0c647ef869e3eb20c6c60903525ec428990270fde442430485932f55035e973846921d9007e1f7818d003e14742f18d41032a369c11680d713a727ac73849cd895a129c45dc67325b11bf63ae82a71411196622a95c72a9a1bf425642319eca460c14591a8803f063400f8735142222ec2ff86092ade173c4e685130462578c0c9880b2f620b6c3c1865907e603b4545834f13a62e6c8e449cd8e6a36944e64231803e063439a8da5142222ec11889cda9c2275441b8da284632834bd885cf13a617b4309886d10ee497c40d97211399063600f818d04612a9628997b1245128363048a0c952f182451d8a0d8a265ec488448bb803e0fbc50685e31a823bac0c6819513d6035c116418d9dd61cd42ff851d0aea01fc2f1961d1a820fbc54b818d11752a5e1f79246941b007c39a82311b4a28342bd8dab08c236ba545c5ed2ddd283600f8735046236940e78837141a368c9ba4a0d803e1cd41188da5039e20dcab78609141a07cc2898a5d869e3aa2506c01f0e6a08c46d281cf106e35924e2d7b1141a2eda118c01f0e6a17fc30489c514ba2a2c28997b1152e01fc55280df063a028481391091e5e08c48764aa5803e271452e8a8b1ac92a5e1f78575044a14949fc8077106d2a2e3048a8b00fe33d495d4a8b8e6a17fc2ba8da30f4e144c9fc4a5d8e6a0fbc9ba85ad0a4a221c0d5883700e201f457e85ff08aa148c39a93bb0c120d9437482db0d62098c15849c5803e1cd42ff857b1b5615e423085251b5d266e19d8af88b470cec5d140ef8a0a314421c8bcc81731414653401f81de007c05c89c515422ad455683dd0a02168c6a08da7148a164c99886148b472a5455d85a30b1a266cbbc8436938b02e400f80ef0b9e2a5c4e28a8b1a82369c52c8009146b29742c98a349517173c52c8aa307ba17aca548aaf0c2614045528d7b15152abe1fd8e3e938b067c07785cf152e007c4e28d94952f17ac05c801f01de173c54b8a990a02184c436925f139a2abc0048a5a955f03bc05c85eb0b9e2a6400f8a970a02184c436925f033e273205cc01f01de587405c8aa1156a2aec556858d0a02277c30a4aa3955e163455149d394ba163453040b9803e587407785cf0172274c6caca3b14b3348c6db8876817303bc54f401f87de02e411480ef0b9e007c5508abb14b2215c54a4a5993a602e24cdc03513a62a1c54a8245866e5b0200fc0ef048a007c2e78a9f1b82371c530885714b111766de8d24803f02e400f845d0326202c1d085cf0e4214e469282ab119e235492f881b28f2064c1f789cf2d665cfc38386cb065e4fdc17380d713d61ce4100401f8172173c0778a5b003e1c8422ed4e12d8a266a00fc5eb1b3a34dc07688d3003e20ea122c9c5017303bc122845d154229141ee80b92ef2299c678c3f91d151176122961d1a82178c07783ef19e24cfc92388bb08ba17acb0e851d0bfa002452d8a5907f63652678c0b9048b03bc678973713260914b818db30e42371ead48dc587f617ac1ee8e2c9b670fec1ee94eb1a6d264e522858f157509161228db301de33c46e09736848b03bc6789737132609146e0c3fb0bd60f7439094eb0ee536f646a8db790362bfa678c60919e1273654d8d7b151109161228b1d07de2734b62822c848b23f430083ef048a15ecac48dab0786117441b822d01761a526d9c1ab26e936be41b88869b4f369c6d0499b87de064ca3c899a9b5716b4a3e4da7aa1e50fa6d1c5ad110d366e28e976c8b47291455d8a9502f2291455d85a315290dde1e483769b2336c473c4d8f8e7e1d1c1c54d6fa8e237d265ec1d306f620ac05d49cd833a273258ec0d7163927360e981d11399322e274976c98fb141c2828cbc8d631ac4359825298cf117c39b857a986f05e42d14c2f8e8a15ea5aec58d0c292c7606f837a961b35ec65647ad8a0e1eb2581c5af01751b769dd84ab2d1d114e36e845295ff0fecb7a4a2f84e64602510c60924b6232c58f8e731a6e5af4aaa49ef8a0a5bc2483c3d7120d24a628e89292ed927ae0e789ee937b17f42f5860925de5bc4309886b0dc203b46ab85bd06c9266e116883781ae266a372c5fd187230ec486858d10d626f461b4121839e15dc03a81fc81df1b940778837024235a459385cf0bda24ac44c87210c26141441f8c8482431b94077883713d617b42e7812110a62882090c121162d288648986130a0a334244cc5ed1131272e2e78b171606272c58e49eb8bda) (q (ReplayFast.packedGroup 6 0x3fdc055806701ed00e688382b3065e1a2c16a82d9216200e498f804104be449c87c865b0d62127433092408d17119489582af0d62449c345943c91fb046432247a3a5ea55bc0e2445d839a564c35d8e6884f74dec98441c580aa11741d090e90c1209ec0e244e9aeba246453341c580aa117407084e91da20712274c05508ba0e8499794e12bc6007c30485fd08aa370c9ba834f036207343c383a10b9e13a416d86cb0f064d641f984ff12322e6c73d44e987d63a1c986933d2dd2098c16d41c58742182428997b1141a0714551445d8f46117428e845326ea23f4738445d8f46447c07084e90e421cd422e44e981c21e8c88f8a3b09d25c0c6e1890d036237144c947a38f461cd497a47a392c6147427480e10b9e18243c38eeb03624dd4bd88a0d146a17b43d1861692c7038454b86090f0e24369ba85251b8611549dd84e900aa578c3048bd903aa0d94038807d0dd20d3c34dc6b1084d13a6274869b223e1cd439080e108a6115422e896311fb4f94418d0c523be449c1468e2888bb11744c944e981c213a434d911f26ea14746b089930bd60fd46de8a1509fe5f521b6c36d0f0d1a6e27480552bc61824474878689d3038422986010c1213a454b46918d4e1a6c25641c595725cc44ed8aaa823f14742ba807f27090386304801f139603842e7956f0f0e114c0e283db023e2f343df87cf17c621b448641c58b9e23ac5c788fd2e9503864e5801f01c21a4407785cf10620f6c08f85a313410386304801f1396071428e80ef0b9e281c08f89d50a2603822b8c5131da215c2503c0ef124635cc59b49cba566071400f836d07ea20c41ed89cb003e01540e2860906da1e1c41883db0b9e0fd438e851d140e38bc20b845302d6204c73885510f9e07440e9843d2e8e20ac01585552be520c62e788eb124634fc5c7436d8c02147439a857508aa0db20e2c1c510620f6c5478aa587ea36fa547c5d110261f3ca8a811f17990716959883107b60fd40e289cb90da21dc3e7881b2a2a105c19d8c50838b272c1fa883107b6174450381c5082d281e19d8c51121a31920e2c83110261f3c922925f13960acc2ab86090f0e114c2328455220e0c7c41681c5139d272e41885d100aa281c4e5886c940f21f439a8e6b11720154af182db11d213c427282630e365ec473c90fb214a444430a90ed000a42ec298806c93971f3cba39245017a05ac39a8e6b1172578c16d88e909ca202c0538a5c937b5cc486d492386762d5a47ec8eb11fa26f459b48fd971e21dc40d886b24b61cd4ab78dc30362185c7278b2a91d714145be48e988aa1cd445c840d2ade370c47e9591141120c6418886190ee206c70548318b9e007c418805516fa141448686130c2a17b45998b390b1e55bc56285a3074256ca418c831003e2df4282890d0c2a2e142c78b8f15a21cd40e68dc29063007c5ba8b850a0e2d723e2c33b117d1df62e8811e8e5b111c172471f8eaa1c1cad846dd977a32a462186938a0a26da348c5cf0d22047c5e7849117491a465ac8439167119fe650823d16cd18a665495eb16d9166664c823d16c5113e21e84aa889b0124a02405580aa14ac2ab862908a6119422a911f220e0c7c41892c90b320784578431f889e4ccc2268067218a1a447fb831f225d114e30484528c53015428e86090c5227543c346298c1217f402a8629036213a4bd885130f0e55bc2e7891901c32e6c07046299dd61e1a2b8d37b17b2075405080212c9d13a628e878706db1cd41b6448f8c122a92229d7b12c05015602a801f15262ae494c8a50887f10fc229846b140d114e87f84851e5910fe87590f108f23caa08cc2112c59035e024805303f901ae1db82e080ab046406b845500aa007c1598557087e39c46e1852508ca078488f910720e201ac227882d10624b242cc845322661d0c10181ff013606b2229c1c50a6240c487c8053035910fe06b85fd0232015400f86091c3e38842298571277e072422a85fd0a4612dc25c85390d621ce44f5843f0955114e02a80d70232007c0e6845308aa441c88f81cf039206c42fe852308ca5c9c0f0855726ea4eec0028693089a20c49648599091e13fc28284f3179a3a5c66e448f8362445424784e92dd2191404d86290d66127438f88e903ea1d52314c7532d9212aa274c6610de61acc2a28759224e43140fb828f1e71123e1a790d912322e6a229c455220e447c2fe852308ca155c3b687350efa001437486b10c521d640fa90308233007c08c850519062df41cad299199d046606b86090232370c13dc7350f0d046630484530c121e1c304805501ae11542fe8523003e07341ca81cf0eba275439a85ad0b824b6c1a7827b091e1e0c47583b707860464aff95032619123e37482db0d621d5c33f931684f7073c96d827a88a755bc3c343958f0e11542fe852313aa16f432c81f721bd08d683382350009035e30485132f6244543048055003e1e1c30485132f621cd4ab7800501ae419c11ac57b072a502c85d40e1869e433206bc6090bca284428997b1221200fc070858d18b208d417b80d721f508d670185fd0ade502c2e384e92176139c4918ff081c306c430485e5007e5c9c2fe80e1277613d407695ff046a3ecc59780c9177d038670185fd0ade502c2e384e92176139c7f8910f060230ac62392991699015600f860903521b7402a80e0838b) (ReplayFast.packedGroup 6 0x2b9c5f144318b3e019c21885d10b9a5d045da8ca900122d92218c0670b3e55f4309886b24b62a8c9828a1a885f10c421787969437167c0338b0b0b9e286c57187c38bd6184c43b881b0f85167e2cf887115552b9e2f68613158b21dc40d97748b3f019c5d18aab00ce167a547c3f7151d167e5708337158a167c9814ac58c2a164c2c78bc31aa22f52556d25f161a31c2555caa30b9e17b4309886b24b64c145854aa380ce2eea4e2c50d29c924865968d8d174d16960e881d30d6d019e03385a515562a8c4e283f5150e17ac4904aab80ce0fdc2d2801f138a36a4553d7b506352a8e2d283471ac1169603385a50b9e5b6cbcd8c648b4b019cb6d85a50b9e041c304878715464bbc75d89ca9547225c40c88410c2a164c2c78cc919ca143417583108b4b5b6c2e7806707ba0fdc59385eb2f31019e0338c4089a725ac98086d10b4a134a033c067003e28243d885eb154625ac4e28a989547019c00f89c514d92896583896b15cd019eb6d8067144929a66048b6d2e6632a2512c6090f0e301c7468ca680cf2c2cb6d85cf0c02019cb7089db144a31c2033c3fd00ce147465b85eb1822184c390886f26ea4e143e48c9d036202342c981ee80cf28fc03347b18f622a82490c01f138a29a453f83d912412a5e1998aec92af0a844ab4a8f86661b4418d4a3b82ee31aa1b7c35506dd28d658d96c1160128861ee8d7e941b0c4439b897c94133584b6d8346940f178c3008d9f01b238da4edc6011afa276c06c80d301f20dec11f49db8c0235f44ed8d4706f603e44c9495787ca08241aa895693b70fb40ce82249397173c69f49c5803e0d1c4e589c51cdd272e00f83470d3639ba4e2cc41066a301a4c9d26307862c0c71b471babc61c6c12947b198861c4e604956119511a6e6d4834117d90db69a98712868f17f41b689930a460d1c30487870e6a27546e18525141222e4b7481d50f621ba403e869a93270d1c30485132f62007c5f390cc92871d1c2bd436d9326138c22a8347003e1824bd88787128633d49e2836c932711543048513068e118422a801f2f62250c7f58f551d59258e1ee8984928718fcae197b52399000e1758002868f007c1a349178e8e15e2486c58f1571211e92f884692071b84a7248fd808e0114413950c91d317fc092482d905a429246bc04925b1222688590bb051a4332423d501108d20ce3b0963a862311548ae831090634b546a482e2862311542fe94e509ee4fe41884289a17a0a2485347d98fb23cba416d197105920be33b838e905b45cc14491ca8fdf3ff47af811d1f951f9e05d80a905d11f960fb81f500ae27aa3dac75d154d1e8e337966a8f270f240b4882a8e0314743b7870101411de615480ba8edf0124022854c8e0301c403a94fc8dcb1b9466846dda75e0b9a27bc45527f512de2fe84f709ea4eec25b86dc8dcb321461b8b168dbb1a843bc46c195a2163c5c2468b920645248ba8289239d16562ca91ab0a664104a51915a8c5318a43ad423587a608d438085788cb745fc8ea8289229d18a62528629095914c67e7853111ae0a1c7b64531a316461429891808ca7194c32d88d7050e3d8c2998f148cb7461432d90368ca7194c819467f8e6e1dba32dc5332301194e8a9853322a118a6024977a8b332c6c580929915a107760ee8f288ae318f4a1b4539a826538a0d7c7db24b61f3c92f886b035d14de2c78cc289d3350c88d853721dd12769a98866891f08449654453a9820b921d9c6c11b910db6adf8ea8863f474c7c9828b23390c46ace86f685b34d3403b8a0e84bf16b46d594e70ae906ae28e81aa846b16fcb4c83d2838b00ac41b80ba83030aa448b40f78a0a3142071c5390e025202070d5412c99015624684811ee501063e49606807314740c0401f80722a7c02080550a3a00e42e780b9003e2eec2298e710362246200fc601003e010402a851d2566114c22a8e710aea0c44141883080ab015401c8a9e80ab0154020801f256655d401c957d2e4e02e4309886b10da1f3c020801f256655d401c8bbb144218a2033c61510da1f3c5b58cad1a662c2a02ac039153e007c01c80672e4e010402a86dd1776447c3c986e480ab015400f80390082019c07b83a128f25c9c07084551286038c14096e9021a1aec1d940f7947e447a071c455007202e402a9479074207344a1834f1d0e194c2aa83f32dd21b844478cb681c3123c07080e280cf010401c8055223e019c07b973680cf010400f805508a6019c07bc3a121d1038e2cc8c9e80834bd4ab7804081c3163433f9758808300e454f860900821e1a055c4a5009212b2020c0390172173c0208a11177617b4309886b24b6257462040418082015400f806793aa149439a8dc308aa578c4748a0903aa3b4c03887ee8083173c39a80390172015430485130082284476882351b2206c448c89c480831cd42ff803900aa007c3048a0d160a0db4775811f0ae100e60e287a32aea0154af18e211c3e0a9c176801f01c2173c1f583610aae1824229846508aa17f49599107063e20b441788330fca1ed4444803900ce02ac020851d29fa4dd49ed81b10e4216bc27484ff2b8e4fec76a810f0642379a020c2a7015617f471083eb06c2179402082630daa1b0447e87e680830acc85882e1008238ac87c40aba1b20984a8690b105223ce2033c3eb05c60b9c9e5826101c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217e08296331d65024e081809290a71c9c42f47dd935e5e8c5ee469bae66308a055c4031d71002600480ab16290ae61fd863107ba52a41c982b91cc518c640886312c550026004956f0c121e1c34d801f0fba02ac1a8862d21b11a6e004956f01561f7400486430d360fec1fc8bce875f0ebc65447dd8156329a360c08703dd164e559957f182914de5268d8d151910ce2b98752868f0f641eb8a6a81570024959834701562b821d3c2eb0d19024e0498152868f02ac1a380670b250d1e0558347086614dc1d38346886700242808c7d16250e9ea918008868f02ac2e683a700ce007c1a343a781562c9c05583a7086621dc40d840715da359c585443381560e9c435925b163e03b400488cb2aaa1b841a28433064d1a86b598b0a8b27007c29bc5ed0b9a184c436925f12510e9e2f685cd0012184c27f85011626042441d43478bda184c4298a24862314144b5418d8da22e5a055c0ab2ade0022055c0ab031a0c442828a6486230634055801f06222e645e28a66862302ac00f85cd0bd6184c436925f16e1063605585cd031a13fc2828ac32f62101cac0890d0d4106362e685ed11cd0406465925b1ce626b40d894e281570c4400480ab02020d1cab785cd021217f40c6853709fe14045e18be318a611542f586e127f22c141d3963c8a6f1cc439086152eba163c5048bd718a61154286866123be10ec252434793be04020c6c92b173a0632080c0ab177503ee07d8101005502ae18885cd001217b444c86110c2613fc98281b307fe1f7440080ab1d160e9c1cd8721021224ac4be85368623002449086c117760d1cab78b9d0b9a1844309859309fe2f8c1888bc307f62a8a360c5cd0bda2e941fc88990c22184c2c98b9b09fe55bc3604ba58bda17345d286110157164cab780aa974b2dac43687cf1aa6301a490c0091a3a2484ab78bbb02122f8c2f58b3707b60fd42e6818d0c262f8c27f8ba49243277c4368d1d00120d142e689209a3b0024ab785ed0b9a226430886130b2613fc05583f91a361b063608b8e9a370fe42f683db1d1502ae0558c9c92431f3c5969495124133d61db929697370f6c5cd95b698fb1bd4629443188622db2635c50d12f9314e08489c4831b17340c6861088674aa4219441f87d2173420f4c4787fa09ccb6c4c378b1a10da615c50515091f4e1f386d11aa6033c3e687d3292e201c3f994d497b30fa49ce893302d602f41c5968d05cd1f5610487d52afd2a8e55187cc8d832dd435095810d812f1606584d38b9a134a5dfd30114ed2ef69a78224974f4c045cc4b9d8bd62f8a5b8d301172d2d8e9808bee95c711542194a6f8a1a5912504cae30b262f124d1c083053124a69808aec8a6f1824bd585930a6d23be2808cc88867232c92d85fd2b0639cc69b85bd086520ae5288d5314ed1b962828ac2868f21b43e78311972e354c59b40678a0a290a004c347062223bc50486e500ce2dc42e78cdd14b2164c2c78bbf001232e2033c6e5062223bc50489a3068e019c27f8b71105617ac50a88d311aa210440d8913129e24a428e8d1d00122ea2494d721178d20ae5738bce8dcb0d1c4778b71173a00fc00185cf174e1b92001c20d0bc624a45b1883303a612e400146e580ce23bc1a38a09173a1b9452c83108dcb20ac08389db140e1b92504c06709fe0c444778b711412027c5374ba78b265cea537c5cf179a29bc5d3859319752e9e2f68962974b1054b1e88130dc24ffc3d04347862223bc1a38a6f16e21a6e1ee8bcd0bda3a2a1a3cb710b9e0c44477834711722e7466e869b19752e760338347117213fc5064b7191de2c52415cc7d2e71071641581c4899b0ffc26643bf80260efa3e3c7c726f919ee0c88b7084a319ec1284b9b8ba23d2258cc5f516310db69c5836c96c70834b57437787d60dda5a7c5811d052d362c28d1e965f007c09a4b118946346a103c06f040d2c162008ef68f430fa43d04b038bfa5b9a4dfc3db137d2aae1fc8e2c895307cc254479588d21e52335c3e90cd5285e2ef8e048d37164c50b8b7c868f23bc1888107003e0d3434d834721b129be1fb83f917391a6e34d8a6e91df019c1888aab11de14045898af117862b9e2f683dd1d1523be55585cd00ce1404188860916265ec462483f72db6332447783dd151e13249e78c0d13fe163c5ba96e119852aae033831109fe2aac04f8afd09fe28340768ae70bda08e492d87e11022234c50a977518c92b9e5f185eb142a10a621488d49557141427f8ae70e6a2aac083897c95cf141427f8a0d020e007c5428a7715ce2b0c31b85eb1546204257ec3f707f60fe45d24af187ee0fe45d14ae787ee0fec5434aab803e2a145478a769547232c50a4a3f8b9e258a4d1c3f707f6314a481c5d107b62612438c82310250ebe46787db1a6e55547398b1f0e421b840d880ed075d0c46653806706221ba62808c9c8623019c27f8311013e18243c3911f01572eec51f9581196d027e2fe84550a461cd44ea8dc3277625f429295c70cb201dc37486b1015600ac07e809e8623019c50483108d4356ac97680ed12050c4605c8ca70c0213fc2808c9d153e041c22a831129ca13d435089a28b3f17342e58cce8863354c604406780ce167c2188aab10e2173cbcd8ba4943717442e68b4e8f8749b437d89331cc6033406186cd0d9e1e5a218c5cf08621f0c218859f00ce) (ReplayFast.packedGroup 6 0x2b8204fc52f07ba390c26a950915a2176435095b10e0e225c3c285d907ba2044409925b0f9e208c6f9821d1642132c4c887350a1e47fc3a9809f25cd14be576863f0da214ba26ac4d5162916661f786d888771e140758f3b0bc210ea2c7c7850e6a39f441a4569841a0fbc37e44d594863ac457685f90ad22b84206858f15f2124426a8ad08b1f0fd47588aed002e3b2c568456987ea0f743c2863915f2393c0788ec3102217c492d8b210466159e39a8835036239f229bc7852ae914be3c2912a89ab2c3c9c0445b964e135458a8b0b164a0f742f0852f14863ac457683ef0a6e2b8400b888715f2266c3e28811119634ac09a8b1d13a250d451a811308b514de585891b0a3d14be1ee9509295224a228fc8f712b113ae0d88c7489ab2c5459384d51616290c56883fb1d95135626a8b0b164a533457c84eb1642145639483370ec513ae568973315da13ac75b81d303a20a642879373020e53344c08a0d0502364400e44d5962a2b8426a8ae1164e56ec59044d5964e17cc2ec820b16162c9456883dd09aa52a43b386a1098634a449a8567102214bc58d44eb96162b442b385988877181c206875d117213ac774439f866e599468240b78fee311a020c041016e182400481170b9e0e7c43788770f92206c2c488970d822a6205bc43b11c20104004851f0a2a0fb43ae840d0c0e0c7c9c795d5117233347d28df11bca1a5405b80eb1b1e39aa28ac5370bd2162428a899e8a6f328c5e483f515cd147e28f85cf073e21dc40d8041112e329a28fc8e1008200245bc96db121910ee00489950a6e04d42c485e911c201044c7843b18d214562e7858e887704d40db89ad026a16242f485cf12f22a641f1839f0bc621ac436886f109e497c3e487672e5e07b43838c9902d615442a7843b0a2a147c2b4872112c914de02089950012182408b85cf073e21b43e785370b9e28224cac98f2db623824c7c0090082263c2c48995133e26b61fa89ac932b26545d449ad8b1217a41eb85cf1309267e4ca8bb4931f2f2463f83e3036617b45558ca292f3328c6348b4d1941248607b8a7e921b328c68d8bc891c3010466e85cf001201044908cd49157002466a48279a5606dc4d747dd8d7222aa3a0c2ad00551a6e9588c328a7b06dc394927e8a4f096c7d5441d8e1e14f2055c7e111a61dda020c5cd0012010405588131032497c420839f1359010602085cd00121074055881910820e7cb6d81348157225c055441d815601042e680090fba04d4a918a5910222f6c92d8d12873f17a4747431f87de037418f40ab801202ac08d8135083a02ac08d8a25165d0c8e0ec9068815702ac0208009073e0c8a20ec5cd0bd21624308886d24be4c046034323815617340048cb10bd21624308886d24be1734191439f873e17342f485890c2221b492f96db2ee10e7eb6d8abc86474c04bd18b92863f4e3c45c8fa504aa0892055c323153e0fac02085cd001202ac65885e90b12184443787c9036e4e3c6668fa5063e0d1443e81ef03da02140b5839f083a0b2c413441d8c0e1034107875d2baa379a1cfc40d041e38341cf8a7323be15f21cfc7511e7d0c7e206875d063e0a9c08288e0863f21f42e68cb10bd21624308886f0f920e7c0f7831f23560a2c8c2431f810a0c7c04287511e9a5d4a1cfc1b1020e0e7a055c0410012548c0558cb0864701042e6800906460fbc65885e90b12184443787c9083a2a240db97a312f2296c54d840d0c0e1b6220ec41d2a4602aa20ec0dd07de4e3cb708fa517790c8e2e68cb10bd21624308886d0f9e0c8a055c5cd177602ac620432398e2149c5b54041921a0104004869a80830c8c20e890d0b9a002402087dd18460f643a083f5082a204492d8d13131d244e1ec83d717f901062e680411225258e204885e80830fd402089630269010602087dd8bd216242c7c9df0c21010606e8e6707de33843ee858f2ba6089444b816b031620540208d4692270fd42e6891312c717a42c4896292272af464896e1075633823a0ca8f18bd0c8e486800906461a6e08d8505026a218467b43238012243420e83230b9a1a6c2f485890c2221b492f874126022d1a3a0c41d121a0024191869b0b9a17a42c4861110da1f3c20e8d5318511a6e34d8b8a8647173467585e90b121844435887724b61ff440d97770e82244c5298b3916b20a9c2048105068a0fd40db8323053a09c4aa2491387b60fd44c247418bd216245628610883b243420e886111f110764868a67133e10744868009157a1d041f683fb0bd6173444b88111026206492d88cb24be21043ba861312261b8427f930118324c145358b948e832a3455183d90e812a8e2108b42951b204c3e78b891aa6308252cd77518b9267e20e890d0b9a00244cf8a590269267e53385cd151a03747338897103221044cf8d22951b17ac2e68aff10262064420861310462e2220ec90d07ba243420e85cd0012046c09a8589279d29ae0839429267e58ba20ec90d00121074533c5cd14b3162452c441d87f6173455e8a67191e107478786d119be5b846104a679712395c6474a4d94da354c5254a258b9a28262f485890c2221bc3e486c1836e1b024d7c7292a4d24862f58920935b4c04610490d921a32da470d63111c124364d685890bd2173448649ad801232c2490c589121b1844473d5cd10d5226611f86330295)) (q (ReplayFast.packedGroup 6 0x31647592fc80c3018406282c71865023e1fd85cf1b06272c2c08505011d0b1e54282c701ca2d5c1fa83432a7a3142163ca8517da3ac462840c5858e2cbc0628a9307ee0cec97f85198a0a320a062c2c700c20e8407280c514a20f741f5834f108e1aba1adc3a10e3a36b43ad875506b6597225acd2b1196107a047c3dd0bd2105ca8c831b011e20420c1c40d0306195a062c33b00c20b1c1d080e507d62cbc15983f703c24bfc06288ea8307202c0cb8858811f232c04740c59c9e204c3e785cf07ee0cec2f483dd25f61604a8c831b0cca4bfc2828819102208244d38d352e8e0d4c06280bf100e0a8c369888d112612d43e0880d0a32060a047c6650ec61dd4391808e858f0b1c1fb8be7154d164e6958aba858f0fdc19d82c717f6166c18d42c780c2311c1d082c70326553c45c937d04090b1e19d83f707ba1f1440987cf0fe20b1c5a285cf2a7a164a163d58f058e2df2623c33b0c12584a609ce5b0c6d045e2e88f5280c301045218af913360ff403092ff00cf019c58a406194862be47278811103221046098b270fea182408b8b2f00c22bb43708c469827290c47c8b1485e3010458042ef841606cc177823305ea0bc4aa149f787f227da4a6c5dd0c6200ecb3e9782917f025c0fc894c86e335ec387817f06e10dbe1aa82731be6070cb1c406d9926321c036832f06de0d14b248c13184e30141f18c7c86df0d241b7806d065e32d466c83d7117e204c92f8d7b0bb2338cb5196e11719321e03682b32c9218fc1b7878703c20e8c8f64c7d8bb25d9a232c05508c92e0e009800f03bd0b5e1398e5884fb04f445c406dadb60dbc03683450c7e592413e90e480db01b416b8edd06de050ca6481e1074646c216bc36f03c201b416b83450c7e59241d190e485af0dbc0f0814306920b4c1d1936680ab0b5c02a86a085af11ec24384891eed01b603682d717060d14b2490e497070dbc1978cb518c22f7c5828c92851f47ac7b5828f231120a6814901503ce3c4235fcf892e2a11d47be4465af223e1a036c06d05af0dbc13ec1e1074501b608d863f068a0b5c16a836f0ae2078463e89d70cde119436a86bf00da20a413e8adf03b241e48408fa720e60a1c78d813d0936321a036c36f068a078403692e30036003c03981dd13665b840d2406d8e8a2e0c8d8852b1ab6126c85a90db213e438486e806d00092e0e3a2846506de07848d8813d0936026464882251705324608d81a9269e35b46d58adf20f242047d38c879fce375483e4c7d8c7e15c41a282d518fa4af4039936698fb0b54afa47778a7a21443bb46338c663ada63ad3091d6d2f1665a833718c12e0e0f081a9170640846438b5e9783176c77c46a5813a38d211fd59328f203e207fc6810b5a16ac26b823f078203fc07c86a502d12ef604b86808a7b17bc29e4ba5af0a03a40cc94f8973758646944b8383522e0c8104b95898a43225c5c8fb119d2d3627f814c917f104c45f83fb18c505f60ac817d00612c3e2f98ce8842f1f3c1618216961316149284b05836650ca54bcac9012e2a5a573c09d04050dbe1b78cd895130d141538f42912b1f3caf2816b07d60e8440587352bc634d43ab825307825722162c3dd058a35aa1b7ccb506de027c44a8a8917be1764a4f896319ce59245e08d2a92c70d141538962951322541b7809f17be31841ee833715cd296606e80f91a8e072c0e2489586de1db43c3809f14b25a9415383451e8622545c64a5986de027c6308a591512213c5c64a8987f60fbc135898b01ba08940c284bf0056040c0a5832f15112966b248a5918492bee081802a95cf5b7c5628ce68c9714343254ac999e63adc1e181c703961a0414c951c958b0fecb614aa386aa5aea54bceb7020e071c0e58a678532052a48ec5db123922561ed83fb1a9a30941a295bb053a339c4088101912a0402486c3db1219213e19b83db0be60fec20b881124b6232c11c884f2aa9289692d803104710dbe1b78cb490c704e40a393fe8d930aac364436f813e299c676952306dd1abe409897886df28942ec836f171a31844318ce70d5e324c1d08a8d90ea4f42544d6e11a2e338c4d28c9286df5b841f78d1701ba338c1b78c9294cf18fcb248d4b2c9230941ec85d914ce00a45ef83f914d70cf4a8b4a67984a318419996490c7e0d248694a5986660fdc40f4a35812200aa512d6db17bd283676883a11413027493540938a1a024a501c0ed1d3e07f24efc187032e00aa48dc1b12b7109de1f4835502de1c2c38687eb072e0a8c13b486387b6246a357c3db06aa225c94c881119c61abc17d44bf85525472127c24d049e201a167c50b08aa189c9b8411192fe12fca8d410b8a3a177c2fd88631d82042c08882cf29f234624d8ceb7020e3b544d7d3ff28364fea4cfc6d1133e4c024d6d5cf2601267e70988c4932b2a5c585454f8bbe153a4c7d69b2e4102ae0558df292f30fdc19b841092cb0fa472649599a5604d24aac3bb055a3b1a115c3ed1b9a062c35b822a92370fdc19b89b0921b4f9cb30486f87b25e2a427c2ff072520be1fb8355140618da3fbc33306aa25523d4c0bd0dfb143c083815086f30de4a3f46d988be094a350d1fb244a120c7c4452f95922c240bf8afa89ab12bc34e84a688b7032407687a888a7114c1e4882e813f2c9404f8b14801b0564006409f88b62c2c26a809f2db6) (q (ReplayFast.packedGroup 6 0x2c2c44584b515a1222e5858d6915c22c6c2c0833701fd0b2698083e70da20b2235bd4790326553c06980d90d6e27ac04881fa908f025c51a47f38f4e080a164c8bd118a201c3f9835327e20b223efca8f165108b65b69733181106be1f481ae81df283403080ef026a32c45ed83f70bda335410083a1151e30841f58d1717121f041978847043b204cbb9420180822c82077ca0d00c21f7c44a80ef04022cbc19b80090b9e17b41d0947907ee4c0c408881924b6210411c86170c22184c07681b109fe29bc4458ed108c2167c14c89a7097e05ac553420180c228343ef80ef112a17b41ee8ec3045a0cdc1ee85cf0bda00241d0947907ee4c0c9b091ef1022204c27f925b0f9e08e430b80ed036229bc4458ed108c2167c4d3821d02d602f41008097005654741e483bb2c49167e5c2858d16e908b66d48ac681df225400486092c3a0ea42cf801f1b520d3431f822d0f0e475cbda80ef136d08b600483a9003e064c1d08609045a144cbd891a8912b00245e6833707ee296459b8ec5172e17f43e0930311ba0c6c2f588130e0e1b2c5f186c9112929661d4801f14ca55845cb47df977617b42018009194e0e843ef83a916d6107c92d8239046e03b40d88a6f193a3b44b988a5919591f7e00f8a9f0fbe301a574c4b91da12b1e00f834d06cb5ed4b1142db974e2f3a116c73507da578c4ea932f0b5a16f416d822d278a0d92553c02b012e080252cc42d0b1a43ba32cc9d50a1a16f432c44b98a3a17f422a850d013a129c21e89d3097203f427a4a2d87b23b0a506c8511865272e19e8eae91c70ac43a8893090b35ccc628485190a231944718851188218243c383dd074252a44e787070eaa477c3ad485180c22e8c620885112da3172428c8e300c221445d18c4110b20e8439a85ff18b23564a048d7725c121664e58d1710b1272e597896d87ba24862f688ba90a3238c030885091270f742e78581067a4d82428ca011746224c42848bb83862aaa449cc4107f2173c62c88930e063172449cc41075221662f68b570cd65dca428cba318822f9c6b9879f985624820bec5d107f217b4435886d24b61f3c0be4659813a19620bec617047205f49224713917612b20bec17d2e8d1c0e2c097128caf0fe42f68902801b018c006821a8a5317b492d861704725e0c49a81b9006e00c207fc5cf2f11018607f806118810f1e5fd9301190503fe03080ff18e10d7e381835e83072774a2c8f6881ff03fc2068cf30a5203fc0c183c68a5303fc5f3834d10fa09cc85944f98742064caa78859008608121e3c0610457010458541a3a8ea46c207fc0610456068c65b86090f0e08fcaca83a101fe083c3048893020e18146798eb710a20f041db83c7038e195c27f88992ca203a425c84f9271614a49df4657ae8232c469588d3108225b20d1c22b00c232dc32b801f026a068c54f84050ba21ca405c8c108caf068c54f84050bd6301cac7958d0f9a13fc28388cb193a34ac50a81348c1b1604650433585420cd46b8845d8e0e195a0d1c71316da17ac52583a10b9e272c00f8b691a561ca446888d30f3e21045b285050c1a16043028b670e3a068c22e926293972cf4ab08b6488bb11745b483a107820edc6d68b6717ee06c4b08838b030e19a2389c0e513961c4c55049cb9b1656541f682292e8204d4072860911ce1e1c1a68be70c7e475cbda80b912db1834412c581195908ae03088e1161501864b6822b00c22094b6d8c34904b08ac4b6882500c2272c1df8b4893970fec2f5822b12da30b441280612e661f045f2832f152d25b603096db00c22094115896d16c20efe083860519e63adc1db81c703961adc1df89930d0d25b664b96df07b61abc64749279a8a35b44c581850b5e296244cccf307863adc67d951d1779209641296db00c1209611588e1160108ae11580611132238c07f8a0d2db620945a98b5116b223ce3948d2b11a21e7c65f8bf6904b28341d08cf307820edc62e8d3510da57044128c5a91c7010457c4899847e0022449ca01101f0fac1ad422b80c25b6c11544b580120fdc590880f16290e1e1998b44845708ac0308387096921461f58cf315920f04bc3438787d633cc56483c1032e09841d08386896b12d40208b26901f17a43f8c3370f830f6c2e8891d1cf6132497e44b58456018425a871513b6351406e95d31ada173c0c58d470b5603e4a13889907ba203c0a6471580822b4225ac041001217ac58a84b5164108ae030822b0e2a03fe93a954f01b2034c07f471580c21c54115423f847e065c11f81cd012e07f238accf32dbe0f041db87150f822d1c61183a11b5a17a469a8c1d10da25b23e0c3dd0f821abc5a147c18bd6308425a8c148e2b173c67983b707820f741fb83330c6e204446587150f822a3c5bf47c18c6e204c1d08d348e2b041c3028eb70396249c4d086e109fe13e425c89df0d02025cb91422b80c2182438a89db1ad21f0437081071d6e1e1c7fb8301218a502c03e95cb04551f0602085cf07ee1f045758aef15d2160497647c180820fdc31b88111196249c5108b168e2b1c540208acd14422b1a38ac5d107ba0fdc0208995082e204c3e797ad2e8d166eb938b77170e166c5a046d38e5234ac4288bf6830722e420683a10306193435d93f710161c5447146af866e2b1232bcd992c3e28b22cdc50511e50b1e2e883fb1ced) (ReplayFast.packedGroup 6 0x4acc2c983a918362ae45c285d1249a31622c9c59b1422164a2cdd2b300c20ea438181348b271bc42cd85d10b264acc030871b0faa17ac4a58825180230ecac7958d080a1f3427f85071196285464d4825858e303a3eac825195d1c6e2cd92b300c2082437883a9150229c455d87f71535164e2cd86f10e364acc2c9806107c217446578c3b1802101415083550fa9164e95980610b36082437883a91502164c55e471b87521c6c09a4825983a493462d45938b2629c238dc59b0de21c6c21485d11c32307238dc6f1075210a455d459b8de22d9c37883a90b36293a378c6f125664a6403046f18de22daa381c845169d1bc695980610c520f5c1d48a5116761ef2314c3f707f62d621d4d6db0e064acc31496df07511baeac883c1039a564c2e8893502d6557c37581fc8753082403083a919c2306462a87f719550ea610486f1075232ba378c6f1085310a469547038c522e1c38196df17011c0e69588d51036225c5b346f1983a334432fc3f51a9918a695980610c5259843e78813112e197a375c09701f118a695996df0c521b4e5b48b53168628845bc466b85420ff43e943a9a56630ec1d495c08cbf003432f866b256633ccb6f83f31946300c4ab8c3c8cd70184a4f8c6c8cbf23cc0068ca91812552c63946299d6e06c43698b8e8b272aec5c585928c2b23ecae043a991f630021c3c38716ad0b6e5c19785256e03a2164c10902950abe4888d2a82630f9c1578bcd118a1b44a5b8dd0801b173c4948a0106c204c407782c90b0200340308bd4859300341b0813101de17a403086290c210036494800d290e0d84494800d03260fb409888510806082c1d080ef05b60a841d485870b021854680954f2eaa02f4164809d197118561d482db125204c4500836101de160442885e9104a0f647618ab8801b173c1b08131125203bc16d83a90b0200345008b84801b0d8409880ef0b02214449481e107d200344948a011959003631b928700190ea61b0813101de222c42842db86c204c442880ef1252222c5008581183506be45e88c724b6492c0d7400d8b9e0fe42f68631001a397a0d7c237001b496c1058239049e00320d1cdf3196104c64948a01256604c449481af03460ea493a862905b614a430a84ff0212236a16dc5cf2efe14a430841a38cbe4acc0988b97034604d416d8b4f17a90b6e43b881b0cd5068e9598929035e064c09886090cbe2e5c2e783a12bc608f43c381a30cd6204c40c925f1082184c2f582da8cd72d44532465fa56604c45dd462990da497c157cb711799023e1a1808e826324a40d78131055e49d42e4865f0cd637cc31487db0b02497c9808cce8cd7272c66a465f925249d42e483f918421c0c60d462987f25c4a157c1310c1224a40d783a103260ea4af1823d0f0e0abc2e783d90bda068c30991ef10da0d0492f83af977e2aca157c609125206bc0c9823d0f0e578c1d483a10bda173c1a88c29020221ac30981a389fe18fcbd88455055e1ac4314413192524acc0d783a103260fb41d7954f0752034c06c813106b237c404881a303f50ebe49481af290e064c1d7823d026a209444a43af925206bca43865f026a0ebc5a78cac8cbf2a7c2f686090172184c435925b119632dc2038e730eea3044b5e8b1e8a532f542c08bda849b21b431a817c848f17443be83f90a5209341c941af835e2ca40d78b45035e197c1238c1a8cc30fa43e7925f24f6086a32fcc07035f4acc0d78b37035e4acc307d73317991716b998a5e847b0e84af187350b8a1bc4375865f0e36591c3ab41af835e173c2f6823d16d60fe451f423d87ce17b4308886d0f9e497c3b4860f26c24c0465341af835e4acc5ea92b3047a06bc2c0858d14ca2f6c5e18929013a578c629850d08aa1984aa641af8cd606bc5b58b8f10de2df2335c1af12520e842cf8b85168216045c443e5867a269a0d7c23d0b9e2d240d78cad057233920d7cb770bda19ac0d7858107ca287cadb8cb0943f0424b998ca70c2e06c453782b9143d2ddeb998ab296935cccab78ccf0b023352306c60d194508f611e89290742438244ac5ed0c220ebe44a886a847b2ddc1d78b4502361df411e956f026a1604600423d985208f460a43af96ee0ebc2f6831116f9198625686730cc10ebe5bb85cf2afe1f343e785ed2b1a1df41d7811b169232b21d7c50509fe1df408d8895075e04d25bbd2b3172e4acc59b85cf2afe1f5c46492b326022f325a8c34107ea58aa5a4c58116912d06af18735168217125a4d56f02692d06997865e96534acc5cb4b1b94960fe46b348db8dea4ffa354d2a90a8a1a7c25645b7a5521aa42a241a383be16dc03e81a28e8301dcb1f45b7a6ce582403e81df0a8a004ca3d41cb9d66072c0e386190b6e041420480970d02236c3a04a599a5632a2218c431195129365268a98925324a41b084b51636548c0208a5904022b84add8b26963724a459785e90082296403385cf0c2621ac92d8df315c124a652c804104022c545708929112a22f24fdd73315d90806004820092cf4aa46f486a98d5215ea32dc65b12ce27ec32d4aef8ba217345664aebacb621b2563c473242d2a9e14b90e28b1316042c48b1a8e831d047864a8f868a0a9c1f58d0694b30d8495984b4946b1a5411246418c8218f439e4895a4b637ca445c4032e2502ae37080aa896b03bc50680610082)))) (q (q (ReplayFast.packedGroup 6 0x3dc21b8109177617b4620840304721f6c3e7821687cb101c2018c42870f2834b308c3a858f1734349424796d608b611682c70bda001c07683f90472496c4089772845b001c07680f7045a2cdc2f683f90472496c4088247148e2cfc2e689ee845b001c076822d0bda0fe411c925b10225c82116c0f71662001c084822c848f009458d400781ee0034003838707ca17441238b9314da2ffc5f885ed04cf141430a424781ee001c1c383e501ce003412385ed0a12031cac68f9f0f5a1414b878c690136099c2934509ae662a6221bcc07177617b454f80b92b190f961c380f7000e292c59e8b2d0bda0c445b2438787ca03dc1c3877d172e174470c43e5800e29dc00397a5000e0f941c383f92dba2aca1f2c38701ee001c2e28a54870f03dc1f28b3711d62d141ec8341070d0f960038a50870f173c8f7426f87ea10da123d733176908b63ef8b2a800f001c3788b6a842f301c6a98ca6800f09bc1238387000e2fb460a83f90bda1fc2003c3e5045a09bc123838707f200342cf8007042e3b1431b8cd50b96204210bcd4d18a1001e1ed83f90bda082c08d800d0b0e21641998ec50c6e35d44d38c8313f22044409850902f6496c10b88430c2e08e406080068b3f167c6328c511aa61f3492d88cb099e185c692856118b9167e7628cdd0b3e320a1c3cb45070e3abc5be46eba4b6185c46584cf1a4a15845c445cb9cc23baa123c26f07f217b41f2811b05da172c1ed82471306305444b8aab13fe20440dc80cd1449091e266824707b60fe42f68aab1a9a06c47758cd4848f0bb41fc82470c1d197e1ed865e8c1f353466e45cb84de17b411683e5001a2d145b08b7d0b961734309850116ea12e45c4860f171e4f5c39095108c1f0f641fc85ed1ace2044465860f1555197e55585611735183e2b08d2484df03dc5cb860f166d08b62e782c70bda184443b881b2ee609bc11642c781ee0b1c5cb865f17990f961f286eb0de3329cb998c068dd70f945b546d7a4b6232c5548e728d5717440bf89348b3f082c3fb824787b6225c1238810886f0f6c35543e5886e17b42cf86d707ca305460d96610f9a1f3c92d886d0c2e2d3c4fe81b1184229bc60643e5886e167c1fc83e51a9a333a1f2c3f90b3e1b5c0bf83e48daf00345fd800d2e66320a2cfcb452e4e08b413785ed0b96184c27f8b850b3e16045c4883b12fa1cd45c746ab86aa2532335c40b25d20cb439082711e8d172e43b842590361092289cafd134e05fc5ea443781ee10dc1638507a5322f5221bc00d175d0b1e07b8b3684df0fe42f683d7130908b60068b6081ef08b4206843701ee09bc27f97b1058e065445c95710c9a4df402784fb1a5a0812163c43701ce03dc13797b1001a08b420688b9022604340cc864d01360b1a227c04f0aa21d34355426f81ee10dc11692b3069a2f9c13742c7887a1544a52805684df1824866840d0c9a22e428984e52bba1b5a116c22d089e10dc07b81350c02073413793851452172c33585070a0a1eb45b782c7181519ae2e787212f51172e07b844f086e04d41378601039a4e14390822d0bd610043b988cf11aa1f3c40d8897149908b6335844f086e03dc09a826f293e08b45a38c17181212445f7422d81ee113c21b81350b9e527c137866b0b96563c3eb88c90dd608b42488b628dd73864654466b889e10dc07b8a79157a09bc529866b15691b961aa93428da706542f1936d0a9a1c649db466b8cbe2a8230ac9470c25166e1eb83431341113e21b80f70c12166c3c38615089e19ac4c48c148cd718fc335850513e119ae65383411c4d113e11483b7032a144c302864d087a026c9318551040a138c3a7844e8c2b166c07b9571017a10dc5598a77153e267c9598a848b37166c2f484372566018433582090da6252c60a861518a11b4e66e8c290dca5632335d2b30b362df45a2956116ad172e5bf956116b1166e21b92b300c229441048ac314ee185454245938026028a21bd6db01ee5b7c2c992b300c21f8c369859b184210041048061086e33543e982a11879166e1048c2319ae19ac62f4593a56601842c98d2b06aa100439488d110023adc0d8839a8b274acc030859301ee1f8c5b68209181232a43358c428b2717a407b87e325660184214835507ea0f742e785930412225c4a697830076206460b84c92dc5164e5a38b7f14422d6221bc5d1041210042f586eb0fee5e0c6a68a05017a3134309810503962d321d4c3d7158903de1d48a1101ee164c09a92b30bd210dc5f38ccf07fa166c282956125fe30022cdca7114422a6a21bc71b150103de95980610b960ea45088593026a17a42c0859b17ce03dc37880b9086d1bc61ee897481ef03dc21b459b875228442c981350b024acc5f3834d0c7e5ed48e843a98de2164c1d4859b034e04d22cdc59b25661bfc2f5871b0f3a30041ee833b15891e76609956119411c6e5f4831118951bfe60e8cd12ac2316a378c59b0b262ae22cdc5930b364acc37881350752069eac981cd1376004c0c886ff034d1bc603085810f39166e2c9859b0de2527c3d846f18b2604d42f48581256601843788061086e141466e46f18b0217a455a86e5086d166e2c9800d1226166c09a9591293e0fcc03086f12eb61ef22cdc593256616042f485cb00c20fd42cd86f1950e5ca4b60459b801a244cbad92fa8b270efc1d4c593195a) (q (ReplayFast.packedGroup 6 0x2be32c811117464c0c5ea80af10264a642f4882306be2ea2283c6590a0e04445d193031026208c5e6450795d23bac0d88baf05ae2e8a088caf10ba25d8c2f48bda81df19641ed8329000e0c641a2832f15fa105c40c88410222144c07741118cb20c6419783290a0e231425c865906320cbc0038345065218243c38507118a13fcbbf81108a0f0f6c2e889a117c503be42b835f01de14a46874329800e0c641a2832f0cb219acb6d8cf31d6e209cb6f83f3036213fc1948c41196e32c413982ae86530f842e89763134217a416b8c5e86330c640038a9717750c6618c87f10212001ca918a97097e0ca404e850d029e036c283888b2efd141e32c85d1013a0424286814f017a5d1c3eb88c90f9e21b400382a7152e0824309861124da5acc5ea92990a5a1b2c5a78baf0b52495425e86c72a9a2f22194c0070fe2548c54b8b9d000e1fc454b88c50632196408495230ba2184c436850710120fec44786e119ea0ca218cc0070fe2548c54b86590a56210c2f485eb108a0c62421c0070fe219640849523152e1744421809d0a1a053c05e97470f9e204c6948be2908719642e888c50c26227c43647f1800e2a5c5dd8007152e19643f880af0bd2203e1af8bd525322eba057c3db17462f541fb80ae8fe319640038a970a560c643f885e910a11fc632c8007152e2e8c1fb87f117990446088880f10ad044657e8be30ba221bc309977d2d120f6c10488431a4a2f342ac81112f050c6644f8318918b2f342808bc28a0f196400389630a0d227e00387cf24be50ec922926d25aa38e244ccc9d186e32b244ac40107fa310a449c3f90dcd222e4f58a6e90df0f8471f42b78ba20adc48d958490b332b425c8cb090af19ac5d7485197aa12e45ed484597ba12e45eb48438bd628545ed48279592036c44c48258bd617446bc4809a92a2ec2179c40505e51fde1eb89788fe73b446c847e7829606143efc4bf15f51bae29289d28cb3001c32c80dd1a2e0fbc11292b902d61bac656888318e11bae32c800701ba0fbc11281851ada17244c5826b0dd60f7425f802b0206052c0a6832f09fe47ba375c659000e35b42e492b91a2e249c5d7885717a919665b587df07ae1f9c59b85ed0dd62df432c850116ea148c3f946598b9e17b41eb86588dd71f9c59b87df0b9e0f5c5c787f716ae195469e8d7b170a1bac40897748fef173c2f683d7155e184c27f8b7d0a0204245ba883b0fe722ec5c447e7adb62e3cb6f842917111f7e3ef8b6107ba1f9c490835e8fcf001ca91800716c20e843d887df07ba173c2f686090f0e2e3cadd8aaf29522e2430995b128f213fc38387bb01f620ea3efc0070cd62cda330c6a501260a62157c729055d0f262ee866086e30f841b8437987920de23eac5ef104d0c7e493831e8f8723bc66e478f8c021e3a209c3d70825019e033809e85a3000416847bd8a1e5e4a20ec5d508390f961fc83e48f63036c54747ad80822bba077c55701dd1e762f68b0e8f1b173c04f471b941a30c238cc2b3000d12d61b084b486bf0d84077416782ce0d7a37fc36110a11bc60f088e0897f035425f404183c201021ccc3fd073119561fb86548dcf0f6c4ce46d387921f9a161c3330585097e2d5825e8d7b074465e466b92c60182315c5052b1657aa30bc1bb0f9e497c3e14615804642922e5c5cb1f920afc7df45cba2d231148e844d38fe6081221bc09d0fe624da03cc0790d510ade2f68aeb0c2103deaa58bd4800f0adc60382b701ee10dc00384d30a0a2a7a269c96b09a617b40658a5a8a7f17a42f68bb8800f001c21b82b70c1218fc368853f0a1244ac88c8787195a16342918c9c8a7f0adc21b86d10c7e001c0068cb10a7e06549de93632156096c638453f856e00346388703195910de65382b7856e185421b83dd182a17b429f85cd0c26141453b4437800e0adc30b84370c5619ac2e58c1b0b9a215a335c4370c2a0adc60685cd07ba17b428086598c2614fe29f88768c57003415b8bfa886f185c00382b7001a2fd42e784370b96215c6074437801a0adc5fa86150bda001c2938c0b086e303a30bc2b7184225b430a45cb832a36842e593bd087a034c4f5461581ee0adc5cb45238bfe115429186588b97065428e8229277a07fc0fe83b901a6024445f44258a022d7215bc2b7084a4c022e2cc772601149e0ca851d0da64ef215bc007056e149ca1f870701ee2f341fc85c48a4f03dc5e68527199e0fe438785c5867a237221bcd7b0b1a10dc4634527801a320a284c1951b424ef402780d31b4e27ac4cc443790825df215bc43713960ada21bccd5056e17b429342b7856e03dc00384370a1206549de80bd0b890ade07b8509056e3ac453242b7856e003407b8007086e2ebc11483bb0c06042437a866a8b8b267c5d1450981ee2f3221bc437139610dc66a8893199d10de07b800d086e109621288c888270fd420942b7801a0fd428485cb0b8a082c1ec8cd718fe27cc44b83550fee204c3f58db9056e18aa2e5c50901ee5dfc29345c58da236e2293c3d91175142607b86090a4e14222cfc3f904162d3c28b858110d620e432a958725da33bcac284b10966018c347878c8a4f1e1c746450987b22f245e7833d158910de98089cf14322ea2123c5cf0ece1c3c65642398d7a1b9c404889e845b2ec44d28bd6842f32bc94c8c72800f091c116800701da) (ReplayFast.packedGroup 6 0x70c28c891881ff068c02080c500c2059c07f8a0d0222001c5978a650b460fdc1b592fe81ff0314506816708720314506816702de2cbc0628a0d02ce173c55983370bda082c1fb8d7326060c6c07f8811103612f492d85a90ab608da0b7c5ed001a001c5728a2d146d059e0d180c500c210da062c041018a4acc29140c58a465b6c28980c502ce05bc0bd899b2ea20974597836e84bb17442f480670c2505ee0628a4282df03140b38ad0818b148c28083d7015e001c59785e91c96173c062820904ba18ac6288e4f07ee0cec408881325f623744d387fd0f9e1c34385836702f605bc48487eb017e0a8c13b425d800e02bc59785e915662a141fb886f04ba184a13bc3990ac209da062c0af000e2cbc2e78e4b07ae17a40b38a5116ae0fdc19d80c48a0302bc0038501165d148e0d1822b0bd2173c0b3852314ca2cdc3158bcc8a4725b4289c51303462cbc0038b0a8a27068c280c1670bd2173c5b58a9f0c56329a21bc5cf0a01059e0d1804102cd08ae004813482cf059c26784370456144c5768eb11629144e0b384cf0a0f0104521443782ce133c1158041086e2cbc02085cf0bd2019c4308612886f059c2678a42884b4ae4003424786822e5a0b3c22b02ce001c0208067086e35cc2128a651d622b720b3c01f026a17a4123804104560f5c1b085cf0a0e29941b5861310da21dc92f881b0ece2b843e2870717464db40b385688a0f007c09a85e904560f5c45d4247801204d42f4822b07ae1c0c45d8bd48457068c123822b099f106c0034247801214fc12384cf0a0e4f5c3908b0b107e2eea283c0410b9e2c1c56c8a390d262bca267c361000e173c2678501953e2eec62080b9136d133e9eb92b10ad21cfc0b3936c848f173c004853f048e002409a8b4f0c262a6c2828ca0848f21b492f83e3048d12e65ab951518a10f865a583e114f512d655c8341183510de521834115d910960038ad48013002400f8006816b061410786050cd219ec4dd80b50a8d106e20d81850cf60f7c00c88368837262c32683c107de08944b9924687bf18140c881850cf615544c943878bd217ac591436f95a22bb457c83e10412563c150969c86d714145e6432985c60b9434182a92e850ade1f0836104b251acbdd82b6816f02dc480431987ae36fa113d3632972089a15bc36b2f2908061ef8200849b100c1b742178a5e28ec0bac17502f22d9a100c70f0da203820bec0af040201040578b272b7605f20d1c041015e2c2c057892905e205f42f683d7015e22ec100417d815e010457092b3008202bc58596db015e01040888217034608043048787015e01043c683d70bd22be41fb899521b24bec0be85888347085cb7081a2842f02bc0208ae1049a02bc0208b0b042e01040578b15015e1c5402089fa842f392c057804115a2279437087ad042e02bc12e92ef164d093602080af022202bc0208b0b015e1eb4004804115a22c8402080af0bd2093458a825d90e2225a126c04115f2184c1fb886e842f3d8458b41a3815e12d40048d4513664b7475b417dadc20d22088c4b500c22b5a079c1ff040602440cc40ef8c9610dc35240af800e03cc1a281092a46085c07780af0bda19642e88cb702fa0274286814f107602f4088890482fb001c0be82a70bda17440d18612842f001c079834501de02bc32c852b0212085c04e850d029e02f4499824d0f99085e00380f3068a548c15380ef015e17b432c85d102fa184c65b81a390da33d44124111995a160465840f381de02bc32c80f3013a068c08882170a460c6432c80f3034602bc077809d10da09743e79661070e0fa41e48403056e0e84638421787ca32bc10b83e906be0e842c082b68223068c07980ef015e17b432c85d10222184419487cd117a107caf2926d0a6a3282194cae30dae32c2088c86b11962b8c0884319995a2d3c65841a381e603bc05785ed0cb21744295825d0c26068c3ed8823194d0976435824da4b6068e6f9885881e703bc05785ed01e6068c2ab835f02fa09720d1c659015e17b407780f3049a496c0d1425d913231c2126c5d110d6107c306861082fb1ba465341119a5632c2079c659015e03bc2f680f31882329c65b8403083e496c11b81b11dd6068a079c659015e03bc2f685d1080e310465389c9193a107c280925b099e184c5458c11111e08dc658886d01e61a3c30b40ef815e03bc0888007068a0fe432c825d000e548c176865907b617b42e8811b063209343e18a2b02fa184a126c00702120bb425f865907b617b42e8811b0d560ca412686130c2213fc74e84610836163463d441b8f6251e4015424d87f20f6c104824c86530ca4add8cd4865317b42cf8cc5155e109218cc5ed199e330c6728aaf0835044607780af000e0d141fc86590222097604e86e68223001c1a28659113e0872077c659015e097432b80ef199e160494c835f190503be32c811109fe0fe42f687c1065e03ba12ec0af0222196412e84b90632133466a43198cb202bc088825d013a0fe42f686590f820cbc449425d9da20ca43e1831919060fe41ed85ed197621bc12e8cd51dd606c4555432987b6174418c8cbb18a21954b9085871022133c66a431990e25c82088c6590bda1744309887710365dca077c3f90cb20f6c2f685d12dda55ecbc140af86522eec194800706320d14197865901de141c0578557101d))) (q (ReplayFast.packedGroup 6 0x3204ab08bf8818b001c00680c500b20102062c00715222eb463783dd003d02d60038c92801b003407f87090bc22f9c6a78ea7016a091462080c504520654ab883b70486529c059937d089e1932062c3a918b502d607f85e1001a03145f3834d0e1e14ac2ab8133048200fc0c883df016a4352122c0ff001a3a9c062824504ce2f9ca0a85e11a9e04cc12e83a919a22aecab08c1c84cf09140628be72d810916062800d01fe0914a0a85e11a9e04cc656825d84520654ab883b7294e3b9c3268205009e1d342a8424581fe00346bd88bd11961c3c28b852b018a155c7538133048205ac4e385831a56327a120c5e1026600fc1a694150bf608349429247294e0edc12182410c9a1f1c26e804d0a8e556446f422ba86a135c0d1c3b71d7903fe00380ff187e0fd454183e3001a106c5f58341189e1764a99417d800e336cb0d8c2681ff001c00680ff02f6001c1fb938f117206c4076804106765b0420988110fea1ff493787211cd61b841828ce32572309207fc0ff001905ee68a8040822f35ec03340ff800e329454e956108363012062c41b001b031400680ff02224ae45c8834d1746065494280bd257229947278ded203e204c1618b968223001c5ef40ff818a003407f8ea715fa044452b8b9f0b462692088c00d02220314727881324be35ec5ea4111818a299207fc00715b62f4c5d08a630e1e175419d9518818b03fc062800d07c6044475392b917ce0d3486783f9082e204436b8c648223001c63080ff818a003407f92b9069a2f9c0ca9285017a0f8c00f8ea707f2082c867901f082e204440986d7058629e207fc5f107c63b0c00392b92ae229d405e899f156103161f1800d018a03fc00f8ea707f2082c1a184171022204c127925f1af6316c4a98c4a81ff023c00680c50be20f8c76140c5818a03fc540870f0baa35ec461884b0a2e04cc53e8a7f0b065ab207fcab9048a0032062c007001a2adc1228a828173082c1f18355076a38ca005c5d50e1e1304261800b127500366208bbb153e03c403080af17ce0d3405c9571180e18fc0068ca681732f9c6038cad05421c3c6b88ca6815f17841f792b9248e05ac6568517026632742c189c6811f001c6304067800e338a030c007196901060038abe803f17c4761400d8da24f147ff4009876e135a003c0092566023c020800d1252182405780610bd2007c1f580c50f0e019c00380b907f6240c1ad85288173019c5dd400780ce001c59b4067808224a4033808f818a2f8c0208929015e031404780b90efa2b0a05cc0c5196d023e0208929015e001c0628a5316722db41ee83431d562dfa020c1a300820bc4020871900c202e407f808f18e103fe0208a92817301040628c968083068c07f80b9022e04444a580411629044605c850681ff05ec05cc11101fe05f403084291296174403085e9018a02e4309886b119629620bec22b01ff04442e880610bd2031419680fe82230184088817d000e173c2f488eb11ce184a0bec00714a105ee003804104cd05be15b90a6822f01040038ad082230c6c003c0c50de2044400381170bd605bc5768311162905be088811b165e045c00380092b764acc5704117818a2c9c003c111022e05bc003817b00c21c64047400782f6002400380350b9e0dac2cd417b8012001c01a8bba82df045c0048007006a03145f141178222173c03095bb00c2070c48c850502f504460d18a430012001c01a8a6501fe019eadd8061800e02bc5974009818a1bc4004811702de019c50d811b0bd6019c08880610f3e184c43687cf09720f820b7c06703462a1208bc0670222133c57c4067818a1bc4004811100c205f413b825d1032210447c816f00ce22ac08b8acc82df05f408d8067001210142f5811100c21c640038b2f0b9e09dc19d825d02de5cac73d876310221414385870d0e4e232c08b87750dc64ecc446892d10f109de033817d022201840048b6b1296329a0bec06700120444030827707c6173c20285eb018a05f451e8a331472107c3e0820905e624d41b389be84ef0024057822b800e2cbc2148a9e80cf0444267822b023600242f5811100c22c2c033816f0b9a2c52115c1110346133c51c822b0852002606286f104ee03140be8009026a17a42e782c706360cb63158cdc863703145c742c7818a05f407f4267858e03140be800915a62c5c522838704cd0b1e06285d10b9a2dfa13bc277084a0314593427782220184062817d001204d43818ce482df0fdc48341118346044208bc209080a17a419d8e4f0ec6045c40987230e4e15647b095970dc602fe92f87cf07d224cc9368e630c6a02fc332863a822304440048bdb018a2f8c0b7836b174610145e685cd0e52304212ec3d70f8905be532811182de1bfc1af8111058e56ec0bdc0c519b904460b7811106bd05be2f6820b02de05ec506879f0b9e0f8c309886d24be1d9c3b4870d0e1609742038c11111e18d434786b9113509760628c6482f7002402080c512ba0b1c07887db0fc2497c46985cf026a33746418b1513f23674aaa83e30e321c8c39386e30ece1da4386898682df002455e8111ab7603fe56180c5818a24a408880fe82cf1bd4205953882231d74006840b28060a9c95893d70dea0e84399873f27ee1914196940f1bd2080a062c1a3018a044400382f082232cbc0628a9301fe03142e78e4b175e) (q (ReplayFast.packedGroup 6 0x1c5f08bdf0f3a02d42ed83db041214acbb98aab00765e0c4df88111026030c06684c30e0e1c2c92d824f10721f3c92f8e3102b6579476d80630f360d9c0b7855b0a3503de0038cec819f001c5c680b1aa3e068c0dd80b104120f6464b80f717c653341fa8c6519ba0d5419982a1019e1b44a5540f787f2183a058c1a3037622bc05885f70a1e1b6c0e08131299a03dc5e64131826226b4628413187f608241ec82b306660a8409887d3048907064d68c828163070417685ef07f608242ee86312e66496c4658e73163e34dcaaa87270ac620e4058823883830fec159863106921b5c19e90ce83772e3c5c482010722172428785f70db60f645b0820b0bde24e45be8b850da24c0428b8961117a231c40686e124b6232c25884b3248634dc07687270e4608ec0e081bb0ac210bc2e2420184022cda0d1c1a30482323c2fb850f0db64a6466f42578a1e0e4408493fb2486192c0a980912835091e1ed8baf0bba06bc73142418346090412381331851091e1ed8133299a1abc5f64245a99a1abc6284241834609042668be28483068c12084cd06aa54d4a768bd4848356ec5d741a3834608040998b42840353345c78b6116ae0cdc1d441a397122cdc5b08aa3171d05f61e684230009002e0bf85171af622f446388392496002ca6741338a1e209a065c027026a032c7538035003204cc0d3852715260d1c56183fb1566299455c85d9177e0d5410588bd134a0ad410040cb800e2afc01ac027026a083401a85e3030250fa057c027026a564c0d19590806b009400c8027026a00d4753873527ae05f201ac0070032009468a85e1261e13fc0998ca7180e032c2688cad085a3272012c0350266009c09a8527034e00640128b971d622f32012c035003218fc09983dd1d4e16840128c29015e32242dc8bf317ea045e21690f2815f306ca548d7a804b0064012881324be3ac46678d7b078d00d60038027026a006405781a7046a1cd4ab7803515b624ac08b4235800e345208bc007082e204c92f81171925060641983a682fb001c43f417b89be10fa02ac46500aa05ec350847f240105ee24596e482573d5c8d4812b1f8500d601a80071dbd02be00385a6806b001c54e8a7506662a0a010c0210dd500661f78027026a0834114898b015e0a9c01a85f50bc2095c7538621248e006400d81cf13d205ac01f823502fa319c1f9872102f61b84376877b030209041a18747218d09060ca81c58ee22ab4467419598e6220c6574181806a095c0138135039e17d42f08621131602bc00c801b13d205f40bd86e10e4208341f782a7007e08d41f9924702d63a9c1148a93056e099c3b84035800e02bc013813503021cd41f78229006a1c8468a800715222b045318ab712ee34da0c0c027026a02bc4c5817d9cda36944f58a0f005502be20d80ae81c7001c5418a9d066e05f2057c027026a02bc39a840f01c505f60038a9115062a74b608ab681c7009c09a80af0e6a0fbc10680ff0bc2095c00d80e326a605ee0e785fd0c42118414987470b7a57dc27e40ff800e05ea057c027026a270405785fd05b2221c2d685751b56138c1f7822503e6493c52e8040815f009c09a898b07de06044f5857b2b1236ac923846100b101ce00393a080b306440c281c4804f001c006956300b2001c0069563157d0036039817d1d4e009c00692b3175e16e431f8c9722321b5c45e83c680e705f40068017004e2ebc75395bb192d009e0be950702fa178400680730e9a02bc4aa8351004e065411495710aa20edca53804f26923c32013c17d015e0904753802701fe091c12240ff858605f2013ccb707ea2b0c1a18026815f05f42f0800d002e0fbc95c924702d603fc057424584ce34aa07fcaa311062f52057c17d0bc20fbc923816b25723a9c178407382fa00342ab80732566091407f825d015e05ac16340af815e4a12163c3a9110612d2123caa3048e0ea2122c1952ae202bea5380ae81ff00340be92b300e63a9c2f08cb7044e0d441eb80ff048902be94281ff2e9e077a03bc5fb110901ce0be8ea70bc2003400b83ef04ae4ae4923816b00ee01cc03780af07ea0bc416386e1064e0cbc1d442c78bde1dd4467925f1af62a8c5ea40af815e05f2161cea7196e0976ae78b0c80ef05f495c85e107de491c0b58257001a005c753820300ee097419783a907ea009e013822c84bb0fd40d887410dc20bc42f7877511a22004b3f407782fa095c101807d25720b0c2d0924f1d4e32dc03b82d307c645543a582c70bb232b4387825c858f14c4650407782fa095c03b800d054e58cc3a083f30dc20b1a178c88319c90b1e0be92b91d4e32dc2f78775119e497c58642c3826605f215bc883157509de2988cac84cf233c92f8d7b157109166aa8b9884834acc006417d800e324c030800d2566001c5ef83e301ff17c445d40c59c6658a41cb400d818a558c0068c33018a558c00680ff0e122a4c5fd9561190503fe07f80c52ac600340be8baf11ee31c20bec0c52ac6003454940ff818a3a9cab1800d18e62a5407f870917fa558464240ff87ba0314753800d2ac62a5400f8bb0818b001c00680c50e362a0c072c00700b1031606280ff0742553c0729275017a172427c8241048a11741ee833b02fa0976ae78766848b001c6528335180909060038a9d1562267c53a40ff800e03140068a910836) (ReplayFast.packedGroup 6 0x99443a84270ea21ad48f48571085e475c8de91c723b2410c8e986670a661e5202bc1f70392073c14c81f50fca0b9402b85710cf2502495e91e70e6a02d2016c02d00b30e84036402d835603cc2fe84bf0a1a07f4016846109b2138c0c4819900b2179401f8118805b03cc016850d0bfa15dc29281af048e0b9409d89a2848f15c44eb82b0835f17f42bb85250af606bc14c82c9050506be2fe85770b5a35b42e085bf0b7a53f40fe81032caa55dc1f5928b062e542a02bc29900560b946c48056805b03cc2fe81af003600b416e92f1029506be07985fd031207f4b82976d29fa01440d685ad1ad9062623084e314cd00b607984bf005a00ac02881fc805b00b41e881ab0bfa14940d78189030a1794bb684d90b8d06be07981fc835703cc25f815502a6036c06e8103005600b40d583d103fa14940c485e5191506ae07981530212055416e80db097e040c01586eb10ea080415840f38bfa12fc04e8091108e51e4292806d0b6e08040799675122e196a079c09d097e211ca3c80912786025c292879300da557c1dc883106f20b8c2a88259035d03ae25f809713d6211c292976d255212fc04b89eb01e6211c292976d03fe09ac2f28201012200b44ee80010b8e03ac27383270355080633f8da4835f09ac196806706e200320d5c42f218d03ae2928189086a17942b6976c817f07dc45f40b58f0e15f201ec535007a4b441d4402589024a8c40e400d98e202d400685df017e323ca9d8429192d003605f8c8f1912003464b8517004a2c042c287d4801b00345d780b50f0a03ac206875d004a2c0405f8c8f0b0a17ec9c795d52da205740d58b6102ee40a20d5c5fb0bc2188c26d890e817f02d405f82d918e206ac5b0802516020fd44dc41ab860a02fe05a8785016a00345d780bf16c231c401285e126e217ec44b881324be0f1c92781ab163a15dc2719434817f325c2008c71004a2c0405a842113720b0c4094025816a00345d78025152609745b082f318e1009601282c716c10096638800d175e0854b6f80c2801b08045b0820b016a26ac63883f907b6091c1788c8f0be21e1464b85dd004a322428b8439160206bc549800d003e247caaa87270e460d0c20b89531cf6204440986b9017e20e221cc5f1036a23d2012c0b5048e1e1464b820105e2323c2f88c7107f22d844d5852b004a2c040da8cfd29ba1f6c3f0925f11a6398c936952d0d721bec332885285b354fc644424788722a4c1008b6118e2117416c8c8f18e208041238c7108722a4c16c8c8f07f202d429b858f1d4230ca16cc439152631c42278c9708ca3a6c16c446598e210e4549820108ba2d82227c5f108722a4c638820116c2113c22ec7db0f9e5454641444f88722a4ca16869a887353cc05a4437878659dc0e04007800e2b6a217c007178901b6003806c813f001c04f4425800e2392211c0072d6d107e0038ade8837001c43d43e1800e59221efc0072bad0f660038820879b001c57b43b5800e288a1d4c0070b2d0e9e0038cc08733001c62b4387800e339a1b7c00718dd0dae0038b2486cf001c612435f800e2dca1adc00716bd0d1e0038b548683001c61f4335800e3362196c00717190c6e0038cc68303060493042018402325c1638b0104d231c2188d25b1022382a182c00719f2324a100c007192617843c2820126d62a4a100c007192631c41638b0103660f741fc8201191e14dc619833b01e25152100c007060a32246498c71058e2c043c283dd07f2007c3778c330e420802182cc71058e2c041ee8305191e0d0c4fb4305800e324c2fc87850bc218743ae820d0e6a3bac26f8e08846f101c2f98991119e1f6c69b82370e4213aa178c007192631c43c28247992e091c54988f705b326ac1a189531905091e5b083db1906213cb998c3317f60d14080890a835f0b1c0618c70804b0bc4003852b03c2324c4d58a93060a2ebc01281350be2009c5b08c7107f20f6c3c28247192e177448f81af1d7e1c9c391926d0fba5552012cc71000e147464985f5060a2ebc54985df0a5607841fc802516c20f6c3c28c970bba17cc16c4305800e324c2ef933b0f1e04d40138b6118e22a4c179d2b31866124464142f1800e53b464942d9835e355c3e68efe858f0b1c0038c9304ba2a4a163c0072a92324a161c9911911003663888d30fc25ddc580800d15262d842eb8ebe856f01bc76b42b59e721e6488f42ad816604dcb42426787f6361212ec5e124ea00d2127c73b2ad909163af876104a509068ef871e84770f6c9f395fa8473142c96041cb8f0a072c100c40b2959072e397956483830edca3441bb80ea118a0b7c00721c23ca4830820303ce027a0adc5e11b99002e2ee8209001504160618060818b070c92d87fd0189030e00380b101862e3467384cd17bd0336199954681875b6c00380cd0162320400380b101862e3494c8ce2819b001c06180b1171a339c6498ced19c6176410485ef0015030e00380c3016201b40668bdf171a339c3c38ced0f3a197c88f40cd800e0f740668cd30d5e336a067c007190103360038105189d030e00380b1019e030c1fa85db07b601b475b8a97256606c4066815b184e2884631415b82b61b44535415b800e1b9460f4131a2e24aa48d341058812041430c81cb12c6217c0a585b50b560ab45d240cd800e325464689ad0d5e2fe44b1871a8187))))) (q (q (q (ReplayFast.packedGroup 6 0xcd4af295fb02d6018c6674237846e3354063809f037e00dc19a878519ba0fec72b85dd0482003473b832f0676305462883eb252e5702120ccd50e521d8a11bc3db018e027c19a8cd5036e2c2466782370b163a0465d4237837e00dc063809f07b6335436087cb154906fe0df8cdd07f6031c04f83352a922df411b89b9199d08de19a954916fa0f6c063809f0a1e06fc66e85df26762f3411b857f19a908de11b8334837f0cd42878335037e34ec66741cb9322204a0dfc3350f0a06fc6818b7c837f031c04f81bf179a0cd40d983db24a2164411c8cba837f06fc79d8334837f031c04f833519aa06dc0df8ccf039610ec5be83dd1611072e063809f19aa16140db8322837f0cd4065c7850bf2532a063c0c7001a0cd40658ea716fa09041ca40cb994e031c00683e319ba0fec20a88111026497c6bd8ccf037e2df495c8c150196142414e8cd4837f329c66e80c7001a0fec1f184151026497c6bd81bf199d031e1d090e1066a558c5be83a1194e031c66e819f0572090466740c7994e0cd4ab18b7d0bba0fa41d083f50482333c141841110261f3c92f95e5126605ac15285350a6602f401b876b018e1b2c60a8ddb10161b1c0e5834f2349067e2ee83fb1a5226fc409870724be067a15cc3350f0a0f243058cdc854b05ac1d090e1126e14cc4de4283854a0cd419783370c5a31441f594cd131e2f32120cca716fa06fe1418241065e0cd41ed83a11da21c7476785dd19aa0a743e681bf054b0d0c01b4283866a177c1fa83db0822204414e8cd50a3a2924120c00d06aa09041418bcc853b232c92d83351be62f342fd82c31a563372141c3350bbe54ec66e96bb046e3352120c3f5066a17ec1618cdd2d12225c6958813132233520dfc511126e0274a6f41b9a6a65184a38895b10c60dda0cfc2410eb500de54f803714ca01040dc881324be06fc0068d7b15720a0c528829d157a042c0cf8a8517ce0d3453b8ded105d0a7654f8041006e29942fd81b91026497c0df800d1af62ae4161842915850a0e02081b91026497c0df800d1af62ae42ef87cf1022232c01b8a650bf63bfc55e82c31a562b0a0dfc1b91026497c1d781b91022232c01b8a65008206fc5288283158634ac4e88abc837f2a7c1fa83eb0372204c92f87cf1022232c020803714ca00ec49986cb017a375c1318261037e290cafd8ab90bbe3bfc55e8d2b15861e144c641bf874201dc93941b9808200dc53285fb03722b0c3c2840d12e21e020dccaff153d06362f08027031900de0dc8a51006e2a7a0dcca9f037e290c0dc83610032032c53b41bf837206fc55e8f3d153d06fe0df8a9e843b0bbc58241bf837206cc1aa83e300822cd414e8ac3102214dc17d8a84837300340208a9f0372558c01b8a508373290c1178041037e2b0c3c2821d03b206e210ec041148606fc5618537150a1e1454f834f066e09cc47490b2837f09a454f41b994862af40da907080c71c74bd040378bba0fa447883f9043a06fc20b95191cf62044409866524b6232c3e789332bca00dc0dc8ac30be61dccaaa8e73163e1a3c37d86b900c60564056879683730fe41f4821d037e105c408925b001a06e41528df315790a961f4841710261f3c2ee95190e0e01044c88ab92bf6290c1d088ec843b010494c8ab9112e13344098991026906fe19785dd07d2003410e87cf24be24cc3b480bd057e1b2c53b928f066e2a120dcc04103721e1456141b98bba0fa44788407153e0be420b8e7b1022204c92d88cb0f9e39cc58f9555126657940dc81bf07260ae405686b9006e0bfc15242f987122ae494c800d153e5e9419783eb2e42263c40882f915090e2602082372b762af21bcc2990f450cae8c792050602401a182c50f06090c5e28796df060b26c41c841918f4a17ec2f083ad032203e471b42f39b121cb2178c5fb05c7143c36d42d98bf624ba161c78529950a0eab1843a84af095c5cb8c2106ce0a0c5a28d09180e1e1416142c99a5626d446a4283980e0a0c163c7cf10261082141cc2106ce0a0c00692991836177ca9d82c3885230a2141c257172e3054af2816b042a0d9caf5882b299a2fb41418c1b02ee2bb41d096c706922172141d4ed06cd095e61085f105062d1460383db04ae33c457642578586301c1fc8283168a0f6c61083671be6496c408897908222fb41a1825714ed0b0e610836706a20b0c31287852b7630a2161c50f06cd0a0e6038c2107f20a0c53b802715da0c4467e4283aa920d9a132c51d0bea177c3c28735106a0cac7758e090d460f1436f959d0d1909666d5849926e1073e0b58882835f106c02041ab81ca01020cbc7b912490636a698abc831330a43688cdc829706345e6413b968a1b445be41199706379a082c0c3074502d61f5926d1cc61c1c36583890d92224202cc05325b1015e05a8057152e016407540f3897e2824286893713be065c22c8713042502d60368d1700b202d43c396db01d704441968387099a018205ac02d21d1016601684bf0bfa016457380b5108e51e403680ea816b00b41018059805a12fc4f5809700b201b40cb820480b312fc01681cf13d6025c06d81c90cc2052c084820500a20b942b892bd13ae109a016c02d00b20e840828057931609ac06e83ef0fce0892016c5fd097e078401681cf03ee07d44f581c905320164330815502960624084805725aa) (q (ReplayFast.packedGroup 6 0x20c00596430c061d7409980a901aa0dfc1f5831b087e0bdca5e814705d20f0c1e7816109b6150a06ad4b52db6180c79490e103ce418413d81d92576047c230831b23d2282a041c001026602a4a848083070a0dfc06a87870f750356099800101060dfc13182d51ada002cb6d86c901aa07640b740d58df2097a041cd6d0266000425f869501525424005808302de01f4a5a96db056207648f4825e8107037400084bf02661a54081814d1ada16bc2d585ad0316574ca8483eb0152002c1a280d51a8e0a4c09c80832816542c27e4083810613840b083c3048e0ba20b0c7830e8e1e0209cc787083e41c206ac001097e04cc34a81031ada16bc2d5818b01ba574c05483eb00160d1403e807f09fa0354b6d8bb305020ba206ac2b123d2097c1a5400182660faca7a80f303ba04cc1f580a900160004b7c80d5028e1c741c7855107823944679937b2809035605496f901aa0fac005871d071e058c0ec8ed524c103561f58cf3020e0f040a6871d1d49000607981dd02660fac054800b068a04e400082d305aa0b2c223826304c20dcc06a814d020e1f7c108816507a6103c0ec86030d920e04af186d90ae9035600583450a1e035428780a90ea21e1cb6d86c906960c6caf186d9087d04e61f580a900160d1409c850f1b22179406a87510f0e00fc3a696db071e0d2c18d83cb02f5035644e80d48273002c1a281390c4a21a406a413987d6002c1a2874d071e0f041ac8cf32c2e0d2c0ea8461096d04ce005806d2a1217dc28786db03520e8c0ee40a980160d1428680a900da54242fb86250db6027c0d481dd0ea2154c256946b2816057a054c1332f3a16cc28692c1097e0d144348139029a041c081840f0152057e47191b0815302a4168413982665e742d985b10a1a4b0431283eb097e0d1406d82cd05a604e443188b326a6116422482991bce12bc20787512b6a50a2099c3eb0a1a12fc005834502660b4c09c815f2db621a43c3893082bf21a48d882b10e9225f41a5841f20be3c64143905c826714340a68107020628d4099817f2576057c1bf88e282bf418420f968b23be370a099c17f026607749e883cc826705fc06a87512d1603aa079c82901e6078c0f4906881e73cc40f28f1881ab40c479c911f218a07a413983cc81630dfc4984051af3a16b4288856b0c49002e02b813302c2015ca84815f01aa0d14079800d0a22189406380510ea25a2c0588cb1195a2dac5dd85f10015014628886252f3a16c42d685f7053a0814101815d044606b40a6805300a205fcaa684af01621d2c13b40f382c203541d080f282ff502cb9e84ac82c30d1406a815f00ae042c0b08cad193a10b4a848b6b1882065443a827302fe00346c881871e96143c244918c82ff05fc0d1903920763c4c973848d2079068e97990b6832b0d140af80570216058465685d3193a10b4a848b6b188232c42c18517060a2eec0c3800d02fe14ec42487fd080609ccb3141878742068a0b0c0572a12057c06a8345065e061c0b08c59170a0fdc1d0820502d63dba0b0c057032a0c140e2815f030e0d1406a80571b220654085832f15e205845e18bdb085a160c87741c5832a061c0af8057021654245c48b750742160c0d1c42d1b22476a0cac18700ae54240af80d5068a0cbc11f810b1b2206540d18b7516ae10b41d08875145d068e11f810b032a2bc40b08bc3085a0e8486d416187b6174c0b08416832b2bc46618c59170a247442d83db0bb6502c20b881324be1da413984cb216d061e02b950902be03541a2832f01860034b6f83d715e2042c0c38bd5170a105c2ed81619022204c92d87cf0a1e05820c3c345065e015ca8480c32dbe003457889a482c30fe4ba3821b017a05ac501814c82bf057c2ef805682bf0e4402b40d580ae04f40a18149013a025c048829d0ef2211c06a81990bbe148418640d5827a052402b80d5068a08dc04b809d0286015c221813d02920a743bc884705060574a1a815f02c2061c108862501aa09ac1a2832f0566103c168819503462bf42fa85790e4219fc39f87310e6e1a0c129896929021b841ea92530ee2003400e8b7f253233420cac143027a052402b829d0ef2211c141815d068a035404e8161030e05ac0488895032a09942fa85790e4225a437081c4850704f402b8149012202740a1828303fe025c14e877913d6099214ec5af24d10a0e312809d01221d1c0fb824104cb22cca0d8968848336ac98742378502490a06ac05702924b0205dc2a901aa02ec25d86dc83e30f841b3863f066245e2085cca7003f007c006823716fa090466e810b1ad2333a085c0c7013e042cb138cd4803f06fc01b81f118a2042c66a8335046e2df4063809f07ae007c5e6843b2d0233720f8c1f102163354063809f037e00dc188977684830cd411b8b7d07ba042c66a80c7013e10ec2bf8bcc83e34acc5e6410b866a042c66e81f10a6e31420f8c1bf006e0cec19a823716fa07c40858cdd04822f3407880c709de027a120c20d0a3a17843da840d282a13749c0410b83e208dc5be833507f609045e68d690216003462883d7129e0d544088a2705f909060f8851d066a17d4751972083e3333c19a823716fa1784063809f037e00dc1d5800d112e20543e48dcd02d607c4bce8cba846f08dc10a80c7013e0cd4120800d1cae3374132839484830b1c11b80c7013e) (ReplayFast.packedGroup 6 0xf74a4f81110802015c20a8811074201b40804057818a04c4047816f02c60c1c08b803700c2015c014840b00020d9c036832f0eba05d4196820d03260fb4aa786b703f6034c03e811882eb0fd4b6e81be82df01840628117006e04c40478057005204441fa800106ce0f9c036832f0286553c0b7416380c2031408b80370262023c02b802902220fd4000836707ce01b4197816302df05bc1964163800201b4aa783e10c7e455c76e828e8263045c01b80c500020bb41a4401586ce042c1f08014818b031408bc11b00c20fd40728035065a03fe765801e818b01841fa8057006e0f74062800d01fe0cb408b8163022204c40b7c4111022204c92d87cf1be657941c3816b047904c6030803703c203fc1968117011e0f74712827312f2542ca6487651ff204c440991af235a3d5c3e78479290a24ca0b1d6db00ad045e02b96db01fe044419680c5001a018408b833d06ce0fac4c7411780c2023c199816281ff03140068d171ad2553c033810b07c218fc06c8d310636110c08b40c580c20f741fa805706aa03fc196814706ce059445e88c311921fe440d84130c6e023c20580290222082c403829f1b6a0314383870f070e50fc033414781ba5b841f78225039e019a07fc061041209bc0b1405781ee015c1c38d2b11aa206c44b806080af03dc2008057011e03fca4f8111041617cc030878707ba051c35b8a89001a01b41b383552366059445e88c31196201c3fc952d1b6a1c84b344165a60206fa0a3c061033e0cb202bc14700ae0cc41b34057828e015c19c803682c7015c1b3414780c2000c07b8401046a00dc02b83670542051c35b800d07c20b120a3c06107ba0444200832d072618c2068c06107f20e1c006832d01861774bcf836a817f497c980810a8163051c04f40ad812202fa054c0a9016202b40688f7e82c3177ca2494ca8273042409c41478352077209cc50f02a104ce086883c8227085c0ba8b5a821b19b402997a0819f177c9a5407396ea327466183f50475000e0678113021a08d43ae80612ade000c1fa8073001a269403341258f7e03240cb40cf82260434959812506b61c6c1b7813307d20fdc20888130f9e545406741258116027c092806107ea3952092c08b2566043409241338e360cec1b74125868e0e8c5464113821601040308107021a022c089809e823f041c75b85a502a1044e00683f513da2f040338a07065904360d5811f035601841fa89db065a0f8401d40e385da0d240f840258a660092045d5930116073410181ff008a043434386eb0d76044c0cc81a72dbe5eba045c1cd2dbe527c30083a1024a4e146d5896f01c6527cb6f83a1039a180409293851b5625bc0d38da50cd2035cac883f31b8615ecac984e310ea0f7c0a38061011604cc09c82730e35051e1a3835f04e604e685e90bb08f642da045c90d02660c641cc808b102e09cc3f490bd2176121c14d4133884a0d7c48683a6824b1d1c0e69593024a534c31285ad09c65db2092c7472dbe06ba08fc4bf020e00046798eb7078607440e9837b2a1a299a07ac3eb05ca114c17040d1816211c47c740b1815202b4243846f1f0102b62458489158d02a635f9715091a11dc908408d8b5a51ca041c3b72a49019600e810a80b31b1c1c7800b8cf20162003c13d27f6342c9ff400180160d140008149028604f400385f7053a22cc4b486db013e1b84032808304fa3adc679824305024d4c1e18cff05d2011c35e801d194232a43bb8ca28107001c1c880650016027c0008149027a25a4a848143068a22cc31285ad0bee1b6c041878505024d4c67f801c81072ed46508c3916ca100c21c83e92bf2328c3e687851aae32a2032c001027a001c4b486e102920e442e495090286002c19780650216189404f85f70db6020c1ed96a30832204c3e7925f0f2205ac41196b30ece437c00686cb0e0e39441f596fd0039020e20c881111962cdcaaa8785171d0196000813d000e25a40a488b30c4a002c04f85f70db60a74a848143010a0d14197827d1d6e33cc121828126a60fd40d883c107860ba467f804704da1af49848d8f003a00141ee8417102a1f2403281eb03de05dc2c28b7880cb332c3948cd0800f000409e8143029202141a2832f0566046c0418007045e09f475b87650f0e06c40468fbb218a44547fb841900ca02b4409881501ea0f7492f87c90f6625fc0f587af01a102363b295e10681001e1a2808f00c200040a48143027a01b404680832eea204c3e78345000e04f40a4832d137257940b580a927f64fe45bd896500cd02a61a28007065a01b409e8143065e2dec03395190e0e5d7c03a83eb2a3200ec38386cb0aa21b4c24a87d0811b0fac25f8d6d044a1a5403a93fa8107002c04f40018016027c046850f0c4a1e1404683910a1e189409980a9068a00043a8849d1c2e189c0dc949280030d14046850f07220004041800b0bee1b6cb2180b1026658241bf82b081ab0fe47b740b1a8162334313408d8106000409980a900160d1406a837f070602343c380b10afa4fa43a940b18f0e5324058408d826600041a2800b0152020c06a837f07d6180c08f91e90ea224543bf81250d6a275c1e1867305d2051c18d87d9011a5e3c798411f868a0004041800b026602a406a837f023e4b6c158411f826600041a2800b0152020c06a837f023e502c158411f8002))) (q (ReplayFast.packedGroup 6 0x716281801c837f11fc00e41b988fa00720d7c489003906b62c5801c8353160c00e41a788f200720d1c4770039067e23a801c833311cc00e419788e200720cac46f0039064e236801c832311ac00e418788d200720c2c467003905fe246801c82fb122c00e417b890e00720a4c5d30b89001e0a4800682eb00041bc4173863a0bca0b7c1850321034634e80d0800753cc001416d8236097201ac11b0069059e1fa889482cb0fac5ec4163848a37d20a3c095042505062f09285008a220208bcbdb024a2e2408b8cb0826311ec00e412b995a003494c8b6a824b399400a4119869200041a74117802a1e1495883db002a06cc08b81190a16143c085801d006e0d0c092411987b600542fc87851e0631646af8a1d18ba164405b89d50039045e00a878507b606cc1ff8337073e25e41398721102219443fa82fb0dc239d2089c5910039044633a92f6820305f468640f792462daa044c089003903d63d381dc818304ac0608f0481e70d0c19c8c4081e308140ee809e811f07f4047401b8026006c052405580aa12bc00e40eb898a042a071c6330f79038603a84d9019e118a068c49725c903360f08112818b1edc0628fbd057a3f52062c2bb057e4592060c12f02523f32054c4ad01520072039c43f003901b6216801d993a01b400a801d0f0a31246818072810f143c00a406d803a007e31c8014803b332400f801d1819007e03680c0803b005400f8b7500ce030400e809f014e031404380c787463ca2062c015003e2dd4033809f07ba007444b881111962cd4695813513a22f0a00fc0c107ba2a9406088130f9e545400f40c1803a00da05cc34f002e0d4200ec0150a1e06fc3b680b9002a03045e1801d0721030618b801481732c4c05c8269178502e61fd80150bf61b6c6618f0f001a589c66289db13722dd200ec08d0b5617842ef8b7501725ccc6068cc319924a646ab800d0f9a22f43f989331cc602f4365801c81733324add8cc4816f16b4bd940b58bea284a047c0f3013d01ce19b8785011e027c2fc94cb00e5023e3c289e70f0a3a9c5ba83f729e6031c5e180372a2a03c43e6925b27da08cc2b3813480cf542400cd563003101862fa808d0281015e22297b9088500b61538166805309cc29e8805159d005600a802d06d6015c0478067006e018401480f72d02190c1c3402980ae023c03380370052018608880b5002a01841eb802d06d62cd407b40b580ae023c00a806107ae00b41b5956f0afe0e1a033c057011e005403083d707ea00b41b5894f10221ff40338111166a3444a9480f680cf0184033836700db3ac4085406780ae023c2048061005a0dac00a83f500060e1cb4080f70c0e39544f6832d0b32019a02bc06100da015c088406d802a0f5c1fa802d06d60d5410e405780c2000c00a802d06d60e1c0db82d6802b0034072803700c20f740368015070e015c016836b0afe5b6c088401580c2225c05b80e5006e01841ee802d06d60fd44088813102a496c3e7925f0f92000c08881b3260a08cc2ce80ed2ade023c17d83530e6a005403395fb065a0fb405a81ed02d64f041c540b5805a0dac2c88c6b06350056af1961d05d60cb405a8014816f01841ee802d01720daa036c00d00c20f74016836b00da0e1c05b80b981ee2cd405c40b7816e02e60018110816f00b405c832d00c20fd4072803706d606cc05b889700022044409925b0f9e08ccafd95e5126603b4033816b017a054407a850d2df102e603080e5006e276c05b80dd1cce019c44b8811021601841fa802d06d61cd40008111036617fc1ee925b0fea08cc076956f10ea023c217827305f641dc1d8937b06061b843c189c503820c6ca028591085a0caa05bd56f10ea023c13980e280db003403083dd00ae01b42ab80e5006e0f74016836b112e15fc409811124be0c7c085930106cd01b6016836b036e01841ee832d1612177402b875d0aae0fd41da8897007626fcbc180eb1022204c33287fd0f9e57940b9816d00da1c943958711114a21e4366810a80db00341ee83f5076a0e741cf839b04ea023c1a983571e4a1c441b388a501821e2202bc061059203da016c02d022e00da016c101001a0d5403680b701a200b44328327018a0444076840b07fe0c9414f80b92ade0e1a016c057011e00b41fe8101001a0d54066832d04125a9c409863700c1033602b80cd07420032066c0b701a20d841aa83e300da038403387e32dc208a4ab8806102220d9c1db83bb07c202f41fa820b064a033404740e1828e1c3c2ea83e306aa0d8421183e101c102de02b83a1001a0d5405b86f5018b03dc062838702624d0a05bc0d1011e02dc080806d0f0e10bc5e541018742015a05bc1010e42023c37080570742003405b802c82031db404783fd0dc2034402b83b502020e843a8874d00c20034036842f07ba0d5413987f722f638f48be917522ee2044385870d0fda1a243fe82a3072e1584458410194e60444105808f00ae01841ee83a1001a10bc3f682a1005b00b41b340d181a2040443a83868203034402b810110fa044404783a1049a0032068c10101a217fc12787350a710346080802902220ffc1388057070e04c41d08061001a03441aa8a89072e0d9c3ff925f02c9040613880f702020e1c08c82af026306c40e18eb30221046607b8101070e023c28a8060820321d4062c0f700c2) (q (ReplayFast.packedGroup 6 0x18c055850b12fa08ec04a81df2d263ab2055c063002a05b4116803902360cbc285808d26ea2e0c99c8ea900ae012c7d9834316d603240854063802a00e428580c10236370c09a822d065e03cc035806301da0d0caab80ab196d03069eb80f280c708b4035801502da0d0c65b8b6b038638cc39487db025a4232025c04b013e13fc031801502da049c1978fed055a5a5a031c32f0476134c060404b825e078427f832f2d2e049c1038fec8073012c04f808901ce046c0cd81ab074604a40ab96f90e3a177c08d832f00c61474b0e80390266228c1be94bf0652084a094c1f90096027c04480e7065e084c0b98129021506ae025809f0112039c794419b8096027c04480e7023606ac063412f825e3ca20abc135035a3cc2094c06d1e55039e08d804b014d01ae1a18bba8097039c025832f00d63b6409492a91d9a02a2094c32f0096039c109806b1db204a407982a7064a0f041db82e10336055c02a419b81e6084c153832f0096039c0358ed902520c9470b81c082af51ac223815703360e841c5412989e202a43d1886680d703cc10980e70096046c197812900d607ec1908eac83f70cbc08d821301e604a4153925927a65c1c02481fb03c504a6b858de90ae20b92073c32f0096039c094821301e608a411c821c80d70a9c19383252e0e01aa11cc2a728ee1e8c4338327064a2c4403542359f2e07347bd41298096039c19780f302520874114c4e3046904a6109832f0f461ad434e8229047204a400e81a31fa1048e0e68f2a81cf0cbc073821301e619e41538831076e15c49ec926681cf0cbc96a82e50425012e00a816d0236048c99c804f0096138c07382379c2e0872119c7510c41039e11681230096046c00a816d2bfe0cbc07384e509c64ce4027804d0466385476680728097048c08d801502da4ce4025804f009a08cc02a8ecd0c4a01543a585510ea2194c0fc423380864f4a091c01502da046c09180431da6028a091c01502da046c19782370246084c079823b046608d411c842a847b3e4c7cb819f1f0908ee1978fea84733cb40c38f2a846f00540b68f0b025e046c197821301e608dc806801d034605fc80290091aee403a11bc233046e401c0c98235201508de00e81a3200608d695484e1064d08ce15388311da60edc7864027804e04d2116d2b301e508a679881291f69084e1a1833f180d07ee94d89d905c907e61a18cac81c3012422289c30c7a038205bc0b7114104ae878812b222d07de1ee8e7b0baa131c4fb8bd482f30f9c12d81790e1e1fec20e41698bea177c310851d2f42153433e874d0e7e03c4777816883d73ca487081e720c105a622285490ede03c20b0c5e1004e534c09a40ffa426061c8fe40f987d20f9c5a240c3a36253249b340ad84b215ea02bc01503ee07e407f816900ae17eca1a80f909ae01bcb8393d3076e0f0c20480490086046410e808b09c60b84231864700c9015e0b481610092110c1d08057015a00540fb81f9163250c406181010e8e084a061c0c30269058600a81f903d615443a6816083d705a407f8057015a00540fb81f903d607ec111421b9b56534a0fdc74d0e8e1e140f68b33176e2f5c5e882670482143c53080c9178d07b618a84e883d705a407f821d00ea00540fb81f903c2155c9bf85f7000a086c01f8223044a136430d850f0b2608a20b4c1f7002a026c0fc81ed002a07e40f080ff03d61d340fb809d03f604d43a38101092a154495480050f0a015c1d08169065e5cb418a856117561b945eb41eb8c4a449c88f9031093e0f6487c416983f207dc00a8057074207ec04e8135013605a420c881111960fd43a68747020212546958551045905a60f68bba81ff015c056801503ee07e41d087510e9217dc3108dab2832040409a80f9018704145dc405781fe015c0619431002a07dc2fb89c30bbe0e4431081350e8e0402061c16900ae02b40fb81f928321d3c2a883a10e92040409a80c319562da46b18c6c82d3015c07f801503ee087403a88b708c618f40f580970a1e0e440b4800704da078a0f5c21d26fe001409a821b03d615840e6906284531d342a886490b8e364c6fc83d91c0d087610e90ff222e061c8784225844a06e40e69108844b43bc0bd90ec825704c4885405781fe00540fb81f900ae04ac11287470482143c01b42259006088c3a48daa8447447c87c81cd224d04ae0fb801503f2049458c83a1015a04ac1fc810b1d9624e428f8b8e80af012402b421d843a067c0e690ea843b43f40c890ee84271d0c50b40ff815a02741098135042e03fcadd8b8e81ff08741fc809d01fe00da10ec09d0426085c09a95bb196d086e88b856120d5085e11c8014842700540fb821283f7085c2fa81fb122e126404642178bea1894310849929fd084e520979c84135e7428584f683f717d42bb89430b5a18820f8c0490886177c18641ef8c2a172c0ca80c4831b0fac1734169812202742878391011a5bfc42380fd135d02b600a816903f2178492383b9250a0514069808d015905a600a81f9250a010c033816d03ee009ca53818d026a028c4a18499268904fe079803681f317ec26b83c1286a025c09f80f9011a05a20f6c5fb09ae0f04bce96eb0cd107ae45b970d0511078e345882d02f604c48c891bb050a45820e9c747000907460808134803b120c00e41cf890a00720e6c4810039) (ReplayFast.packedGroup 6 0x2e4003815b033a0fb49838145218d013600380b900de056c0ce83ed260e027c026814502f2064a026c15b06fe0dd41c1819d031635a41f693070bc217ec41b8bb324aa016402686210ea212ac15b807f2869013670b807300fe19a200bc00113b6038a003c007045a0e8c09190c6800f0134003800102e5001e0268007002e037c0c94017808201bc2f0804d000e0e8c00b94a702ba4d244a082431b3e4d3c92340178082005c06182d3218d013600380c7010a0134020414597ce4d24760404d8bc217ec05e8291052e051406f804d1f5e08cc854414585220e8c5539673213d02160638085065e03763de8014818f001c063801501ba4d8c95985e1028a0e8c06140c7808201bc0634007800e0054927816503220054927800703270d441b24191802a493c003806f013e08b40bcc3512529001e003801482e70e8c8634145840e051412194350952491a0b2d2b317cd05762f085fb045501be03780710f163fec942406f8bf650d426b806f076e57420a6c1a3033e061c79390d11ab6432207fc08701fe01d4278814d0086057402b80a482bb021c88c91e5026247720a6c00102a103fe0a680ff026206548fa414da44e480c0c29218828700040aa413d838a042a097c4df2ed5046e8708f29003a436a08bc117034600748fb41179f0a061c7bd40d58326486a066c0cd23f23dcc0d191f0819b033400e8193241d03367be81871f0d032e30d89e2800f1bf4000c0150bee143c36d80cb000e000465840078246001c065800101f6045c065800119be000409180cb129203ec003832f07ba105c40987cf2bf22e2205fc17d00c24b9c9184001817e000460380fb16d65ccc08540bf802a55241ee8123024a005419780bf019a177c06a96790f42204a06acbe303965cfa066c0bf0002001c091832f02165ccc5cb8c1b02ee035205fc00107ba048c1978b45166e59e405f88128197033400a812f02864d7408d80cd000218fc00380cb036a155c091906d06964392097c007025e161406680cb0246000409e811b1ad25eda09ec63f036a155c707813d1e3e374c0f4907f202e0dfc1be8375023241d4185828720f504f60f081d8825f005409785110002033400380cb036a155c0f08123027a05942f3834b02ba129c054867328ea4b6438e838d04aa05320aec557024603340658007036a00540978511027a05740b2411b8196155c0038001023604ecbbb82570fb61f3c6a9810a82cb000431f8fa921164244264810a827b001c091813d20d205760f0834b00fe4d540ee413d802a1444312800703c2048c00084a7015219cc02794750e961d4496c838d1ad2063c834978503ad04be00380cb036a155c0f08123035a04bc04381d90279055e2e1810a825f0054287812f00aa1a74bb59083211606fc78e412f825e005209ed0872116066478e40cd81f60cbc0008007019603e409989f7019a2d145ad817916cd033600380cd036a17c41ff939c8197048c000832f027a052c06583fb103e042a065c0010246055c0a58007001a2f8c4bd80cb17a9055e0918bbb02ae155c091832f07ba05746b480cb158a2ce20aec00702460004197814b07ea07da0abc13d07ea0cbc09180010bba052c73d413d82462eea099d4ed0029032e0658014825b003c231412980e6501409640519c0e37e400e80e4800f0054aa4809f0252001c0288014800f04a40038015013e04cc3a894f28267005408c80570a1e4dcc02a831d1b2d04b6099812d033e069c7c8412d9f0605fc90c4129800e005404f812d0a1e04a2099cf952462068c90e412fa9da31e2094c0150c4a048c02b81290ea20154a768442825b001c00a809f0a2202743128111025a0054288809d00023574339867901524aa41d0810502360172096c123002a144404e862502523e84088412b87220052094cb8301ae04463a8805480c306fc0d79202800f005404f800700c2014604e805080c303ec00080150232021c9b993710b6204a410180f10256018408891b08253005414e8001027a050c04b809111b225a442389eb06260c2409481fe825703c49798054800f027c0918001000e050c10182db01f7552400a4007813e03ec04e800682531a5c1f8848e800f0054003839081f7027c00a81190246080c0788b8302ba03ec287814c824f05dc29e8855043d048e95981188237000408acc070da2042a087cf31033e3cb207ad23302fa48a2073c0e7240e48a40df8f9281cf039c8ff81af1ef5039e098801d1f19039679981231e61030687c911f003a3ce2055c31d1386055203cc13701e9018e111861b044a04aa025c04b00c643c40c290fe80c706e40cb90ea809743ec8768191221500d607280348073022479c402d8a160052010c0f3065e00840168212804303040558063002a05b401c811b0042012c99c84d30e9213ea010c0150156045408780630e4205b4116803902360cbc02b809b0042084c09a806b054e17c41a18b6b07fe37cc0e195110bba1f6c00687cf24be37c40b2404b81820cbc05580150bee018c01c80790d22039c39e86410c9e012c27882130daa070494d404b818200e4055807900c60cbc2568749009608c2073c73108aa5a2c35886ed2481008604d80210e71030600a850b007102ae00a80390a1608ec02b832f041222cc02592a928322222031c01502da08b401c811b065e)))) (q (q (ReplayFast.packedGroup 6 0x6407680870002463c0a98081000246e4123802324023e8c57a4023848e00049f792e3008604e200cc0870002012c0268095048e00648c794110d3e4fbc35a89d700861e8c2e181ef0195006600c8087009a091c0008095009606148c994110d3e4fbc35a89d700861e8c2e180c501950066043804d048e000404a804b23f24654a08869f27de006435a89d70086008c3d185c3019718b45ff4091812207e2061c0e50196068c06140cb9eb2067c7af4059831605dc28e80ca809f013c02c9233039e481a065c0cb0291035608b920701aa3e4a072d1cf1eba069c8e0405189be076a005c0510016113411b400b801601442b8844b037601ce01280a680a3014407894bd023501463a8805100aa02e46c440518e8e00143a68751001615c401f809d00e60144a5e80a581ca02940bf81cf21dd029688b801d21e101ce365807302523624086813500f2445c2ae90fe80f3043c0bf81a721f90146047812f2ed601440b48d888017021c0b2800b02f206840958063011a1d142bc8120801705cc2b8816503425dac09580630ea219bc005810902b9002e2b8800102560db49ff863f02f2049cbb5800b013e15cc03f807902aa02948a58e170ead06fe1db843682cb06840b2804a834300d4a0241659a7208ea052c8fd0149057636a93d9076503360c581770e0102561228242809b033402680cd012a3dd40c28f7e82430004a0c868502a502e60bb8196812b03340cc81bf23e502463a581dc804b062c04a80250172056c04680910012126c3a2857481471d140ad4091812a00940c5809100ae01f486f40958172062c0388075012a5db42d68149008f30bc10e40258172015c0c5809103c2028c04d8043008e01140ff8025208e411482485730242073482540258aae057486d802521c105760ae85730cfe47820aed0e321ba04862b7818b0d3a05944eb86b50342032c1de81711bae0d42051c0b90316024405184a3001102e60c580911b76015c86e406987b659e2005c19d00d2002c046818b0172015404881f30aee01d4004955c8173056c3a2823300d207cc0ce800b2a9a385a034c15b00d21d2c0ce82050172065c004806280d30574102805703fe067405c818b01220234090815b071a093c02387570ae601a2127c18b0e8a017c2ba415d840a062c0ad808d02ba1d142ba849b1c2d05760ce8197040a02e4031820500ae07fc0ce80b9094a15cc3ab815d213908160ce824f1b125a2c10282558ea2056a127c2050222056a059c6a50166054a126c00106a1091e0bc8090848b09140ca8131236909168df8187236d068633881a10ea900360068b6b06e232b2121d1c1239206148dc4019a14a06148b1401580320052065c0cb0029018e031801482d305a400a416182c20052104c209002902de05b8014815b02b400a421b84360052070c0e1002907c60f880148483394c00a41418282005211fc54f002904e609c801484774d1c00a410d821a005211cd32b0029033e0678014816b02d400a4235a5820052119c241002908c64f08014811b023400a422b853a0052112c2d90029088ea698014843f25a400a407780ee00520b6c16d0029085616780148427168400a4201a6e200520fdc981002907e64cb801483ef382400a41ed942e00520eec66d00290766ab1801483af54fc00a41d3a99600520e5d53b00290716a8480148387490c00a41c1916600520d5d415002906769b980148337112400a4197a61e00520c9d33b0029064636d8014831717d400a41798bee00520bbc5df002905d62fd801482e71e1400a415b8c4a00520a4c6210029047e30f8014813b186c00a40978bc20052048c01501220274000809721fa021c36d9109015606148774097802a024404e850f002a000436d80ab012e43ec0c390ec812f065409890ea8123005408f850f29e6023414e941926e6027418b869d012e509404882010cfe275c3a586b50f0a211c2bc817501fa06c40f9959b03da1b8407f8bd529ba062208fc015013a000404386db0c3e02ac03140e3835e48c2014d6db029200546568cb70002143c01480e30116047c0b98b6a81c732dc65680e30053005408380010f7a4acc6208209013a32c4014809e82930bc400a412785c60052071c015195a17540718b6b07d2049c18b809e824f2dac00a8cad196232dc00087a9024d038e00a8cb1195a06a428b80012a12301c085806d02920034071815a82e7005404f8cad02ee08540898001021601b428787bd0dfa02ac0218c75209d05be00a912121e64464312845103a643920b2c4d92775057633786770ead00260048014828b26a40a295d91e4105160f481e7203104f687090610abe4372039c4ab00e5048e77e801481bf5e7400a40d993ea23fa069c00102a5031ea3588a900a9012645a800f284900d6000804900690046008800f00863462061c17f238502e633c88d6815f1b1c172867927b10216b00893280fb04f401b406f8b96170cbd3406782fe05ec7ad405982fe0074904404f846a3e4a026c1af032a04c47b84041a11215849114035809e055200bc089014e3cc2004c2092d960b3a003c007002e019c2fd85e1015e05bc942924701b2034c3408008802f001c01a83bf0081001e00a800702b6005c003815b033a062c1f693070172013402c88370cd201bc03e90c7216a0a2c7944059809a) (q (ReplayFast.packedGroup 6 0x94011856123d23e7204dc003004a026c09a856123d2483204dc0251ef6079c048c091013d0096051908f005a424c01290970146423c6ef8de1039a067c0bf90852112038479040258146423c05684a31ab6421484981872112026c0129418815b028c847802d1e42377c6f09093003a068c842908925ce01240bb8b02815301dc02a40a389fe056a04dc087014e424c790801d02fe421484b88a3028a027a03fc5650aba424a021c01300860502028c07f00a101ee6588cdf01462e2203ac00d023204fc03d406780ce01ec7934067801a01ec033807509c605fc215803680cf019c7ae817d239101d603d86ad00ea030a03dc057218d01de0f98014805701fc0ef819300ee066c9a9855527fd00360008087048e000c35280af02a6056c05980c5015213ec03d802b01f60e843a3800d020a0724119400d810e091c0628055015e0e84a3580030002054c054807b0d5204cc07d884d1462003203ac02d015101be00a8203074207f40139655005a031c354815e802b01d404d824700de0054a278745015a074200ac0d70e42015c12380d3012e009c0ec8015044e0d444b389dc81a701bc0b9805703fe05ac12380d3006e042c07c82190f9a1f3c465881302020d0c07f4101977634dc65b40ff87b601a413c8be281f32dac5c780ef966e039649c851e81af01d402b81ff048e02b409a87572946040495495f480eb091c06b807500ae0c3a06bc06f01ae1d14123857b03a1035e123821d01ae110c6cd813500ae04f2069ceb7285205d426b83b701a6025c00a8ebc81a705d469387650232015c0ff9429055a135c04586bb037e060c09a806f28321d14080406f82b600b403740418082486a037c0d300de05e40e989c3043a4dfc02b875880df056c03780d3283204d43d5810081a70094111844b159501e603c8f33222e068c87f40af800203bc00140a3929226e2022c1eb0006478a01dc33b18c900660438036800b028c9e480870076011400c8097046206ac100814b000a446405780aa8033028c01d80c5013e006410b80d30296062408a813b044a0fec4dc97b681a7028c9e4808702b61d44872403b810e056c00c82170146031404f8745007502be2ae84ed220100ee01d80870dc203ec084897d015e045407c8a6929ba25840da85dd16d102be1ee80d30afe33aa01dc6e107ca03ec01d80ae818b0064043800104aa03ba01dc3dd01a62e3c0c4803a815f045407c8b6b0bba398c4b088c7249610c2051c019010e000405180c5273602ba071d25b119633f4aaa8cb281bb037457e8d8481bb2cdc1ee8b8f01a717ccb1e40cb819653745dd9783166d032e6728b8f137232da062cd390032085c04380010936091c04c80c5040e0702062c69905ca032c78080c50ded028e00c808702ee034c05184a10a961d2c0ad40a38032021c34c8d3901a60374253843d0d66000403787450e961d4411f80ef01c61c5c0c782530d8a0aac0518299010e040c11c40e3847e05dc0e281a504220d7412981792b3903760bb80190926152c3a5812281a7021c04640a3810e000405182e5031a13c4a3584a6815f021c00084a7139a036c05740cfa196053486740cb85ca4a3cb3940c58556063205cc0b918f102fe2ec88f72d6656c4a6e89452a5902d60db81b317b502ae07d8134814700040a740958002029a030c17909e5017e1a888730231017600080dc809b013488c405b83a61102026cf350346440479a804d003a4462026c04d00b63b9475a867306c5016e02f804d1c1e018426c90f3011e017422f80cf00b64b9c040812f013a1d4a02ed2d500b9016e707808f25aa138c26c80cf063a4bcc97392311fbe41548b69013247242540ac81e90492016c1b4893c8123080c3a4875104350186048805f00c247f2048c05f009a383c0488095019e4b9c91581af017d0256024809481234b54048805d916e012402e40918b5e017c0268e0f01220256071922a81234b9c451818080bf01347078f791f2a34843398441088a05dc00788b5269613640cb404d809a017c7bc408f9b6205e426c8540810313649ea80cf00c74bcc047405f9f2205ec7c58d210d5a383c96a805f02ee51bc02e405fa5aa1ab42218441001e18f42a2805c809b43cc0bf92d5052a45a2025c003014d008e09a800382f2000c0438001032202aa00cc0191ab6000a00dc01b00463e140ca8f8c804706bc0d19214803748a47c98199243500660018087028604ac0bb831c8007021c000801b02b60234001804d02a6050c090818b0e8a1d442bc87a701e1000e0018137010e00640ad800b02ad000e043815b0032006c00187512001006e031812a8007000c00d80870046012c03a82472989000e043800304e2008c00081e28047006c01180ed00be087c69c80eb01fd01be043815a80bf021c00c815b0ea2476a011c0870032442200dc0ed0101006600d8023010e006486f4045810e028a011c01b0046021c8764023810e006c0e6910a803705ec09890f10262436c00cc08704a9000e07680030032006c09890b68037021c85d40198102091c04380012e2e4fba001c003010e4422001c0230372445c07680190102091c03a8087283201143a487510036000c0ea80b4808b0064076808101f6021c34e94190122017c1238001217a4fbc35a89d7008601143d1964700dd020604380d28047) (ReplayFast.packedGroup 6 0x40bb85ad00fa001c03681a9001602748fc92f303e203c2005c1770015003e88f809d22110016000810b01be01f40e58005002e00bc0078033005600c457e40338076000a018c179000600ac1f9862908b6498a015c0032a7a2e3a007c003000200140e580df000e042c00b802f001a00c459b8b5701ee4c0c40888cb0056027c007800300020224794893f008900c600188f716ad003600183fb001a54f2017c00316d632dc017822f0053257c014402f9776003400180012bd61f3446580c900fa0214044809f0057022c4ac401783960bb4959801716d600a6001862f2bd6272465b8bbb0d9a1b3c3e687d70be6101c46588c90eea1dcc4a8926c802f4acc0e58017004a2f8c013c0032a2a1f3c40983db00d609e2012c003004354543e78813068601a200bd2b303962cdc5c780e50005004e0018e730fc2234c3ed925f0be60fe41058635017d004604f81b10029003e0bc8001013e00fc08f80f126be01c40508013001e0254067400581be000c0b6804b00220014001816d013e02ac0d680891e610016000800302da00fc10681d7033a0084066800509b21d1403c401182f20004001816d002e037c1098149023e00940088705014201c402340258006037c0b6809f0112001c794401782f2047c00180ab02da005c04f400b8016481a007c4e3001d008e015960e800b0014b33402180b2067200ec02d028d004600880428033165406c4015802a080a00bc001006e078401681ad002d002e00392e71b621d6a004c17900020024003819100dd00260038455128602da003c0070012002c03c400d81e6000a004c009001a012c00380a4801300040038009001a012c09a88b7013e4b540d68f3e801f083c0289428801b00040048057004e001c0068ed308c618f49db80a4801b003400480570742001c052800128d6138427188b7001e08a4126805f010600bc2b8812c801f0464001802100ce1fba006c0070012002c05c80548017015c0254009801200343a380070002027401f844b00e6117c23084e309c2002c052800f282604bc1e2805f02e1003eb338062801b00042258073000201f4003910b221205fc7974009800e062c004800d03a636c2006c433001d0026000844b00e60292003c00700ae1d443a7800f03ea07b497380c0800f000c02587510072027a002c17709be07da001c0370003021c0bc81910012000401a88ac800300640038003010e08d4000800d0272001402a80990126002431f84bf1be2037c2d9801d081e094200ec0870006001400084a5001a05446c380288033000c0028087094a0154000800d02a2361c00496750051003600480050ae218fc16e80030002024c2a28028800b05e404380090c7e12fca5d800301be16cc2d8823102b606440008093001a1d2c3a880050d62189c361849b02aa02c416e82df01b65d5c6f340098006037c2d985b1010e05e4118808d02b608d400681910002024c00380230012054c0aa84d50aa603f408487450e961d440588f231be24c2c074840f1add0026011808700020074370800500321bcc085802500122e5486640098006021c0bc81910462000409c80bd0012037c2e48235001a027c04980070a8a5cb4019803126aa02d482f828d20d500ce0f2807b019616141d28ce5044232b2018d02301d6409a012c01d000a000c00080190de6024c89090d3051a229a00ec023043e04dc0124019810e000c115801d0132008c06f85b302f208c411a800d013e000404980070dc200149a9938b00121294b65845702a202f4014826d296200646f8816307e603745dd80e30f9a24cc5b5402980024c5a011c087046a000c0bc8191006a4b640118495038208ec08493528047021c0bc80030002054c084803503224b6433980df0126008c2134025810e0192011d40b1182189a00ed40b04fe0182003c1fb010e000c11a801d0b5e003404f8007256608940ba8001000a0a049a9805d1d6e041c104809309ea09fc67f816725ba008c5ab8c59137200a2011c023004a00c4043800102de03ac8644031810e00048664025810e009417a8fef006203ac7f84031810e05ba012d0c1217603ac85b402380023f9480e82f5203d0076043819280371d1c0ad401980020fac05d400f8006003c00a80a6801f003c00d80e700320074011922d035e3e5a011c17f02f63e3200ec01b01ce006407a8f92803301240fc92e6801f0094007804f003200747c99233004648cc0d3921b1dc600fc047875280473e4c0d3921b1dc6000c01f84e30d4e0204808809f25aa22dc23184e122d6467491a8033060200c200ec00f003a008c11e817f0346487a011c023009e00fc04092d5116e15f2011cd2f02fe3bc200ec019001e013c00180250046158409a818b270a1b1c6c4831d009a36c40118561009e4bcc00e40239f3a05fc91f401d803a05fc7cd8f451e2e197401e401da47a45bc7f09059058200f200cc00f009e000c01f8025028a152400c81ad03ce04d411e8d2f01021d4a007c00f08960354001801d004604d403f91e9246d008e339818b00b50076007844b000600942af801d0269003e001800f003a04d48f48040803b19fc2bd400f856a0074007809125bd007600e8023243500c61258161026a3b4c7ee811d037a00c2011c69d2922034433140199f26022400c401da84a0ad404d801d0122))) (q (ReplayFast.packedGroup 3 0x32dc0148bba8013000c000810b0b5a025c9598009013e002c0068b6b196e3104af584050f9a232cb138135002a01f4089800e802b08542dd9374801b000c00092b30016002404f85ad012e003407b8b8f2c4e04d400a8007005a006c9ba40158232431a006c003021612440068c648017000c0858177012e32b462c84911709002600192b3021605dc04b822d0012059c656953d1709002600180012566022c09a822d0216002c01682410012007400a801700ee02a497181190031005602b81108013000c11681770d8e005402b87510012227408c884c802b05dc00a81c7002e01dc02980231399005e03a80f08017) (q (ReplayFast.packedGroup 2 0x42c04b80ef0002000c1fd810b2a2a54f43e6925b1196005c09a85ef0eea1b840e180ed1c6201aa003c0030002025c085800d02ee01f4003800f002a0044a8a80170f9a573409a401182162e1459b83dd022600440094017800605e408585ad2a2a1f346ab8026802b042c04b8b8f004a2f8a006c00316d6) (ReplayFast.packedGroup 1 0x50002000c11a8173024a007c016911f026a06a400540038006042c04b8009001a001c0078b8f00422f8a007c003005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38431 : (runProg 6 (evenMask 217) (s38431,get4 s38431 0) p38431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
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
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h27 h28 h56 h62 h64 h80 h84 h91 h96 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38431 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R (R Z7121 u28 28) u108 108),(R u1 Z3 1)⟩,⟨(R Z615 u108 108),(R Z4618 u102 102),(R Z7748 u108 108),(R Z615 u108 108)⟩,⟨(R u29 (R u27 Z1566 27) 29),(R Z5457 u96 96),(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,⟨(R u109 Z2421 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3773,(R Z7349 u28 28),(R u65 Z130 65)⟩,⟨(R (R Z986 u84 84) u91 91),Z4819,(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1832,(R Z5620 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2558 113),Z6480,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z332,Z4055,(R (R Z7456 u16 16) u80 80),Z332⟩,⟨Z1167,(R (R Z4987 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2041,Z5974,Z2041,Z2041⟩,⟨(R u113 Z2934 113),(R (R Z6716 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z481,Z4346,(R Z7578 u28 28),Z481⟩,⟨Z1348,Z5172,Z1348,Z1348⟩,⟨Z2243,Z6146,Z2243,Z2243⟩,⟨Z3261,Z6850,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,(R (R (R Z7191 u16 16) u28 28) u80 80),(R u65 Z28 65)⟩,⟨Z714,Z4691,(R Z7790 u64 64),Z714⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5495 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z189,Z3825,(R (R Z7401 u16 16) u80 80),Z189⟩,⟨(R u29 Z1044 29),(R Z4858 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,(R (R Z5718 u96 96) u102 102),Z1860,Z1860⟩,⟨(R u113 Z2612 113),(R Z6528 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z357,(R (R Z4108 u56 56) u120 120),(R (R Z7474 u16 16) u80 80),Z357⟩,⟨Z1194,(R (R Z5043 u56 56) u120 120),Z1194,Z1194⟩,⟨(R u109 Z2116 109),Z6012,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2999,(R Z6778 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z504,Z4442,(R Z7622 u64 64),Z504⟩,⟨(R u124 Z1455 124),Z5230,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2301 45),(R Z6190 u28 28),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R Z7227 u28 28),(R u1 Z45 1)⟩,⟨(R Z773 u80 80),Z4745,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1759 u102 102),(R (R (R Z5538 u56 56) u96 96) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2508 113),Z6404,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z255,Z3875,(R (R Z7418 u16 16) u80 80),Z255⟩,⟨Z1114,Z4897,Z1114,Z1114⟩,⟨Z1931,Z5769,Z1931,Z1931⟩,⟨(R u113 Z2713 113),(R Z6568 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z389,Z4187,Z7498,Z389⟩,⟨Z1215,Z5095,Z1215,Z1215⟩,⟨Z2170,(R Z6058 u28 28),Z2170,Z2170⟩,⟨(R u124 Z3080 124),Z6801,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z530,(R Z4527 u96 96),(R Z7653 u108 108),Z530⟩,⟨(R u93 Z1489 93),Z5271,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2324 109),Z6244,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R Z6970 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R (R Z7296 u16 16) u28 28) u80 80),(R u1 Z92 1)⟩,⟨Z926,Z4777,Z926,Z926⟩,⟨(R u103 Z1809 103),(R (R Z5577 u56 56) u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2525 49),Z6444,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z294,(R Z4007 u96 96),(R (R (R (R Z7437 u16 16) u28 28) u80 80) u108 108),Z294⟩,⟨Z1142,(R (R Z4933 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u103 Z2009 103),Z5842,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2787,(R Z6644 u108 108),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z441 65),Z4232,Z7525,(R u65 Z441 65)⟩,⟨Z1307,(R (R Z5123 u56 56) u120 120),Z1307,Z1307⟩,⟨Z2199,Z6094,Z2199,Z2199⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6826,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z565,(R (R Z4574 u56 56) u120 120),(R Z7699 u28 28),Z565⟩,⟨(R u29 Z1506 29),Z5306,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2359 109),(R Z6292 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3465,(R Z7026 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3591,Z7137,(R u1 Z11 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4654,(R Z7758 u64 64),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R Z5463 u96 96),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2435,Z2435⟩⟩,⟨⟨Z159,Z3799,(R Z7369 u64 64),Z159⟩,⟨(R u20 Z993 20),(R Z4827 u96 96),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1836,(R (R Z5634 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u49 Z2577 49),(R Z6492 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4079 u96 96),(R (R (R Z7461 u16 16) u80 80) u108 108),(R u103 Z336 103)⟩,⟨Z1178,(R Z5005 u96 96),Z1178,Z1178⟩,⟨(R (R Z2053 u39 39) u56 56),Z5984,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u62 Z2952 62),(R Z6730 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z489,(R (R Z4356 u56 56) u120 120),(R Z7583 u28 28),Z489⟩,⟨Z1355,(R (R Z5179 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2249,Z6156,Z2249,Z2249⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z32 65)⟩,⟨(R Z720 u80 80),(R (R Z4696 u56 56) u120 120),(R (R Z7802 u64 64) u108 108),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5505 u56 56) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2492 49),Z6362,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3845,(R (R Z7405 u16 16) u80 80),(R Z193 u84 84)⟩,⟨(R u93 Z1076 93),Z4863,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1867,(R (R Z5724 u96 96) u102 102),Z1867,Z1867⟩,⟨(R u113 Z2616 113),Z6538,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z365,(R Z4146 u96 96),(R (R Z7481 u16 16) u80 80),Z365⟩,⟨Z1198,Z5058,Z1198,Z1198⟩,⟨Z2133,Z6020,Z2133,Z2133⟩,⟨(R u27 Z3018 27),(R (R (R Z6782 u16 16) u28 28) u80 80),(R u27 Z3018 27),(R u27 Z3018 27)⟩⟩,⟨⟨Z508,Z4452,(R Z7635 u28 28),Z508⟩,⟨(R u29 Z1471 29),(R Z5238 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6198,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3353,(R Z6925 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R (R Z7241 u28 28) u108 108),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4755,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1763 u102 102),(R (R Z5547 u56 56) u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2512 113),Z6412,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z262,Z3879,(R (R Z7424 u16 16) u80 80),Z262⟩,⟨Z1120,(R Z4910 u96 96),Z1120,Z1120⟩,⟨Z1940,(R (R Z5785 u56 56) u120 120),Z1940,Z1940⟩,⟨Z2731,Z6580,Z2731,Z2731⟩⟩,⟨⟨Z398,Z4203,(R Z7505 u108 108),Z398⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),Z5102,(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,⟨Z2182,Z6066,Z2182,Z2182⟩,⟨(R u124 Z3087 124),(R Z6807 u28 28),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z542,(R (R (R Z4537 u56 56) u96 96) u120 120),(R Z7660 u108 108),Z542⟩,⟨(R u93 Z1493 93),(R Z5279 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2329,Z6254,Z2329,Z2329⟩,⟨Z3434,(R Z6975 u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z102 1)⟩,⟨(R Z931 u84 84),Z4799,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1820,(R (R Z5599 u96 96) u102 102),Z1820,Z1820⟩,⟨(R u49 Z2530 49),(R Z6452 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z298 u102 102),Z4024,(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R Z298 u102 102)⟩,⟨Z1146,Z4959,Z1146,Z1146⟩,⟨(R u103 Z2016 103),Z5856,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u103 Z2827 103),Z6660,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z455,Z4250,(R Z7547 u108 108),Z455⟩,⟨Z1327,(R Z5142 u96 96),Z1327,Z1327⟩,⟨Z2212,Z6102,Z2212,Z2212⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6833 u28 28),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z580,Z4587,(R (R (R Z7717 u28 28) u64 64) u108 108),Z580⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5424,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2383 45),(R (R Z6298 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3512,(R (R Z7068 u16 16) u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3614,(R (R Z7157 u64 64) u108 108),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4660 u56 56) u120 120),Z7770,(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5475 u102 102),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6332 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z172,Z3813,(R Z7378 u108 108),Z172⟩,⟨(R u20 Z1001 20),Z4833,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1845,Z5642,Z1845,Z1845⟩,⟨(R u49 Z2587 49),(R (R Z6506 u28 28) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z343,(R Z4088 u102 102),(R (R Z7465 u16 16) u80 80),Z343⟩,⟨Z1182,Z5015,Z1182,Z1182⟩,⟨Z2074,Z5992,Z2074,Z2074⟩,⟨(R Z2970 u60 60),(R (R Z6749 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z496,(R (R Z4406 u56 56) u120 120),Z7591,Z496⟩,⟨Z1359,Z5208,Z1359,Z1359⟩,⟨Z2257,(R (R Z6173 u16 16) u80 80),Z2257,Z2257⟩,⟨Z3321,(R Z6864 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨Z741,(R (R Z4720 u56 56) u120 120),(R Z7818 u108 108),Z741⟩,⟨Z1730,Z5516,Z1730,Z1730⟩,⟨(R u49 Z2497 49),Z6378,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3852,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z207 1)⟩,⟨Z1091,(R Z4871 u102 102),Z1091,Z1091⟩,⟨(R u45 Z1879 45),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u124 Z2662 124),Z6546,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z374 u16 16),Z4164,(R (R Z7486 u16 16) u80 80),(R Z374 u16 16)⟩,⟨(R u20 Z1202 20),(R Z5064 u102 102),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2150,(R Z6028 u64 64),Z2150,Z2150⟩,⟨(R u124 Z3028 124),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z512,Z4466,(R Z7640 u28 28),Z512⟩,⟨(R u29 Z1477 29),Z5246,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z6210,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3375,(R (R Z6936 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z7265 u108 108),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4764 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R (R (R Z5555 u56 56) u102 102) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2516 113),(R Z6422 u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,Z3883,(R (R Z7428 u16 16) u80 80),Z270⟩,⟨Z1132,(R (R Z4917 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1947,(R Z5801 u102 102),Z1947,Z1947⟩,⟨(R u62 Z2754 62),(R Z6600 u64 64),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z403 u80 80),Z4215,(R Z7512 u28 28),(R Z403 u80 80)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),Z5108,(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨(R Z2186 u108 108),(R Z6076 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3096 124),Z6813,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z551,(R Z4550 u96 96),(R Z7668 u108 108),Z551⟩,⟨(R u93 Z1497 93),Z5292,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2333 45),Z6270,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3454,Z6992,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u65 Z116 65)⟩,⟨Z936,Z4806,Z936,Z936⟩,⟨Z1824,(R (R (R Z5604 u56 56) u96 96) u120 120),Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z6460,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z308,(R (R Z4033 u56 56) u120 120),(R (R Z7447 u16 16) u80 80),Z308⟩,⟨Z1151,Z4966,Z1151,Z1151⟩,⟨(R u103 Z2022 103),Z5956,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2831,(R Z6670 u64 64),Z2831,Z2831⟩⟩,⟨⟨Z466,(R Z4326 u96 96),(R Z7567 u28 28),Z466⟩,⟨(R Z1333 u28 28),Z5150,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2231,Z6122,Z2231,Z2231⟩,⟨(R (R Z3233 u61 61) u64 64),Z6839,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z4596 u102 102),Z7733,(R (R Z591 u16 16) u28 28)⟩,⟨(R (R Z1552 u96 96) u126 126),(R Z5432 u96 96),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u45 Z2395 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R (R Z7074 u16 16) u80 80),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3618,(R Z7187 u64 64),(R u65 Z24 65)⟩,⟨(R Z693 u16 16),(R (R Z4677 u56 56) u120 120),(R Z7777 u108 108),(R Z693 u16 16)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5488,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2469,(R (R Z6340 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨Z180,Z3820,(R Z7391 u64 64),Z180⟩,⟨(R (R u20 Z1010 20) u28 28),(R (R Z4850 u96 96) u102 102),(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z1851,(R (R Z5708 u96 96) u102 102),Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z6516 u28 28),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z347,Z4104,(R (R (R Z7469 u16 16) u80 80) u108 108),Z347⟩,⟨Z1190,Z5036,Z1190,Z1190⟩,⟨(R u45 Z2096 45),(R Z6002 u108 108),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2986 124),(R (R Z6764 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z500,(R Z4428 u96 96),(R Z7611 u64 64),Z500⟩,⟨(R (R u27 Z1382 27) u28 28),Z5221,(R (R u27 Z1382 27) u28 28),(R (R u27 Z1382 27) u28 28)⟩,⟨(R Z2266 u60 60),Z6182,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3326,(R Z6877 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,Z7217,(R u1 Z41 1)⟩,⟨(R Z748 u16 16),(R Z4740 u96 96),Z7834,(R Z748 u16 16)⟩,⟨Z1736,(R (R Z5533 u96 96) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2502 49),Z6394,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R (R Z7414 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1105,(R (R Z4885 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5754 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2682 49),Z6558,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z382,(R (R Z4173 u56 56) u120 120),(R Z7490 u28 28),Z382⟩,⟨(R u20 Z1207 20),Z5072,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2157,Z6050,Z2157,Z2157⟩,⟨Z3037,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3037,Z3037⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4518 u96 96) u102 102),(R Z7645 u108 108),(R u27 Z524 27)⟩,⟨(R u93 Z1485 93),(R Z5262 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2320 109),Z6226,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3393,(R (R Z6944 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z88,Z3726,(R Z7282 u64 64),Z88⟩,⟨Z883,Z4771,Z883,Z883⟩,⟨(R u103 Z1798 103),(R (R Z5568 u56 56) u120 120),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2521 113),Z6432,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z284,Z3974,(R (R (R Z7433 u16 16) u64 64) u80 80),Z284⟩,⟨Z1137,(R Z4926 u96 96),Z1137,Z1137⟩,⟨(R u103 Z2004 103),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z6632 u108 108),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4227,(R Z7519 u28 28),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),Z5114,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2192,Z6084,Z2192,Z2192⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6820,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z561 u91 91),(R Z4556 u102 102),(R Z7687 u64 64),(R Z561 u91 91)⟩,⟨(R u29 Z1502 29),Z5298,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6284,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3460,Z7011,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R Z7321 u28 28),(R u65 Z126 65)⟩,⟨(R u27 Z954 27),Z4812,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1828,Z5612,Z1828,Z1828⟩,⟨(R u113 Z2554 113),Z6470,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z328,Z4046,(R (R (R Z7452 u16 16) u64 64) u80 80),Z328⟩,⟨Z1158,(R (R Z4975 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u103 Z2027 103),Z5964,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2893,Z6692,Z2893,Z2893⟩⟩,⟨⟨Z475,(R Z4335 u102 102),Z7573,Z475⟩,⟨Z1342,(R Z5159 u102 102),Z1342,Z1342⟩,⟨(R Z2238 u108 108),Z6132,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3242,Z6843,Z3242,Z3242⟩⟩,⟨⟨Z605,(R (R (R Z4605 u56 56) u102 102) u120 120),(R Z7741 u108 108),Z605⟩,⟨(R u29 Z1556 29),Z5438,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3566,(R Z7107 u28 28),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3577,Z7128,(R u1 Z4 1)⟩,⟨(R (R Z616 u80 80) u108 108),(R Z4620 u102 102),(R Z7749 u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1567 29),(R Z5458 u96 96),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6318 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z139,Z3793,(R Z7355 u108 108),Z139⟩,⟨(R Z988 u91 91),Z4821,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1833,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1833,Z1833⟩,⟨Z2574,Z6484,Z2574,Z2574⟩⟩,⟨⟨(R u103 Z333 103),Z4062,(R (R Z7458 u16 16) u80 80),(R u103 Z333 103)⟩,⟨Z1170,Z4990,Z1170,Z1170⟩,⟨Z2043,Z5978,Z2043,Z2043⟩,⟨(R u113 Z2939 113),Z6719,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z483,(R (R Z4353 u56 56) u120 120),(R Z7580 u28 28),Z483⟩,⟨Z1349,Z5173,Z1349,Z1349⟩,⟨Z2244,Z6148,Z2244,Z2244⟩,⟨Z3263,Z6851,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,(R (R Z7192 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z715,(R (R Z4693 u56 56) u120 120),(R Z7796 u64 64),Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2485 u80 80),Z6350,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R (R Z7402 u16 16) u80 80),(R Z190 u84 84)⟩,⟨(R u29 Z1057 29),(R Z4859 u102 102),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1863,(R (R Z5719 u96 96) u102 102),Z1863,Z1863⟩,⟨(R u113 Z2613 113),(R (R Z6532 u28 28) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z359,Z4118,(R (R Z7476 u16 16) u80 80),Z359⟩,⟨Z1195,Z5046,Z1195,Z1195⟩,⟨(R u109 Z2121 109),Z6014,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3011,(R (R Z6779 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z505,Z4446,(R Z7626 u64 64),Z505⟩,⟨(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R Z5231 u56 56) u120 120),(R (R (R Z1460 u84 84) u91 91) u96 96),(R (R (R Z1460 u84 84) u91 91) u96 96)⟩,⟨(R u45 Z2302 45),(R Z6192 u28 28),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3339,Z6893,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3689,(R Z7237 u64 64),(R u65 Z62 65)⟩,⟨(R Z774 u80 80),(R (R Z4747 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1760 u102 102),(R Z5541 u96 96),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2509 113),(R Z6406 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z256,Z3876,(R (R Z7421 u16 16) u80 80),Z256⟩,⟨Z1116,(R (R Z4900 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1934,(R (R Z5770 u56 56) u120 120),Z1934,Z1934⟩,⟨(R u113 Z2714 113),Z6572,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z391,Z4188,(R Z7500 u64 64),Z391⟩,⟨(R u20 Z1218 20),Z5096,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2171,(R Z6060 u28 28),Z2171,Z2171⟩,⟨(R u124 Z3082 124),Z6803,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4528 u96 96),Z7654,(R u27 Z531 27)⟩,⟨(R u93 Z1490 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2325 109),Z6246,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3422,(R Z6971 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R (R Z7297 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z927,Z4779,Z927,Z927⟩,⟨Z1815,Z5580,Z1815,Z1815⟩,⟨(R u49 Z2526 49),(R Z6446 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4015 u102 102),(R (R (R Z7438 u16 16) u28 28) u80 80),(R Z295 u102 102)⟩,⟨Z1143,Z4936,Z1143,Z1143⟩,⟨(R u103 Z2010 103),(R (R Z5843 u56 56) u120 120),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2802,(R (R Z6650 u64 64) u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4238 u56 56) u120 120),(R Z7532 u108 108),(R u65 Z446 65)⟩,⟨Z1315,(R Z5138 u96 96),Z1315,Z1315⟩,⟨Z2205,Z6096,Z2205,Z2205⟩,⟨(R u62 Z3175 62),(R Z6829 u28 28),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨Z567,(R (R Z4575 u56 56) u120 120),(R (R Z7704 u28 28) u64 64),Z567⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5309 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2362 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,(R Z7030 u64 64),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3594,(R Z7138 u108 108),(R u1 Z16 1)⟩,⟨(R u45 (R u29 Z634 29) 45),Z4656,(R Z7762 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),(R Z5464 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2440,(R (R Z6326 u16 16) u80 80),Z2440,Z2440⟩⟩,⟨⟨(R u20 Z160 20),Z3800,(R Z7370 u108 108),(R u20 Z160 20)⟩,⟨(R u20 Z995 20),Z4828,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1837,Z5637,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R Z6494 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z340,(R Z4080 u96 96),(R (R Z7462 u16 16) u80 80),Z340⟩,⟨Z1179,(R (R (R Z5008 u56 56) u96 96) u120 120),Z1179,Z1179⟩,⟨(R u103 Z2061 103),(R Z5986 u28 28),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u62 Z2953 62),(R (R Z6733 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z491,Z4366,(R Z7585 u28 28),Z491⟩,⟨Z1356,Z5182,Z1356,Z1356⟩,⟨Z2251,Z6158,Z2251,Z2251⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R (R Z7196 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z721 u80 80),(R (R Z4717 u56 56) u120 120),Z7803,(R Z721 u80 80)⟩,⟨Z1712,Z5511,Z1712,Z1712⟩,⟨(R u49 Z2493 49),Z6366,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z194,Z3847,(R (R Z7406 u16 16) u80 80),Z194⟩,⟨(R u93 Z1077 93),(R (R Z4864 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1868 u108 108),(R Z5732 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2617 113),Z6540,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z366,(R Z4148 u96 96),(R (R (R Z7482 u16 16) u64 64) u80 80),Z366⟩,⟨Z1199,Z5059,Z1199,Z1199⟩,⟨Z2136,Z6022,Z2136,Z2136⟩,⟨(R u27 Z3019 27),(R (R Z6783 u16 16) u80 80),(R u27 Z3019 27),(R u27 Z3019 27)⟩⟩,⟨⟨Z509,(R (R Z4453 u56 56) u120 120),(R (R Z7636 u28 28) u108 108),Z509⟩,⟨(R u29 Z1473 29),Z5240,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6200,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,(R (R Z6932 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7242 u28 28),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4757 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,(R Z5552 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2513 113),Z6414,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z263,Z3880,(R (R Z7425 u16 16) u80 80),Z263⟩,⟨Z1122,Z4911,Z1122,Z1122⟩,⟨Z1943,(R Z5796 u102 102),Z1943,Z1943⟩,⟨Z2734,Z6584,Z2734,Z2734⟩⟩,⟨⟨(R Z400 u80 80),(R Z4210 u96 96),Z7506,(R Z400 u80 80)⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5104 u96 96),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R Z2183 u108 108),Z6068,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3089 124),Z6808,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z543,(R (R (R Z4538 u56 56) u96 96) u120 120),Z7661,Z543⟩,⟨(R u93 Z1494 93),(R Z5280 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2330 45),Z6256,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3437,Z6976,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R (R Z7301 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R Z932 u84 84),Z4800,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,(R Z5601 u96 96),Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z6454,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z299 u102 102),Z4026,(R (R Z7444 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1147,Z4960,Z1147,Z1147⟩,⟨(R u103 Z2019 103),(R (R Z5859 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2828,Z6664,Z2828,Z2828⟩⟩,⟨⟨Z459,Z4251,(R (R Z7551 u64 64) u108 108),Z459⟩,⟨(R Z1328 u28 28),(R (R (R Z5144 u56 56) u96 96) u120 120),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2215,(R (R Z6110 u16 16) u80 80),Z2215,Z2215⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z6834 u28 28),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4593 u102 102),(R Z7718 u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u93 Z1531 93),Z5426,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3521,(R (R Z7070 u16 16) u80 80),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,Z7158,(R u65 Z21 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4670,Z7771,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5476 u102 102),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6334 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z174,Z3814,(R (R Z7382 u64 64) u108 108),Z174⟩,⟨(R u20 Z1002 20),(R (R Z4834 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1847,(R (R Z5643 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2589 49),(R (R Z6508 u28 28) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u103 Z344 103),Z4094,(R (R Z7466 u16 16) u80 80),(R u103 Z344 103)⟩,⟨Z1183,(R (R Z5017 u56 56) u120 120),Z1183,Z1183⟩,⟨(R (R Z2082 u102 102) u120 120),Z5994,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z2975 124),Z6751,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z497,(R (R Z4407 u56 56) u120 120),(R Z7598 u108 108),Z497⟩,⟨(R u27 Z1376 27),(R Z5211 u96 96),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2260,(R (R Z6174 u16 16) u80 80),Z2260,Z2260⟩,⟨Z3323,(R (R Z6868 u64 64) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R Z7204 u28 28),(R u1 Z38 1)⟩,⟨(R Z745 u16 16),Z4733,(R (R Z7822 u64 64) u108 108),(R Z745 u16 16)⟩,⟨Z1733,(R (R Z5517 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u49 Z2498 49),Z6382,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R (R Z7411 u16 16) u80 80),(R u65 Z221 65)⟩,⟨Z1095,(R (R (R Z4872 u56 56) u102 102) u120 120),Z1095,Z1095⟩,⟨(R u45 Z1880 45),(R Z5742 u96 96),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2668 124),Z6548,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4165,(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z377 u16 16)⟩,⟨Z1203,Z5066,Z1203,Z1203⟩,⟨Z2151,Z6034,Z2151,Z2151⟩,⟨(R u124 Z3030 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u27 Z518 27),Z4467,(R (R Z7642 u28 28) u64 64),(R u27 Z518 27)⟩,⟨(R u29 Z1478 29),(R Z5258 u96 96),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2317 109),Z6212,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3384,(R (R Z6938 u16 16) u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R (R Z7277 u64 64) u108 108),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4767,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R Z5558 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R Z6424 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z275,Z3885,(R (R Z7429 u16 16) u80 80),Z275⟩,⟨Z1133,Z4920,Z1133,Z1133⟩,⟨Z1948,(R Z5802 u102 102),Z1948,Z1948⟩,⟨(R Z2757 u56 56),(R Z6604 u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z404 u80 80),(R Z4219 u102 102),(R (R Z7515 u28 28) u108 108),(R Z404 u80 80)⟩,⟨Z1254,Z5109,Z1254,Z1254⟩,⟨Z2187,Z6078,Z2187,Z2187⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6815,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z556,(R Z4551 u96 96),(R (R Z7672 u64 64) u108 108),Z556⟩,⟨(R u93 Z1499 93),Z5293,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z6276,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3455,(R Z6994 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R Z7309 u28 28),(R u65 Z117 65)⟩,⟨(R u27 (R u20 Z941 20) 27),Z4807,(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z1825,(R Z5607 u96 96),Z1825,Z1825⟩,⟨(R u113 Z2551 113),Z6462,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z317,(R (R Z4034 u56 56) u120 120),(R (R Z7448 u16 16) u80 80),Z317⟩,⟨Z1152,(R Z4968 u96 96),Z1152,Z1152⟩,⟨(R u103 Z2024 103),Z5958,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u103 Z2832 103),(R Z6672 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z470,(R Z4327 u96 96),Z7570,Z470⟩,⟨Z1335,Z5152,Z1335,Z1335⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R (R Z3234 u61 61) u64 64),Z6840,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z593,(R Z4597 u102 102),(R Z7734 u108 108),Z593⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R u45 Z2398 45),(R (R (R Z6306 u16 16) u28 28) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3531,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R (R Z7188 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R Z694 u16 16),(R (R Z4679 u56 56) u120 120),(R (R Z7781 u64 64) u108 108),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5490 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2475,(R (R Z6342 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z182,Z3821,(R (R Z7398 u16 16) u80 80),Z182⟩,⟨(R (R u20 Z1014 20) u28 28),(R Z4852 u96 96),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1854,(R Z5710 u96 96),Z1854,Z1854⟩,⟨(R u113 Z2603 113),(R Z6518 u28 28),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z353,(R (R Z4105 u56 56) u120 120),(R (R (R Z7471 u16 16) u80 80) u108 108),Z353⟩,⟨Z1191,(R (R Z5038 u56 56) u120 120),Z1191,Z1191⟩,⟨Z2107,(R Z6004 u108 108),Z2107,Z2107⟩,⟨(R u124 Z2987 124),(R Z6768 u28 28),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z501,Z4431,(R Z7612 u108 108),Z501⟩,⟨(R (R u27 Z1383 27) u28 28),(R Z5224 u96 96),(R (R u27 Z1383 27) u28 28),(R (R u27 Z1383 27) u28 28)⟩,⟨(R Z2268 u60 60),Z6184,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3327,(R Z6882 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z7220 u108 108),(R u1 Z42 1)⟩,⟨Z750,Z4741,(R Z7836 u64 64),Z750⟩,⟨Z1752,(R Z5535 u96 96),Z1752,Z1752⟩,⟨(R u49 Z2505 49),(R Z6398 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3868,(R (R Z7415 u16 16) u80 80),Z244⟩,⟨Z1107,Z4888,Z1107,Z1107⟩,⟨(R u109 Z1917 109),(R (R (R Z5757 u56 56) u102 102) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2688 49),Z6560,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z383,(R (R Z4174 u56 56) u120 120),(R Z7494 u108 108),Z383⟩,⟨Z1209,Z5088,Z1209,Z1209⟩,⟨Z2158,Z6052,Z2158,Z2158⟩,⟨Z3042,Z6794,Z3042,Z3042⟩⟩,⟨⟨Z525,(R (R Z4519 u96 96) u102 102),Z7646,Z525⟩,⟨(R u93 Z1486 93),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2321 109),(R Z6232 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3729,(R Z7291 u64 64),(R u1 Z89 1)⟩,⟨(R u20 Z894 20),(R Z4773 u96 96),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1799,Z5571,Z1799,Z1799⟩,⟨Z2522,Z6436,Z2522,Z2522⟩⟩,⟨⟨Z285,Z3978,(R (R (R Z7434 u16 16) u28 28) u80 80),Z285⟩,⟨Z1139,Z4927,Z1139,Z1139⟩,⟨(R u103 Z2006 103),(R Z5810 u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z6636 u108 108),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z4229,(R (R Z7521 u28 28) u64 64),(R u1 Z421 1)⟩,⟨(R u93 Z1287 93),(R Z5116 u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2193,Z6086,Z2193,Z2193⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6821,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨(R Z562 u91 91),Z4563,(R (R Z7690 u28 28) u108 108),(R Z562 u91 91)⟩,⟨(R u29 Z1503 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z6286,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3462,(R Z7017 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,Z7327,(R u65 Z127 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R Z4815 u96 96),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1829,(R (R Z5613 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2555 113),Z6472,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z329,Z4047,(R (R Z7453 u16 16) u80 80),Z329⟩,⟨Z1160,(R Z4980 u96 96),Z1160,Z1160⟩,⟨(R u103 Z2028 103),Z5966,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u49 Z2895 49),Z6694,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z476,(R Z4336 u102 102),Z7575,Z476⟩,⟨Z1344,(R Z5160 u102 102),Z1344,Z1344⟩,⟨(R Z2239 u108 108),Z6134,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3246,(R Z6847 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4606 u56 56) u102 102) u120 120),Z7742,(R Z612 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2412 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3570,Z7110,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3578,Z7129,(R u1 Z6 1)⟩,⟨(R (R Z617 u80 80) u108 108),Z4649,(R Z7750 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1568 29),(R Z5459 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6320 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z141,Z3794,(R Z7361 u64 64),Z141⟩,⟨(R u20 Z990 20),(R (R Z4822 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1834,(R Z5624 u102 102),Z1834,Z1834⟩,⟨Z2575,Z6488,Z2575,Z2575⟩⟩,⟨⟨Z334,Z4070,(R (R Z7459 u16 16) u80 80),Z334⟩,⟨Z1172,(R Z5002 u96 96),Z1172,Z1172⟩,⟨Z2045,Z5980,Z2045,Z2045⟩,⟨Z2942,(R Z6720 u28 28),Z2942,Z2942⟩⟩,⟨⟨Z486,(R (R Z4354 u56 56) u120 120),(R (R Z7581 u28 28) u108 108),Z486⟩,⟨Z1353,(R (R Z5174 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2246,Z6152,Z2246,Z2246⟩,⟨(R u124 Z3296 124),(R Z6855 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R (R Z7193 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R Z718 u80 80),(R (R Z4694 u56 56) u120 120),(R Z7797 u108 108),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5499 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6354,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z191 u84 84),Z3842,(R (R Z7403 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1065,Z4861,Z1065,Z1065⟩,⟨(R Z1865 u108 108),(R (R Z5720 u96 96) u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2614 113),Z6534,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z360,Z4120,(R (R Z7477 u16 16) u80 80),Z360⟩,⟨Z1196,(R (R Z5047 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u109 Z2122 109),Z6016,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u27 Z3015 27),(R (R Z6780 u16 16) u80 80),(R u27 Z3015 27),(R u27 Z3015 27)⟩⟩,⟨⟨Z506,Z4448,(R Z7633 u28 28),Z506⟩,⟨(R u29 Z1468 29),Z5234,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),Z6194,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3351,(R (R Z6917 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R Z7238 u28 28),(R u65 Z63 65)⟩,⟨Z776,Z4750,Z776,Z776⟩,⟨(R Z1761 u102 102),(R Z5542 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2510 113),(R Z6408 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z258,Z3877,(R (R (R Z7422 u16 16) u64 64) u80 80),Z258⟩,⟨Z1117,Z4904,Z1117,Z1117⟩,⟨Z1936,(R (R Z5775 u56 56) u120 120),Z1936,Z1936⟩,⟨(R u113 Z2719 113),(R Z6576 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z392,Z4195,(R Z7501 u28 28),Z392⟩,⟨Z1230,(R (R Z5098 u56 56) u120 120),Z1230,Z1230⟩,⟨Z2179,Z6062,Z2179,Z2179⟩,⟨(R u124 Z3083 124),(R Z6805 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z534,(R Z4531 u96 96),Z7655,Z534⟩,⟨(R u93 Z1491 93),Z5276,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2326 109),Z6248,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3427,Z6973,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3739,(R (R Z7298 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z928,(R (R Z4780 u56 56) u120 120),Z928,Z928⟩,⟨Z1818,(R (R Z5583 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R Z6448 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z296 u102 102),Z4022,(R (R (R Z7439 u16 16) u28 28) u80 80),(R Z296 u102 102)⟩,⟨Z1144,Z4953,Z1144,Z1144⟩,⟨(R u103 Z2013 103),(R (R Z5849 u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2805,Z6656,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4239 u56 56) u120 120),Z7534,(R u65 Z447 65)⟩,⟨Z1316,(R (R Z5139 u96 96) u102 102),Z1316,Z1316⟩,⟨Z2209,(R Z6098 u64 64),Z2209,Z2209⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6831 u28 28),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z569,(R (R Z4576 u56 56) u120 120),(R Z7707 u28 28),Z569⟩,⟨(R u29 Z1508 29),Z5418,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6294 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3489,(R (R Z7038 u16 16) u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,(R Z7145 u108 108),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4658 u56 56) u120 120),(R Z7768 u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1595 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2456 u64 64),(R (R Z6328 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u20 Z161 20),Z3810,Z7375,(R u20 Z161 20)⟩,⟨(R u20 Z996 20),(R Z4829 u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1838,Z5638,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R Z6496 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4084,(R (R Z7463 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1180,(R Z5011 u96 96),Z1180,Z1180⟩,⟨(R u103 Z2063 103),(R Z5988 u28 28),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u62 Z2964 62),Z6736,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z492,Z4367,Z7589,Z492⟩,⟨Z1357,(R (R Z5183 u56 56) u120 120),Z1357,Z1357⟩,⟨Z2253,Z6170,Z2253,Z2253⟩,⟨Z3319,(R Z6862 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R (R Z7199 u16 16) u80 80),Z35⟩,⟨Z722,(R (R Z4718 u56 56) u120 120),(R Z7807 u64 64),Z722⟩,⟨Z1723,(R Z5512 u102 102),Z1723,Z1723⟩,⟨(R u49 Z2495 49),Z6368,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R (R Z7408 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1082 93),Z4867,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u108 108),(R (R (R Z5734 u56 56) u96 96) u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2628,(R Z6542 u108 108),Z2628,Z2628⟩⟩,⟨⟨Z369,(R Z4153 u102 102),(R (R Z7484 u16 16) u80 80),Z369⟩,⟨Z1200,(R Z5062 u96 96),Z1200,Z1200⟩,⟨Z2139,Z6024,Z2139,Z2139⟩,⟨(R Z3020 u60 60),(R (R Z6784 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z510,(R (R Z4454 u56 56) u120 120),(R Z7637 u28 28),Z510⟩,⟨(R u29 Z1474 29),Z5242,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6206 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3359,(R (R Z6934 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R Z7245 u28 28),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4759 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1786 u39 39),(R Z5553 u102 102),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2514 113),Z6416,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z265,Z3881,(R (R Z7426 u16 16) u80 80),Z265⟩,⟨Z1124,(R Z4912 u102 102),Z1124,Z1124⟩,⟨Z1945,(R Z5797 u102 102),Z1945,Z1945⟩,⟨(R u62 Z2742 62),Z6586,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4211 u96 96),Z7509,(R Z401 u80 80)⟩,⟨(R (R Z1251 u96 96) u120 120),Z5105,(R (R Z1251 u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨(R Z2184 u108 108),Z6070,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3091 124),(R Z6811 u108 108),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z545,(R (R (R Z4539 u56 56) u96 96) u120 120),Z7662,Z545⟩,⟨(R u93 Z1495 93),(R (R (R Z5281 u56 56) u102 102) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2331 45),(R Z6266 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3451,(R Z6984 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R (R Z7302 u16 16) u80 80),(R u1 Z104 1)⟩,⟨(R Z933 u84 84),(R Z4802 u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,(R Z5602 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z6456,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z300,Z4028,(R (R Z7445 u16 16) u80 80),Z300⟩,⟨Z1148,(R (R Z4962 u56 56) u120 120),Z1148,Z1148⟩,⟨(R u103 Z2020 103),(R (R Z5865 u56 56) u120 120),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2829 103),Z6666,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z460,Z4252,Z7552,Z460⟩,⟨(R Z1329 u28 28),(R Z5147 u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2229,Z6114,Z2229,Z2229⟩,⟨Z3211,(R Z6836 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4594 u102 102),(R (R Z7726 u28 28) u64 64),(R (R Z588 u16 16) u28 28)⟩,⟨(R u93 Z1532 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),(R (R Z6301 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3524,(R (R (R Z7071 u16 16) u28 28) u80 80),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R (R Z7173 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z671,Z4671,(R Z7775 u64 64),Z671⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z5477 u56 56) u102 102) u120 120),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6336 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z176,Z3816,Z7383,Z176⟩,⟨(R u20 Z1005 20),Z4837,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1848,Z5646,Z1848,Z1848⟩,⟨(R u49 Z2590 49),(R Z6510 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4096,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u103 Z345 103)⟩,⟨Z1184,(R (R (R Z5025 u56 56) u102 102) u120 120),Z1184,Z1184⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R u124 Z2976 124),(R Z6753 u28 28),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z498,(R (R Z4408 u56 56) u120 120),(R Z7605 u108 108),Z498⟩,⟨(R u27 Z1380 27),Z5216,(R u27 Z1380 27),(R u27 Z1380 27)⟩,⟨(R Z2263 u60 60),(R (R Z6176 u16 16) u80 80),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3324,Z6869,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,Z7212,(R u1 Z39 1)⟩,⟨(R Z746 u16 16),Z4734,(R (R Z7829 u64 64) u108 108),(R Z746 u16 16)⟩,⟨Z1734,Z5520,Z1734,Z1734⟩,⟨(R u49 Z2499 49),Z6386,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,(R (R (R Z7412 u16 16) u28 28) u80 80),(R u65 Z227 65)⟩,⟨Z1096,(R Z4875 u102 102),Z1096,Z1096⟩,⟨(R Z1894 u39 39),(R (R (R Z5743 u56 56) u96 96) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R Z2677 u84 84) u120 120),Z6552,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4168,(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z379 u16 16)⟩,⟨Z1204,Z5068,Z1204,Z1204⟩,⟨Z2152,(R (R Z6042 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u124 Z3031 124),(R (R Z6788 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z519,Z4468,Z7643,Z519⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5259 u96 96) u102 102),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2318 109),Z6222,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,Z7278,(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4769,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1796 103),Z5566,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2518 113),Z6426,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z276,Z3886,(R (R Z7431 u16 16) u80 80),Z276⟩,⟨Z1134,Z4922,Z1134,Z1134⟩,⟨Z1949,(R (R (R Z5803 u56 56) u102 102) u120 120),Z1949,Z1949⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6606,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z405 u80 80),(R Z4220 u102 102),(R Z7516 u28 28),(R Z405 u80 80)⟩,⟨(R u29 (R u27 Z1255 27) 29),Z5110,(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,⟨(R Z2188 u108 108),Z6080,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R Z3101 u108 108) 124),(R Z6817 u64 64),(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4552 u96 96),(R Z7677 u64 64),(R Z559 u91 91)⟩,⟨Z1500,(R (R Z5294 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6278,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3456,Z7004,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7315,(R u65 Z118 65)⟩,⟨(R u27 (R u20 Z944 20) 27),Z4808,(R u27 (R u20 Z944 20) 27),(R u27 (R u20 Z944 20) 27)⟩,⟨Z1826,(R Z5608 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2552 113),(R Z6466 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4035 u56 56) u120 120),(R (R Z7450 u16 16) u80 80),(R Z322 u39 39)⟩,⟨Z1154,(R Z4970 u102 102),Z1154,Z1154⟩,⟨(R u103 Z2025 103),Z5960,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2833 103),Z6676,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z471,(R Z4333 u102 102),(R Z7571 u108 108),Z471⟩,⟨Z1336,(R (R Z5153 u56 56) u120 120),Z1336,Z1336⟩,⟨(R Z2236 u108 108),(R Z6126 u28 28),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6841 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z594,(R Z4598 u102 102),Z7736,Z594⟩,⟨(R u29 (R u27 Z1554 27) 29),(R Z5434 u102 102),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z6308 u16 16) u28 28) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,(R (R Z7080 u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R (R Z7189 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z695 u16 16),(R (R Z4680 u56 56) u120 120),Z7782,(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5493,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2482 u108 108),(R (R Z6344 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z185,Z3823,(R (R Z7399 u16 16) u80 80),Z185⟩,⟨(R (R u20 Z1015 20) u28 28),(R Z4854 u96 96),(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1856,(R (R (R Z5713 u56 56) u96 96) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2604 113),(R Z6520 u28 28),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z354,(R (R Z4106 u56 56) u120 120),(R (R (R Z7472 u16 16) u80 80) u108 108),Z354⟩,⟨Z1192,Z5041,Z1192,Z1192⟩,⟨(R u109 Z2110 109),Z6006,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2988 124),(R Z6772 u108 108),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z502,(R Z4434 u102 102),(R (R Z7617 u64 64) u108 108),Z502⟩,⟨(R (R u27 Z1384 27) u28 28),(R Z5226 u102 102),(R (R u27 Z1384 27) u28 28),(R (R u27 Z1384 27) u28 28)⟩,⟨(R u45 Z2297 45),Z6186,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,(R Z6883 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,Z7221,(R u1 Z43 1)⟩,⟨(R Z771 u80 80),(R Z4742 u102 102),(R Z7841 u64 64),(R Z771 u80 80)⟩,⟨Z1753,(R Z5536 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2506 113),Z6401,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3873,(R (R (R Z7416 u16 16) u80 80) u108 108),Z247⟩,⟨Z1108,(R (R Z4890 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1927,(R Z5760 u102 102),Z1927,Z1927⟩,⟨(R u49 Z2693 49),Z6562,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z385,(R (R Z4175 u56 56) u120 120),Z7495,Z385⟩,⟨(R u20 Z1212 20),(R Z5091 u96 96),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2159,Z6054,Z2159,Z2159⟩,⟨(R Z3051 u91 91),(R Z6795 u28 28),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4525 u96 96),(R Z7651 u64 64),(R u27 Z528 27)⟩,⟨(R u93 Z1487 93),(R Z5267 u96 96),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2322 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3397,Z6950,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3730,(R (R Z7293 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u20 Z897 20),Z4774,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1800,(R (R Z5573 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u49 Z2523 49),Z6438,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z287,Z3998,(R (R (R Z7435 u16 16) u28 28) u80 80),Z287⟩,⟨Z1140,(R Z4928 u102 102),Z1140,Z1140⟩,⟨(R u103 Z2007 103),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6638 u108 108),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4230,Z7522,(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z5117,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2197,Z6090,Z2197,Z2197⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6822 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z563 u91 91),Z4564,(R Z7692 u28 28),(R Z563 u91 91)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5302,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6288,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3463,(R (R Z7021 u64 64) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R Z7344 u28 28),(R u65 Z128 65)⟩,⟨(R (R Z984 u84 84) u91 91),Z4816,(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1830,(R Z5618 u102 102),Z1830,Z1830⟩,⟨(R u113 Z2556 113),Z6474,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4048,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u103 Z330 103)⟩,⟨Z1161,Z4981,Z1161,Z1161⟩,⟨(R u103 Z2029 103),(R (R Z5970 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),(R Z6708 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z477,Z4342,Z7576,Z477⟩,⟨Z1345,(R (R (R Z5161 u56 56) u102 102) u120 120),Z1345,Z1345⟩,⟨(R Z2240 u108 108),Z6136,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3258,Z6848,Z3258,Z3258⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R Z4607 u56 56) u102 102) u120 120),Z7743,(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 (R u27 Z1564 27) 29),Z5442,(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6313 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3572,Z7112,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R Z7130 u108 108),(R u1 Z7 1)⟩,⟨Z618,Z4652,(R (R Z7753 u64 64) u108 108),Z618⟩,⟨(R u29 Z1569 29),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2424 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3795,(R Z7363 u108 108),(R u20 Z158 20)⟩,⟨(R u20 Z992 20),Z4825,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1835,Z5633,Z1835,Z1835⟩,⟨(R u49 Z2576 49),(R Z6490 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4078 u96 96),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u103 Z335 103)⟩,⟨Z1175,(R (R Z5003 u96 96) u102 102),Z1175,Z1175⟩,⟨Z2048,Z5982,Z2048,Z2048⟩,⟨Z2946,Z6723,Z2946,Z2946⟩⟩,⟨⟨Z488,(R (R Z4355 u56 56) u120 120),(R Z7582 u28 28),Z488⟩,⟨Z1354,Z5177,Z1354,Z1354⟩,⟨Z2247,Z6154,Z2247,Z2247⟩,⟨(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z6856 u108 108),(R (R (R Z3314 u96 96) u120 120) u126 126),(R (R (R Z3314 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3639,(R (R Z7194 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z719 u80 80),(R (R Z4695 u56 56) u120 120),(R Z7798 u108 108),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5502,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6358 u28 28),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z192 u84 84),Z3843,(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z192 u84 84)⟩,⟨(R u93 Z1070 93),Z4862,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u108 108),(R (R (R (R Z5721 u56 56) u96 96) u102 102) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2615 113),Z6536,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z363,Z4138,(R (R (R Z7478 u16 16) u64 64) u80 80),Z363⟩,⟨Z1197,(R (R Z5053 u56 56) u120 120),Z1197,Z1197⟩,⟨(R u109 Z2128 109),Z6018,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3016,(R (R Z6781 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z507,Z4450,(R Z7634 u28 28),Z507⟩,⟨(R u29 Z1469 29),(R Z5236 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),Z6196,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3352,(R Z6921 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3706,(R Z7239 u28 28),(R u65 Z64 65)⟩,⟨Z830,Z4753,Z830,Z830⟩,⟨Z1762,Z5544,Z1762,Z1762⟩,⟨(R u113 Z2511 113),Z6410,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z261,Z3878,(R (R (R Z7423 u16 16) u28 28) u80 80),Z261⟩,⟨Z1119,Z4906,Z1119,Z1119⟩,⟨Z1937,(R (R Z5779 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2720 113),Z6578,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z395,Z4202,Z7503,Z395⟩,⟨(R (R Z1248 u84 84) u96 96),Z5101,(R (R Z1248 u84 84) u96 96),(R (R Z1248 u84 84) u96 96)⟩,⟨Z2180,Z6064,Z2180,Z2180⟩,⟨(R u124 Z3085 124),Z6806,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z539,(R Z4532 u96 96),(R Z7659 u64 64),Z539⟩,⟨(R u93 Z1492 93),(R Z5278 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2328 109),(R Z6252 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3433,Z6974,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3741,(R (R Z7299 u16 16) u80 80),(R u1 Z101 1)⟩,⟨(R Z930 u84 84),Z4783,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1819,(R Z5598 u96 96),Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R Z6450 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z297 u102 102),Z4023,(R (R (R Z7442 u16 16) u28 28) u80 80),(R Z297 u102 102)⟩,⟨Z1145,(R Z4955 u96 96),Z1145,Z1145⟩,⟨(R u103 Z2015 103),(R (R Z5853 u56 56) u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R (R Z2810 u39 39) u56 56),Z6658,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4240 u56 56) u120 120),(R Z7546 u108 108),(R u65 Z452 65)⟩,⟨Z1317,(R Z5141 u96 96),Z1317,Z1317⟩,⟨Z2211,(R Z6100 u64 64),Z2211,Z2211⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6832 u28 28) u108 108),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z574,Z4586,(R (R Z7711 u28 28) u64 64),Z574⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5420 u96 96),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2382,(R (R Z6296 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3495,(R Z7057 u28 28),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,Z7146,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4659 u56 56) u120 120),(R Z7769 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5474 u102 102),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R Z2457 u16 16),(R (R Z6330 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z163,Z3811,(R Z7376 u64 64),Z163⟩,⟨(R u20 Z999 20),Z4831,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1840,(R (R Z5639 u56 56) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2586 49),(R Z6500 u28 28),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4086 u102 102),(R (R Z7464 u16 16) u80 80),(R u103 Z342 103)⟩,⟨Z1181,Z5014,Z1181,Z1181⟩,⟨(R u103 Z2065 103),Z5990,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u62 Z2965 62),Z6740,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z495,Z4397,(R Z7590 u108 108),Z495⟩,⟨Z1358,(R (R Z5189 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2255,Z6172,Z2255,Z2255⟩,⟨Z3320,(R Z6863 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R (R Z7200 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z724,(R (R Z4719 u56 56) u120 120),(R Z7811 u64 64),Z724⟩,⟨Z1729,Z5514,Z1729,Z1729⟩,⟨(R u49 Z2496 49),(R Z6374 u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3850,(R (R Z7409 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u93 Z1083 93),(R Z4869 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u108 108),(R Z5737 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6544 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z372,Z4162,(R (R (R Z7485 u16 16) u64 64) u80 80),Z372⟩,⟨Z1201,Z5063,Z1201,Z1201⟩,⟨Z2146,(R Z6026 u64 64),Z2146,Z2146⟩,⟨(R u124 Z3026 124),(R (R Z6785 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z511,(R (R Z4455 u56 56) u120 120),(R Z7639 u28 28),Z511⟩,⟨(R u29 Z1475 29),(R (R Z5243 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2315 109),(R Z6208 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3373,(R (R (R Z6935 u16 16) u28 28) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z7250 u108 108),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4761,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1787 u39 39),(R Z5554 u102 102),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2515 113),Z6418,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z267,Z3882,(R (R (R Z7427 u16 16) u80 80) u108 108),Z267⟩,⟨Z1128,Z4916,Z1128,Z1128⟩,⟨Z1946,(R (R (R Z5798 u56 56) u102 102) u120 120),Z1946,Z1946⟩,⟨(R u62 Z2751 62),Z6592,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z402,(R Z4212 u96 96),(R Z7511 u64 64),Z402⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R Z5106 u102 102),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,⟨(R Z2185 u108 108),(R Z6074 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3093 124),Z6812,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z547,(R (R (R Z4540 u56 56) u96 96) u120 120),(R Z7667 u108 108),Z547⟩,⟨(R u93 Z1496 93),(R Z5284 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6268 u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3452,(R (R Z6991 u28 28) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R (R Z7305 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z934,(R Z4804 u102 102),Z934,Z934⟩,⟨Z1823,(R Z5603 u96 96),Z1823,Z1823⟩,⟨(R u113 Z2549 113),Z6458,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z302,Z4032,(R (R (R Z7446 u16 16) u80 80) u108 108),Z302⟩,⟨Z1149,Z4965,Z1149,Z1149⟩,⟨(R u103 Z2021 103),Z5954,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u103 Z2830 103),Z6668,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z465,Z4318,(R Z7556 u64 64),Z465⟩,⟨(R Z1330 u28 28),(R Z5148 u102 102),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2230,Z6120,Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6838 u28 28) u64 64),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4595 u102 102),(R (R Z7731 u28 28) u64 64),(R (R Z590 u16 16) u28 28)⟩,⟨(R u93 Z1534 93),Z5430,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3527,(R (R Z7072 u16 16) u80 80),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3617,Z7183,(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z4672,(R Z7776 u108 108),(R Z692 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5480 u102 102),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6338 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3818,(R Z7387 u64 64),Z178⟩,⟨(R u20 Z1008 20),(R Z4849 u96 96),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1850,(R (R Z5649 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R Z6512 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4099,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u103 Z346 103)⟩,⟨Z1187,(R Z5028 u102 102),Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z5998,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2982,(R Z6763 u64 64),Z2982,Z2982⟩⟩,⟨⟨Z499,(R Z4426 u96 96),Z7606,Z499⟩,⟨(R (R u27 Z1381 27) u28 28),(R (R Z5218 u56 56) u120 120),(R (R u27 Z1381 27) u28 28),(R (R u27 Z1381 27) u28 28)⟩,⟨(R Z2265 u60 60),Z6178,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3325,(R Z6873 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3656,(R Z7216 u28 28),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),Z4738,(R (R Z7832 u64 64) u108 108),(R Z747 u16 16)⟩,⟨Z1735,(R Z5532 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2500 49),Z6392,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R (R Z7413 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1099,Z4884,Z1099,Z1099⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R (R Z5749 u56 56) u96 96) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2681,Z6556,Z2681,Z2681⟩⟩,⟨⟨Z380,Z4172,Z7489,Z380⟩,⟨(R u20 Z1206 20),(R (R Z5069 u56 56) u120 120),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2156,Z6046,Z2156,Z2156⟩,⟨(R u124 Z3033 124),(R (R Z6791 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4515 u96 96),Z7644,(R u27 Z522 27)⟩,⟨(R u93 Z1484 93),(R Z5261 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2319 109),Z6224,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3390,(R (R Z6941 u16 16) u80 80),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z87,Z3725,Z7280,Z87⟩,⟨(R u113 (R u65 Z876 65) 113),Z4770,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1797 103),Z5567,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2519 113),Z6428,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z281,Z3947,(R (R Z7432 u16 16) u80 80),Z281⟩,⟨Z1136,Z4924,Z1136,Z1136⟩,⟨Z1950,(R Z5806 u102 102),Z1950,Z1950⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z6630 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z406,Z4226,(R Z7517 u28 28),Z406⟩,⟨(R u29 (R u27 Z1267 27) 29),(R (R Z5111 u56 56) u120 120),(R u29 (R u27 Z1267 27) 29),(R u29 (R u27 Z1267 27) 29)⟩,⟨Z2189,Z6082,Z2189,Z2189⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6818 u28 28),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z560,(R Z4553 u102 102),(R Z7681 u64 64),Z560⟩,⟨(R u29 Z1501 29),Z5297,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z6282,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3458,(R Z7009 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,Z7320,(R u65 Z125 65)⟩,⟨(R u27 Z953 27),(R (R Z4809 u56 56) u120 120),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨Z1827,Z5610,Z1827,Z1827⟩,⟨(R u113 Z2553 113),(R Z6468 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4036 u56 56) u120 120),(R (R Z7451 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1155,Z4974,Z1155,Z1155⟩,⟨(R u103 Z2026 103),Z5962,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2835 u120 120),Z6680,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z472,(R Z4334 u102 102),Z7572,Z472⟩,⟨Z1341,(R Z5158 u102 102),Z1341,Z1341⟩,⟨(R Z2237 u108 108),Z6130,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3237 u61 61),Z6842,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z599,(R Z4600 u102 102),(R Z7740 u64 64),Z599⟩,⟨(R u29 Z1555 29),Z5436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6309 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3540,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R (R Z7190 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z696,Z4690,(R Z7786 u64 64),Z696⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5494,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z188 u84 84),Z3824,(R (R (R Z7400 u16 16) u28 28) u80 80),(R Z188 u84 84)⟩,⟨Z1042,(R (R (R Z4855 u56 56) u96 96) u120 120),Z1042,Z1042⟩,⟨Z1857,(R Z5716 u96 96),Z1857,Z1857⟩,⟨(R u113 Z2605 113),(R Z6524 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z356,(R (R Z4107 u56 56) u120 120),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z356⟩,⟨Z1193,Z5042,Z1193,Z1193⟩,⟨(R u109 Z2115 109),Z6008,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2997 u126 126),Z6774,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z503,(R Z4435 u102 102),Z7618,Z503⟩,⟨(R (R u27 Z1385 27) u28 28),Z5228,(R (R u27 Z1385 27) u28 28),(R (R u27 Z1385 27) u28 28)⟩,⟨(R u45 Z2299 45),Z6188,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3333,(R (R Z6886 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,Z7224,(R u1 Z44 1)⟩,⟨(R Z772 u80 80),Z4744,(R Z7842 u64 64),(R Z772 u80 80)⟩,⟨Z1754,(R Z5537 u96 96),Z1754,Z1754⟩,⟨(R u113 Z2507 113),Z6402,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z249,Z3874,(R (R Z7417 u16 16) u80 80),Z249⟩,⟨Z1111,(R (R Z4894 u56 56) u120 120),Z1111,Z1111⟩,⟨Z1928,Z5768,Z1928,Z1928⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z386,(R (R Z4176 u56 56) u120 120),Z7496,Z386⟩,⟨(R u20 Z1213 20),(R Z5093 u102 102),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2161,Z6056,Z2161,Z2161⟩,⟨(R u124 Z3079 124),(R Z6799 u108 108),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u27 Z529 27),(R Z4526 u96 96),Z7652,(R u27 Z529 27)⟩,⟨(R u93 Z1488 93),(R Z5268 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2323 109),Z6238,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3412,(R Z6952 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R Z7294 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z908,(R Z4775 u102 102),Z908,Z908⟩,⟨(R u103 Z1808 103),Z5576,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2524 49),Z6440,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z290,(R Z4006 u96 96),(R (R (R Z7436 u16 16) u28 28) u80 80),Z290⟩,⟨Z1141,Z4932,Z1141,Z1141⟩,⟨(R u103 Z2008 103),(R (R Z5839 u56 56) u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z6642 u108 108),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4231,(R Z7524 u108 108),(R u65 Z440 65)⟩,⟨(R Z1304 u91 91),Z5122,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6823,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z564 u91 91),Z4572,(R (R Z7696 u28 28) u64 64),(R Z564 u91 91)⟩,⟨(R u29 Z1505 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R Z6290 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3464,Z7022,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R Z7348 u28 28),(R u65 Z129 65)⟩,⟨(R Z985 u84 84),(R Z4817 u102 102),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1831,(R Z5619 u102 102),Z1831,Z1831⟩,⟨(R u113 Z2557 113),Z6476,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z331,Z4050,(R (R Z7455 u16 16) u80 80),Z331⟩,⟨Z1164,(R Z4982 u102 102),Z1164,Z1164⟩,⟨Z2030,(R (R Z5972 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u113 Z2927 113),Z6713,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z478,Z4345,(R Z7577 u64 64),Z478⟩,⟨Z1347,(R Z5164 u102 102),Z1347,Z1347⟩,⟨Z2241,(R Z6142 u108 108),Z2241,Z2241⟩,⟨Z3260,(R Z6849 u108 108),Z3260,Z3260⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R (R Z4608 u56 56) u102 102) u120 120),(R Z7747 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 (R u27 Z1565 27) 29),(R (R Z5455 u96 96) u102 102),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,⟨(R u109 Z2420 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3574,Z7113,Z3574,Z3574⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38431 ok38431)
