import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s34324 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408249) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 123158187999296) (lf 11745452171) (lf 11745452171)) (node (lf 121509793800333) (lf 138004682096672) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127639725) (lf 972859988789952534) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140924421) (lf 14362001475) (lf 1140924421) (lf 1140924421)) (node (lf 134702322573461) (lf 117653516173342) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834291348) (lf 1108016360619688046) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104664576213) (lf 15838576672) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1543675923) (lf 9663922192) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 1135001672419491884) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 82472767504396) (lf 8389402717) (lf 8389402717)) (node (lf 210014103650366) (lf 107763280150566) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 86441664369572614550798358) (lf 11677319198) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 565315) (lf 963886874261880910) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 8707836058382994440206) (lf 6778560549) (lf 6778560549)) (node (lf 3350935) (lf 1153049060304551992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 130304812884109) (lf 131955623329876) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644899552838074382) (lf 1130537658029604902) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298226494919463764140) (lf 108861718052886) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 95117487743115) (lf 13086867486) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424767508503) (lf 963865983540641832) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 9076464691784659927048) (lf 119311441649815) (lf 119311441649815)) (node (lf 974903) (lf 1071964470836232224) (lf 974903) (lf 974903))) (node (node (lf 954862087049461892) (lf 819734300642754576) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056371) (lf 1080959575597367342) (lf 2056371) (lf 2056371)) (node (lf 778327) (lf 7969876222341210996748) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 127555697705016) (lf 3350935) (lf 3350935))) (node (node (lf 1351843) (lf 13690830888) (lf 1351843) (lf 1351843)) (node (lf 14295867589) (lf 1130512367248523272) (lf 14295867589) (lf 14295867589)) (node (lf 7047274535) (lf 1153003977911222292) (lf 7047274535) (lf 7047274535)) (node (lf 3293511) (lf 8781695132953935151192) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13221568645) (lf 963849490866397200) (lf 13221568645) (lf 13221568645)) (node (lf 131403384938639) (lf 138546786926622) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 16375832692) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268718) (lf 8781541974282720559126) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 43433863553039) (lf 1135014320024813612) (lf 43433863553039) (lf 43433863553039)) (node (lf 135801968418967) (lf 1080969471201902632) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288981) (lf 891787497707929608) (lf 6510288981) (lf 6510288981)) (node (lf 7986815033) (lf 140753326932000) (lf 7986815033) (lf 7986815033))) (node (node (lf 963870385950048390) (lf 6641611572038928285712) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091061) (lf 9298113875234985246772) (lf 16980091061) (lf 16980091061)) (node (lf 140752589668568) (lf 8781325797102559870990) (lf 140752589668568) (lf 140752589668568)) (node (lf 3408159) (lf 17181491270) (lf 3408159) (lf 3408159))) (node (node (lf 8412526040113556504708) (lf 131952938975276) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 137998239006734) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 7969741118750436147220) (lf 15503777959) (lf 15503777959)) (lf 3539287))) (node (node (node (lf 4764917767) (lf 12080021539) (lf 4764917767) (lf 4764917767)) (node (lf 12282388627) (lf 1135006070465789982) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130537660177088582) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753663541484) (lf 891802890870751264) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9346855575561) (lf 112161125417036) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543157) (lf 1080987063388209192) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 130851011411976) (lf 1810635) (lf 1810635)) (node (lf 1711436585663037532) (lf 17181212708) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 5973155861) (lf 9297978747454954586128) (lf 5973155861) (lf 5973155861)) (node (lf 105565935550638) (lf 9298167919530025418806) (lf 105565935550638) (lf 105565935550638)) (node (lf 1925315) (lf 91268994875406) (lf 1925315) (lf 1925315)) (node (lf 3457325) (lf 135255903092846) (lf 3457325) (lf 3457325))) (node (node (lf 22542605918217) (lf 117659824472116) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557845942408) (lf 1130493676490096662) (lf 127557845942408) (lf 127557845942408)) (node (lf 62129722712109) (lf 8560262109091584475156) (lf 62129722712109) (lf 62129722712109)) (lf 3260771)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 116561923440716) (lf 24741897609229) (lf 24741897609229)) (node (lf 1062962225558880396) (lf 17181925408) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 132507057823917) (lf 1107967979624333334) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9731907717) (lf 15033983072) (lf 9731907717) (lf 9731907717)) (node (lf 134702591025317) (lf 1080980466318344222) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 630578716770140168) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664461493) (lf 2097184) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 100065222246416) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455200006170) (lf 8264952088618760306734) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101305045) (lf 828739301008474124) (lf 15101305045) (lf 15101305045)) (node (lf 141304224555201) (lf 129753513033766) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 4362346527) (lf 13690830878) (lf 4362346527) (lf 4362346527)) (node (lf 1614019) (lf 1135024762163740750) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 9003056021156922195982) (lf 15638241445) (lf 15638241445)) (node (lf 3473729) (lf 9076843027138708570180) (lf 3473729) (lf 3473729)))) (node (node (node (lf 872488965) (lf 10939924496) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674252) (lf 138552827412566) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7584096335) (lf 13154607172) (lf 7584096335) (lf 7584096335)) (node (lf 7584210991) (lf 130851950936086) (lf 7584210991) (lf 7584210991))) (node (node (lf 112709673787525) (lf 138551552344094) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104703966975552176150) (lf 864790088797028392) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8191327264458147414166) (lf 6789077433839769534472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805995245751) (lf 1062958370958917664) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 2080563207) (lf 954842291477135376) (lf 2080563207) (lf 2080563207)) (node (lf 9224227824150015983770) (lf 8855401021365870575662) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778271) (lf 1153040261258608652) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 135252279214136) (lf 3547567) (lf 3547567))) (node (node (lf 29140078370853) (lf 15033172008) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295801989) (lf 1130534357481406472) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 972858889278324756) (lf 7986798663) (lf 7986798663)) (node (lf 3211601) (lf 1153052360986968152) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074183301) (lf 1134996725959720976) (lf 11074183301) (lf 11074183301)) (node (lf 1071952929991475342) (lf 1008900880973791262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430150867) (lf 2097307) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946281) (lf 9076770944255903072278) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 43433863667727) (lf 954862087988478004) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653869361651925158) (lf 1008918473160097832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 1071931485487104008) (lf 123709622509781) (lf 123709622509781)) (node (lf 7852466233) (lf 140753863868448) (lf 7852466233) (lf 7852466233))) (node (node (lf 5972877333) (lf 7822203192758487072784) (lf 5972877333) (lf 5972877333)) (node (lf 4362592303) (lf 7896071254737473241142) (lf 4362592303) (lf 4362592303)) (node (lf 876647) (lf 9529720846) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 135254426697816) (lf 3522847) (lf 3522847))) (node (node (lf 88859811084653856798556166) (lf 105564793733166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638143175) (lf 1130512367651176462) (lf 15638143175) (lf 15638143175)) (node (lf 13282160193960349040680) (lf 118757188632596) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3490139))) (node (node (node (lf 11208302727) (lf 12886237248) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 954863182198259742) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1130537661385048152) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986896979) (lf 1098968476816801824) (lf 7986896979) (lf 7986896979))) (node (node (lf 2214731791) (lf 1080976073842098252) (lf 2214731791) (lf 2214731791)) (node (lf 466997) (lf 7527082324569524437036) (lf 466997) (lf 466997)) (node (lf 1827019) (lf 7305739390291907379208) (lf 1827019) (lf 1827019)) (node (lf 14020088509751603462204) (lf 9002839860469435924516) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 5973155849) (lf 918813494055895056) (lf 5973155849) (lf 5973155849)) (node (lf 11806208975238779568160) (lf 1008911876090347584) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1597603) (lf 118756785979406) (lf 1597603) (lf 1597603)) (node (lf 3375413) (lf 7969876246530466807864) (lf 3375413) (lf 3375413))) (node (node (lf 57727112241161) (lf 105565330604086) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053954476615417994) (lf 1130537656955863062) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930605) (lf 8781695095570539806740) (lf 68727060930605) (lf 68727060930605)) (lf 3228009)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 11068532865973856059428) (lf 138552156323916) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 5302214727) (lf 972867689868099620) (lf 5302214727) (lf 5302214727)) (node (lf 139104127590605) (lf 7305649325995941199894) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624254603) (lf 16912769148) (lf 13624254603) (lf 13624254603)) (node (lf 6936804533563976614036) (lf 1135039055815114782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 5534689829625983565832) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513980596) (lf 1044936275599491104) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 116557896908816) (lf 1220629) (lf 1220629)) (node (lf 1548443) (lf 7822284274044454305838) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 140746883858444) (lf 16980353237) (lf 16980353237)) (node (lf 141304157438144) (lf 17181229094) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 53330676293663) (lf 15033171998) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 9298240000213807661152) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 82473304375316) (lf 16443547845) (lf 16443547845)) (node (lf 3178821) (lf 1153055658179723332) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483134469) (lf 774698305241579536) (lf 2483134469) (lf 2483134469)) (node (lf 61026049777679) (lf 95660598951966) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510190609) (lf 14496784472) (lf 6510190609) (lf 6510190609)) (node (lf 7449927727) (lf 7969822184643240591382) (lf 7449927727) (lf 7449927727))) (node (node (lf 918813498284261508) (lf 10939383848) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135802102669491) (lf 864791188308672552) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 8781325793804024987656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135805928128694) (lf 1044953867785797664) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 47832447049751) (lf 864770297587630096) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389140541) (lf 7896071253637961613364) (lf 8389140541) (lf 8389140541)) (node (lf 6510288929) (lf 8781713105571002810380) (lf 6510288929) (lf 6510288929)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913))) (node (node (lf 88255274414891845003001860) (lf 98967589650476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 1130494775330652172) (lf 1630279) (lf 1630279)) (node (lf 16577798375) (lf 1107966880112705556) (lf 16577798375) (lf 16577798375)) (node (lf 3342675) (lf 9003083092232709718120) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1105927) (lf 327715) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 95662746484766) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1130534360702631992) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171752) (lf 8781713111068560949270) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 96216999387271) (lf 963877534855512118) (lf 96216999387271) (lf 96216999387271)) (node (lf 9076653868811560468630) (lf 123151745400872) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123159866687700) (lf 90169080578056) (lf 123159866687700) (lf 123159866687700)) (node (lf 13872483031964266987576) (lf 107763145932836) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 3825393673) (lf 810727102998806544) (lf 3825393673) (lf 3825393673)) (node (lf 4228309023) (lf 9298077847537477845046) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 1062927584633028622) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 134155988795496) (lf 3309861) (lf 3309861))) (node (node (lf 127005875364007) (lf 117659421818926) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564237449) (lf 85222083526676) (lf 14564237449) (lf 14564237449)) (node (lf 7449976939) (lf 134150351650836) (lf 7449976939) (lf 7449976939)) (lf 3408225))) (node (node (node (lf 13355835527) (lf 13691805772) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 105558351282206) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307415701) (lf 1130537662458789992) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880243) (lf 828753594659684384) (lf 16577880243) (lf 16577880243))) (node (node (lf 2214731785) (lf 131948912164899) (lf 2214731785) (lf 2214731785)) (node (lf 466985) (lf 7527091331768779194412) (lf 466985) (lf 466985)) (node (lf 2056403) (lf 9076626821371245559816) (lf 2056403) (lf 2056403)) (node (lf 141304224653501) (lf 8560181053094384680996) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10330573028833030733832) (lf 1008885487811280912) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 141300197744825) (lf 8855392024062220468288) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852597349) (lf 134149948997646) (lf 7852597349) (lf 7852597349)) (node (lf 3359031) (lf 9076689898154307928120) (lf 3359031) (lf 3359031))) (node (node (lf 57728185999369) (lf 117659958689846) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315497029) (lf 137999715434528) (lf 7315497029) (lf 7315497029)) (node (lf 68726792233005) (lf 1153052356423565332) (lf 68726792233005) (lf 68726792233005)) (lf 3309933)))) (node (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 16107044942) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302181903) (lf 972868789379727398) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368016167116) (lf 1153011674626949142) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 13086556190) (lf 1155085) (lf 1155085)) (node (lf 9002857884217955877012) (lf 1135001672419213352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 7969660047360073564168) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1107986671322202144) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 138548129792016) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564827) (lf 8855355985369596788782) (lf 1564827) (lf 1564827)) (node (lf 6510338127) (lf 127552744914956) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 1153056755678101542) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 11677319208) (lf 303139) (lf 303139)) (node (lf 11953868503918561476612) (lf 85221278220296) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 8707538824106122330132) (lf 1892455) (lf 1892455)) (node (lf 3342661) (lf 9076770970644182138950) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 819734301515366416) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971431) (lf 5234819102) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513262256589733904) (lf 15838961772) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 132507192058031) (lf 9076680872263355498518) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1171471) (lf 918828892922937388) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 1008906378532012072) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 738665108095631368) (lf 5973401685) (lf 5973401685)) (node (lf 7986913385) (lf 140751984590880) (lf 7986913385) (lf 7986913385))) (node (node (lf 117657878806662) (lf 7527046280379342618640) (lf 117657878806662) (lf 117657878806662)) (node (lf 12953559221) (lf 1008905279020580916) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 82472901722126) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3244303) (lf 127556637229126) (lf 3244303) (lf 3244303))) (node (node (lf 810742502000967812) (lf 11543363628) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12027736550504384708614) (lf 1130531059214909452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 7969732111551181389844) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 1153052362329145452) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4764803079) (lf 11544059948) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 1135002771930857502) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 46734814781461) (lf 1130537660042870852) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 1153056754604359702) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95667176464522) (lf 1008911880586788928) (lf 95667176464522) (lf 95667176464522)) (node (lf 4362543159) (lf 1080980466318344232) (lf 4362543159) (lf 4362543159)) (node (lf 680011) (lf 108860778528776) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 129753378816036) (lf 2056435) (lf 2056435))) (node (node (lf 3825475605) (lf 7084369458605781860368) (lf 3825475605) (lf 3825475605)) (node (lf 516127) (lf 1080963973643878454) (lf 516127) (lf 516127)) (node (lf 1990887) (lf 90169483231246) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 134156257230956) (lf 3309863) (lf 3309863))) (node (node (lf 1035923583015338118) (lf 105565196386356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760544960648) (lf 1130531059751780372) (lf 118760544960648) (lf 118760544960648)) (node (lf 16040943819) (lf 8560117993903508357140) (lf 16040943819) (lf 16040943819)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 14228414548) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716973740197) (lf 1135012667535654942) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 1130537662727225452) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8389566549) (lf 13153894432) (lf 8389566549) (lf 8389566549))) (node (node (lf 79724123619464) (lf 1135023665269669972) (lf 79724123619464) (lf 79724123619464)) (node (lf 12416630964) (lf 8265060173910305767468) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956932425629850) (lf 1153040260990173192) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 1153052357497307172) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1269907) (lf 9298167898639304491024) (lf 1269907) (lf 1269907)) (node (lf 1153027620231151800) (lf 8265096220299510841420) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693637) (lf 8781478919489890746382) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 9076770962947600744504) (lf 3391803) (lf 3391803))) (node (node (lf 3020251147) (lf 112163071557696) (lf 3020251147) (lf 3020251147)) (node (lf 130305886871749) (lf 138001997414432) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091627) (lf 738672804677025814) (lf 139104396091627) (lf 139104396091627)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 15772016811) (lf 131954281152576) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 134150821412896) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307900154029) (lf 1044917583901622294) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2751602697) (lf 14362894422) (lf 2751602697) (lf 2751602697)) (node (lf 103916265447589) (lf 123151745400862) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 1130538762373087342) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 15972810784) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659219) (lf 9664004112) (lf 10134659219) (lf 10134659219)) (node (lf 516147) (lf 8265096202707324796972) (lf 516147) (lf 516147)) (node (lf 6241820749) (lf 738667307118886924) (lf 6241820749) (lf 6241820749)) (node (lf 1720439936224313406) (lf 108862791794726) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 86441664369572614550798350) (lf 12080021534) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 581699) (lf 1080980466318344270) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 8781623034677966864398) (lf 15906709733) (lf 15906709733)) (node (lf 3375425) (lf 9076897063737167347768) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 846771849111306380) (lf 138552693194836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510207053) (lf 1130538757541249062) (lf 6510207053) (lf 6510207053)) (node (lf 9298240007367613317292) (lf 118757322850326) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112709673787531) (lf 117660831105054) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633159703) (lf 1008901980485435432) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 1153002877594271752) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 140750642249760) (lf 7986667575) (lf 7986667575))) (node (node (lf 116560313360516) (lf 864770297587548176) (lf 116560313360516) (lf 116560313360516)) (node (lf 1400987) (lf 1135002771931119662) (lf 1400987) (lf 1400987)) (node (lf 6376054815) (lf 8560172032700990390284) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 129754720993336) (lf 3416479) (lf 3416479))) (node (node (lf 1368227) (lf 639016) (lf 1368227) (lf 1368227)) (node (lf 15369609413) (lf 972862740790706184) (lf 15369609413) (lf 15369609413)) (node (lf 7986864231) (lf 9932374036) (lf 7986864231) (lf 7986864231)) (node (lf 3342663) (lf 9003056061838852423768) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 963877532305375248) (lf 10000375941) (lf 10000375941)) (node (lf 131404458745999) (lf 918828887084204062) (lf 131404458745999) (lf 131404458745999)) (node (lf 7718215763) (lf 16846323828) (lf 7718215763) (lf 7718215763)) (node (lf 131957436235950) (lf 8560262110191096102934) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 25840603750411) (lf 918829992434565166) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015642742935) (lf 112155421147176) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288981) (lf 972852292208558088) (lf 6510288981) (lf 6510288981)) (node (lf 7986683961) (lf 1099009158747635744) (lf 7986683961) (lf 7986683961))) (node (node (lf 2214780949) (lf 6715398548333900709904) (lf 2214780949) (lf 2214780949)) (node (lf 16980091053) (lf 9298122882434240004148) (lf 16980091053) (lf 16980091053)) (node (lf 140752589652184) (lf 9076473702282449567758) (lf 140752589652184) (lf 140752589652184)) (node (lf 3440927) (lf 127557845188696) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 138550008840236) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 10403037198) (lf 14564253893) (lf 14564253893)) (node (lf 9076870068535266164902) (lf 101165002326036) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (node (lf 16308953267) (lf 864791188308672542) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632852) (lf 1044953871208480856) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140753663541480) (lf 972867685371379744) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 18143082831885) (lf 112163272900684) (lf 18143082831885) (lf 18143082831885)) (node (lf 4362543157) (lf 1135030259721961512) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 134149546344456) (lf 2056413) (lf 2056413)) (node (lf 1711436585663037500) (lf 7305739405685070168100) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3825475593) (lf 864770298527350800) (lf 3825475593) (lf 3825475593)) (node (lf 1581121) (lf 918839882334961728) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 101164599672846) (lf 1925283) (lf 1925283)) (node (lf 3408175) (lf 17181818990) (lf 3408175) (lf 3408175))) (node (node (lf 57727112241189) (lf 123157382692916) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302231115) (lf 10403102742) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478797) (lf 8707836061681529323540) (lf 68726792478797) (lf 68726792478797)) (lf 3309923)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 33538124849165) (lf 117661435084876) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062970472097464460) (lf 11007123492) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 139104396091597) (lf 140747554947094) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79174032212100) (lf 16107462768) (lf 79174032212100) (lf 79174032212100)) (node (lf 134702591025301) (lf 1135023662652096542) (lf 134702591025301) (lf 134702591025301)) (node (lf 47834326425623) (lf 76974940848136) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 882806686598234144) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 1564861) (lf 819750794927980590) (lf 1564861) (lf 1564861)) (node (lf 15101305037) (lf 882782497342226444) (lf 15101305037) (lf 15101305037)) (node (lf 141303419248833) (lf 130853024677926) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6509830175) (lf 639006) (lf 6509830175) (lf 6509830175)) (node (lf 1630403) (lf 9298122900026426048596) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 1153052356020912142) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 1153049061109858372) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1409359877) (lf 13087408144) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 131956428636256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510206993) (lf 16845930564) (lf 6510206993) (lf 6510206993)) (node (lf 7449960527) (lf 135249997512726) (lf 7449960527) (lf 7449960527))) (node (node (lf 112711552868493) (lf 98966985670696) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407757334) (lf 954862082686615592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 7305586267904576503816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805189939383) (lf 1071965570347876384) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3691241495) (lf 1008885487810887696) (lf 3691241495) (lf 3691241495)) (node (lf 1548349) (lf 7084369478396991160372) (lf 1548349) (lf 1548349)) (node (lf 15101321431) (lf 8707908114877520871436) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 17181376568) (lf 3383707) (lf 3383707))) (node (node (lf 29140078338053) (lf 16107044904) (lf 29140078338053) (lf 29140078338053)) (node (lf 125908377247941) (lf 1130537656016338952) (lf 125908377247941) (lf 125908377247941)) (node (lf 7986798631) (lf 1062930883167911956) (lf 7986798631) (lf 7986798631)) (node (lf 3244369) (lf 9076897081329353392216) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221666949) (lf 1335326) (lf 13221666949) (lf 13221666949)) (node (lf 1071961176664260750) (lf 1080958476085461022) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309199059) (lf 2097403) (lf 16309199059) (lf 16309199059)) (node (lf 7584211053) (lf 8781695096670051434518) (lf 7584211053) (lf 7584211053))) (node (node (lf 81605370651179753903570950) (lf 1135006073083625524) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 9076653869361651925142) (lf 1080976068271767592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 1098953083653980168) (lf 14564384981) (lf 14564384981)) (node (lf 7047159865) (lf 140753998102560) (lf 7047159865) (lf 7047159865))) (node (node (lf 2214780937) (lf 8264925050528321617936) (lf 2214780937) (lf 2214780937)) (node (lf 4362592287) (lf 8265006136212335362102) (lf 4362592287) (lf 4362592287)) (node (lf 106994141370981130044981282) (lf 891790796242812942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 17181638744) (lf 3178789) (lf 3178789))) (node (node (lf 88859811120682653817520134) (lf 112161863598126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564253833) (lf 1071941932995690510) (lf 14564253833) (lf 14564253833)) (node (lf 16175145191) (lf 127553281785876) (lf 16175145191) (lf 16175145191)) (lf 3539291))) (node (node (node (lf 13355786375) (lf 12885450816) (lf 13355786375) (lf 13355786375)) (node (lf 64324987412517) (lf 1008906378532012062) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771155) (lf 1130538760896692312) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577896691) (lf 1107975676205760544) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143082815497) (lf 1135019269370642508) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362543145) (lf 8264952087519248678956) (lf 4362543145) (lf 4362543145)) (node (lf 2056415) (lf 7969822176946659196936) (lf 2056415) (lf 2056415)) (node (lf 141304224719085) (lf 9076626836764408348708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330428900450144256008) (lf 8855355968876922372112) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 1441187619047702560) (lf 1080969471202017344) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 8929278100447367282850) (lf 127552879132686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 9002893914660080746552) (lf 3391797) (lf 3391797))) (node (node (lf 31338833158153) (lf 112162400469046) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 1107970730551590934) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 9003056024455457079316) (lf 62129722466349) (lf 62129722466349)) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059404) (lf 14227767374) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449731147) (lf 1098968479434702884) (lf 7449731147) (lf 7449731147)) (node (lf 139104127590573) (lf 7969732112650693017622) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476787339) (lf 16912449603) (lf 11476787339) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 918828887084204072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 666607513789169672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513849524) (lf 1062950674377408544) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46732801122323) (lf 117657408552976) (lf 46732801122323) (lf 46732801122323)) (node (lf 2056381) (lf 8265006131814288850990) (lf 2056381) (lf 2056381)) (node (lf 16980353229) (lf 90169349013516) (lf 16980353229) (lf 16980353229)) (node (lf 141303352131776) (lf 7969822193439333613606) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 4362346513) (lf 16107044894) (lf 4362346513) (lf 4362346513)) (node (lf 55531042086981) (lf 138005084799003) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443547813) (lf 6789077440436839301140) (lf 16443547813) (lf 16443547813)) (node (lf 3195205) (lf 8560262136579375169606) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630618117) (lf 783705504496336912) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852390) (lf 98959536488478) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7583932433) (lf 16846094424) (lf 7583932433) (lf 7583932433)) (node (lf 7449731119) (lf 8781478923887937257494) (lf 7449731119) (lf 7449731119))) (node (node (lf 918828891648401546) (lf 13086867496) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015777091751) (lf 918834384642424872) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 9002686722688942260232) (lf 1777753) (lf 1777753)) (node (lf 1112522164304265398) (lf 1062968266563715104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145171) (lf 954842291477217296) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 9298023803242437673012) (lf 4094074925) (lf 4094074925)) (node (lf 12986944728738600517664) (lf 1153051256375050252) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293449) (lf 135253084520516) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414894044026257412) (lf 100067101294636) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736550504854511682) (lf 10403020812) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15638257863) (lf 140747420729364) (lf 15638257863) (lf 15638257863)) (node (lf 3375445) (lf 9076870068527682142312) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006706695) (lf 1335336) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 954858784151683102) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 1130537659237564472) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107241) (lf 1153051257046138902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 783705509597364358) (lf 918841539252813888) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1515577) (lf 131948912164904) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 91268592222216) (lf 778333) (lf 778333)) (node (lf 1693418338057388088) (lf 108862657576996) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 5972877321) (lf 7822230214356251344912) (lf 5972877321) (lf 5972877321)) (node (lf 516151) (lf 954863182198456374) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1071934784021987342) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 135255500439656) (lf 3326245) (lf 3326245))) (node (node (lf 127005338427527) (lf 123156980039726) (lf 127005338427527) (lf 127005338427527)) (node (lf 15637979273) (lf 738675560972320788) (lf 15637979273) (lf 15637979273)) (node (lf 16040960235) (lf 135249863294996) (lf 16040960235) (lf 16040960235)) (lf 3440993))) (node (node (node (lf 11208417415) (lf 639011) (lf 11208417415) (lf 11208417415)) (node (lf 93091568025198314593337380) (lf 954868679756480542) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 1130538761970434152) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 1044926379994693664) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 131954482479182) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 106115288719541) (lf 7896026213243641315372) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 7969885227341442498568) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345131196) (lf 1153040262869221412) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1269787) (lf 1080943082922950672) (lf 1269787) (lf 1269787)) (node (lf 141300197728441) (lf 9298113881832055013440) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 135249460641806) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 8560262128882793775160) (lf 3424567) (lf 3424567))) (node (node (lf 10920940896786378440712) (lf 123157516910646) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 5167947789) (lf 1269792) (lf 5167947789) (lf 5167947789)) (node (lf 110016824881924623630630956) (lf 9076897043945958047764) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3211631)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 16912449614) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731087) (lf 1130531060959739942) (lf 7449731087) (lf 7449731087)) (node (lf 9298240007368016167084) (lf 91269531746326) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740152582155) (lf 95668450738206) (lf 24740152582155) (lf 24740152582155)) (node (lf 9002857885867424645268) (lf 864786790262095912) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748119) (lf 8707529810309797806088) (lf 119311441748119) (lf 119311441748119)) (node (lf 974963) (lf 140749836845088) (lf 974963) (lf 974963))) (node (node (lf 98966046916740) (lf 79167521800208) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056383) (lf 954858784151945262) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 129751768203276) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 107764488110136) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 12080021544) (lf 319523) (lf 319523)) (node (lf 11953940561512599404548) (lf 10402988040) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449944167) (lf 8781325800401094754324) (lf 7449944167) (lf 7449944167)) (node (lf 3162439) (lf 9076843028238220197958) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 864780748316999696) (lf 9463472261) (lf 9463472261)) (node (lf 131403384971407) (lf 117653515862046) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271052682756112) (lf 16846258284) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 131957436268774) (lf 7969885235038023893014) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 25839664226315) (lf 918841537910636588) (lf 25839664226315) (lf 25839664226315)) (node (lf 135802102669479) (lf 105558351282216) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 747672307484590088) (lf 6510288983) (lf 6510288983)) (node (lf 7986913369) (lf 1099005860212703264) (lf 7986913369) (lf 7986913369))) (node (node (lf 117659959222418) (lf 7822194185559232315408) (lf 117659959222418) (lf 117659959222418)) (node (lf 12953559213) (lf 1080962874132250676) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 7305586271203111387150) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457297) (lf 129755660517446) (lf 3457297) (lf 3457297))) (node (node (lf 1026919682631049378) (lf 116559775957036) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503909063) (lf 1130537656284774412) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 1153011674492731412) (lf 16040911015) (lf 16040911015)) (node (lf 3408215) (lf 1153055660864077932) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1543626759) (lf 11543273516) (lf 1543626759) (lf 1543626759)) (node (lf 12282405043) (lf 819754091852234782) (lf 12282405043) (lf 12282405043)) (node (lf 64327135158293) (lf 1130538759554515012) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731837160) (lf 747687700647411744) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95667176464518) (lf 1008913531800387648) (lf 95667176464518) (lf 95667176464518)) (node (lf 3825655849) (lf 1135023662652096552) (lf 3825655849) (lf 3825655849)) (node (lf 12765570287955020955674) (lf 118756383326216) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2056427) (lf 130852890460196) (lf 2056427) (lf 2056427))) (node (node (lf 5972959253) (lf 7527091316375616405520) (lf 5972959253) (lf 5972959253)) (node (lf 12953575607) (lf 8265096208204882935862) (lf 12953575607) (lf 12953575607)) (node (lf 1892547) (lf 7969732108252646506510) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 135255768875116) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981061849222) (lf 112162266251316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127556637982856) (lf 1130533258775068692) (lf 127556637982856) (lf 127556637982856)) (node (lf 9224444023324234301610) (lf 9002839851673342902292) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3162467))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (node (lf 101716973740181) (lf 112155421147166) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 140754334613612) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566517) (lf 13288128544) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731948684) (lf 1080981571400237142) (lf 9731948684) (lf 9731948684)) (node (lf 12886417590) (lf 954857684640317484) (lf 12886417590) (lf 12886417590)) (node (lf 1810525) (lf 1153052355618258952) (lf 1810525) (lf 1810525)) (node (lf 210014640652382) (lf 1153055656032239652) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1269899) (lf 9298239956233342550032) (lf 1269899) (lf 1269899)) (node (lf 140750441922748) (lf 8855392030659290234956) (lf 140750441922748) (lf 140750441922748)) (node (lf 7315693605) (lf 1153022669206519822) (lf 7315693605) (lf 7315693605)) (node (lf 3440955) (lf 8781695115361749106744) (lf 3440955) (lf 3440955))) (node (node (lf 11745468587) (lf 12885540928) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 127553751547936) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873101) (lf 10066591766) (lf 132507057873101) (lf 132507057873101)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 8633859947400709554314) (lf 138551351017536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464516) (lf 138005084799008) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104396091621) (lf 1062931982679539734) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9740061023700435124228) (lf 15033720928) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103916265447573) (lf 131948912164894) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254343) (lf 1130538762775740532) (lf 65426915254343) (lf 65426915254343)) (node (lf 134706483601589) (lf 16375513120) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 516123) (lf 8855446056262632734764) (lf 516123) (lf 516123)) (node (lf 8389369941) (lf 747674506507845644) (lf 8389369941) (lf 8389369941)) (node (lf 141304224686305) (lf 118758396592166) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 86441664369572064459407374) (lf 12214255646) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 614467) (lf 1135023662652096590) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 9076770939857856561166) (lf 16443580645) (lf 16443580645)) (node (lf 3408193) (lf 8707836088069808390212) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 123159664394326) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7583948877) (lf 12349300792) (lf 7583948877) (lf 7583948877)) (node (lf 1957999) (lf 127553416003606) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 123156241842206) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855654) (lf 1080959575597105192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 675614713043927048) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 972886377069330464) (lf 7986896951) (lf 7986896951))) (node (node (lf 1237015) (lf 918813493921300496) (lf 1237015) (lf 1237015)) (node (lf 2056363) (lf 7896161322331974303790) (lf 2056363) (lf 2056363)) (node (lf 778319) (lf 1153029266142167052) (lf 778319) (lf 778319)) (node (lf 3449251) (lf 130854232637496) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 14227767336) (lf 1400995) (lf 1400995)) (node (lf 13758931077) (lf 1130522262853320712) (lf 13758931077) (lf 13758931077)) (node (lf 7449927751) (lf 828743699054985236) (lf 7449927751) (lf 7449927751)) (node (lf 3457359) (lf 9076843038133824847960) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11074117765) (lf 1008895936393117712) (lf 11074117765) (lf 11074117765)) (node (lf 855780147877691534) (lf 94563234840606) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5704933395) (lf 16510050422) (lf 5704933395) (lf 5704933395)) (node (lf 131407344877742) (lf 8707836062781040951318) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 43432789794827) (lf 1008901984982138926) (lf 43432789794827) (lf 43432789794827)) (node (lf 135801968320663) (lf 954875276826345512) (lf 135801968320663) (lf 135801968320663)) (node (lf 729173) (lf 1044909887320227848) (lf 729173) (lf 729173)) (node (lf 7852597337) (lf 1108016358136594464) (lf 7852597337) (lf 7852597337))) (node (node (lf 1543675913) (lf 7084333429808762830864) (lf 1543675913) (lf 1543675913)) (node (lf 1564735) (lf 9298167918430513791028) (lf 1564735) (lf 1564735)) (node (lf 843877) (lf 738668406630514702) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 129756868477016) (lf 3473695) (lf 3473695))) (node (node (lf 30239724216359) (lf 98967723868206) (lf 30239724216359) (lf 30239724216359)) (node (lf 15637995717) (lf 16845488142) (lf 15637995717) (lf 15637995717)) (node (lf 1908841) (lf 107762072190996) (lf 1908841) (lf 1908841)) (lf 3391835))) (node (node (node (lf 9597689991) (lf 13087703092) (lf 9597689991) (lf 9597689991)) (node (lf 16308920467) (lf 918834384642424862) (lf 16308920467) (lf 16308920467)) (node (lf 102762974708232082422267924) (lf 1130531064315183192) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140753663525096) (lf 1044925280483049504) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1140973581) (lf 954875284275494988) (lf 1140973581) (lf 1140973581)) (node (lf 3825639465) (lf 1135039055815114792) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 135249057988616) (lf 1810587) (lf 1810587)) (node (lf 1711436585662906428) (lf 7969822192339821985828) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 5972959241) (lf 7822284257551779889168) (lf 5972959241) (lf 5972959241)) (node (lf 11806208975238779568160) (lf 954868679756595264) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 107761669537806) (lf 1990851) (lf 1990851)) (node (lf 3457327) (lf 17181868148) (lf 3457327) (lf 3457327))) (node (node (lf 31338833174537) (lf 131953475846196) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 16845553686) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 8781623037976501747732) (lf 68726792478765) (lf 68726792478765)) (lf 3178857)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 59926403915789) (lf 123158993305676) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 16845668388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091565) (lf 90170020102166) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 16107044931) (lf 9597722763) (lf 9597722763)) (node (lf 134702859460757) (lf 1080981565829988382) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426780905495) (lf 78074452492296) (lf 65426780905495) (lf 65426780905495)) (node (lf 134705544077493) (lf 891813885987192864) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161436819) (lf 112159850332176) (lf 14161436819) (lf 14161436819)) (node (lf 1548467) (lf 8264961095818015064110) (lf 1548467) (lf 1548467)) (node (lf 16980386013) (lf 1044912086343483404) (lf 16980386013) (lf 16980386013)) (node (lf 141304157569248) (lf 134151559610406) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 35736342749201) (lf 14227767326) (lf 35736342749201) (lf 35736342749201)) (node (lf 1663171) (lf 9298167936022699835476) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 1153056754067488782) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 8781713136357328388164) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483101701) (lf 107212047630352) (lf 2483101701) (lf 2483101701)) (node (lf 1062952877763625100) (lf 138553498501216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7583948817) (lf 13288824902) (lf 7583948817) (lf 7583948817)) (node (lf 7449960495) (lf 17181098006) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552835717) (lf 112155286634531) (lf 112711552835717) (lf 112711552835717)) (node (lf 101717107957927) (lf 1008905279020367912) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 7969669054559328321544) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805928259798) (lf 1107994367903711264) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 5838725143) (lf 1080943082922557456) (lf 5838725143) (lf 5838725143)) (node (lf 4362575925) (lf 8264961099116549947444) (lf 4362575925) (lf 4362575925)) (node (lf 1843297) (lf 9076842996352382992396) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 127556503011396) (lf 3178761) (lf 3178761))) (node (node (lf 55528894341157) (lf 16912449576) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289221) (lf 1130538755527983112) (lf 117111747289221) (lf 117111747289221)) (node (lf 6912794663) (lf 1071938082556870676) (lf 6912794663) (lf 6912794663)) (node (lf 3293521) (lf 1153055659521900632) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221798021) (lf 548894) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664227982) (lf 1135001672419213342) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916691) (lf 1130511270958104632) (lf 14295916691) (lf 14295916691)) (node (lf 7584211049) (lf 9003056025554968707094) (lf 7584211049) (lf 7584211049))) (node (node (lf 81605370723245044590043142) (lf 918834384642424867) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 9076626847213796245654) (lf 1135019264605519912) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 1107960283042938888) (lf 15101272279) (lf 15101272279)) (node (lf 1693418338862825528) (lf 91270471270436) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 3825475607) (lf 8855220860888101011472) (lf 3825475607) (lf 3825475607)) (node (lf 532543) (lf 7896125297933001785398) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 972855590743441422) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 129757942218856) (lf 3195173) (lf 3195173))) (node (node (lf 88859811120685952352403462) (lf 11677581358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15637995657) (lf 1130534357884059662) (lf 15637995657) (lf 15637995657)) (node (lf 16175145189) (lf 129752305074196) (lf 16175145189) (lf 16175145189)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 13087801408) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 1080963973643681822) (lf 31339638464533) (lf 31339638464533)) (node (lf 134705007239381) (lf 1130533264412213352) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 140748494503968) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140957193) (lf 117660831105102) (lf 1140957193) (lf 1140957193)) (node (lf 4362543145) (lf 8855247897879028072492) (lf 4362543145) (lf 4362543145)) (node (lf 1826971) (lf 8781478916191355863048) (lf 1826971) (lf 1826971)) (node (lf 141304224719037) (lf 1153029267752779812) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10330573028833030750228) (lf 9298077826646756917264) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1441187619047669792) (lf 7896161332227578953792) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1876069) (lf 129751902421006) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 7969885253729721565240) (lf 3424565) (lf 3424565))) (node (node (lf 57728185999397) (lf 12214452278) (lf 57728185999397) (lf 57728185999397)) (node (lf 5167996997) (lf 1130538756467507222) (lf 5167996997) (lf 5167996997)) (node (lf 68726792429645) (lf 1153049057888632852) (lf 68726792429645) (lf 68726792429645)) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 14362001486) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 11141341222) (lf 6375989319) (lf 6375989319)) (node (lf 130307497500845) (lf 8560027923010472411158) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624270987) (lf 16913031292) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 1008900880973791272) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511405016791359471638) (lf 81372987424776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1103514964915290292) (lf 1071957873766367264) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 5704687637) (lf 123154966773776) (lf 5704687637) (lf 5704687637)) (node (lf 1564851) (lf 8855301942174068244526) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (node (lf 1157563658807279808) (lf 8560181054193896308774) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 6509830161) (lf 16912449566) (lf 6509830161) (lf 6509830161)) (node (lf 46734412128261) (lf 698139315229851656) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369543845) (lf 7305586274501646270484) (lf 15369543845) (lf 15369543845)) (node (lf 3227973) (lf 8707836089169320017990) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483200005) (lf 810737552788455440) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594852366) (lf 100059182333982) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7584096273) (lf 15570526312) (lf 7584096273) (lf 7584096273)) (node (lf 110620845065368920025317422) (lf 9002839852772854530070) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 918828891447050372) (lf 131948912074792) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 100060793061416) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348821) (lf 9076473698983914684424) (lf 53332287348821) (lf 53332287348821)) (node (lf 135805122822326) (lf 1071975465952673824) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118209782145159) (lf 963849490866176016) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 8855355988668131672116) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 6051198666989325418510) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326217) (lf 17181474884) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 105564659515436) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664488512300269574) (lf 16845471756) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638257831) (lf 90169885884436) (lf 15638257831) (lf 15638257831)) (node (lf 3391829) (lf 9076897090125446414440) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543577607) (lf 1597480) (lf 1543577607) (lf 1543577607)) (node (lf 3557187603) (lf 1008901980485435422) (lf 3557187603) (lf 3557187603)) (node (lf 8929188018558074372242) (lf 1130512371275055172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363565) (lf 9076870023447705403414) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 79174434898054) (lf 107215269249088) (lf 79174434898054) (lf 79174434898054)) (node (lf 3825655861) (lf 138546787237928) (lf 3825655861) (lf 3825655861)) (node (lf 761939) (lf 101164197019656) (lf 761939) (lf 761939)) (node (lf 1693417238545760312) (lf 118758262374436) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 5973155863) (lf 8264952072126085890064) (lf 5973155863) (lf 5973155863)) (node (lf 4228243487) (lf 963870381587415094) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 1098956382188863502) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 17181769832) (lf 3162407) (lf 3162407))) (node (node (lf 819750800901554310) (lf 131953073193006) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15638143113) (lf 10403086356) (lf 15638143113) (lf 15638143113)) (node (lf 15906726091) (lf 17181081620) (lf 15906726091) (lf 15906726091)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 639043) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 1008911876090232862) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470204565) (lf 140754334580840) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 140748628738080) (lf 2007157) (lf 2007157))) (node (node (lf 79724190736521) (lf 138551552344142) (lf 79724190736521) (lf 79724190736521)) (node (lf 105565532897460) (lf 8264961094718503436332) (lf 105565532897460) (lf 105565532897460)) (node (lf 2056395) (lf 8781623031379431981064) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345000124) (lf 9076843009546522525732) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 253979) (lf 1134986279256702992) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 1080976068271784012) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047258149) (lf 17181032462) (lf 7047258149) (lf 7047258149)) (node (lf 3473719) (lf 8781623057767711047736) (lf 3473719) (lf 3473719))) (node (node (lf 1400875) (lf 131953610063926) (lf 1400875) (lf 1400875)) (node (lf 7315496973) (lf 2056224) (lf 7315496973) (lf 7315496973)) (node (lf 110016824881924623630434348) (lf 1153055654958497812) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244399)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 130304812884133) (lf 117661971955796) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556239) (lf 1130533259983028262) (lf 61028197556239) (lf 61028197556239)) (node (lf 8855504637150434525356) (lf 7969741119849947774998) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 42334217707533) (lf 107215269134366) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 95662746484776) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 8781316786604770230280) (lf 122610110881943) (lf 122610110881943)) (node (lf 974951) (lf 972885277557686304) (lf 974951) (lf 974951))) (node (node (lf 116558232961156) (lf 783705503086919696) (lf 116558232961156) (lf 116558232961156)) (node (lf 1466539) (lf 963865983540903982) (lf 1466539) (lf 1466539)) (node (lf 6510338079) (lf 130851279847436) (lf 6510338079) (lf 6510338079)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443))) (node (node (lf 352291) (lf 12214255656) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 16845438984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7986815079) (lf 9002686729286012026900) (lf 7986815079) (lf 7986815079)) (node (lf 3211591) (lf 1153051260267364422) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 918841536031588368) (lf 10000343173) (lf 10000343173)) (node (lf 105015105872015) (lf 123151745089566) (lf 105015105872015) (lf 105015105872015)) (node (lf 1513271053890732048) (lf 15973179502) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 1080995317913796782) (lf 8560181045397803286550) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 25840603766799) (lf 107213927071788) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669463) (lf 963875879145439272) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510288983) (lf 9127067656) (lf 6510288983) (lf 6510288983)) (node (lf 7986913337) (lf 140753058463776) (lf 7986913337) (lf 7986913337))) (node (node (lf 963870385950048390) (lf 8855211853688846254096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123837) (lf 7896161325630509187124) (lf 16980123837) (lf 16980123837)) (node (lf 1153045214564942040) (lf 7969669057857863204878) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424537) (lf 130855172161606) (lf 3424537) (lf 3424537))) (node (node (lf 1026915284114751620) (lf 117659287601196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14430036103) (lf 1130538755796418572) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 91269397528596) (lf 16577781959) (lf 16577781959)) (node (lf 3424599) (lf 1153056760509939822) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764852231) (lf 13087637548) (lf 4764852231) (lf 4764852231)) (node (lf 12148170899) (lf 954862082686615582) (lf 12148170899) (lf 12148170899)) (node (lf 64327403610181) (lf 1071965573368102982) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011731837160) (lf 11006148640) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 95667109314694) (lf 1080969471201927232) (lf 95667109314694) (lf 95667109314694)) (node (lf 3825655849) (lf 1008923970718318632) (lf 3825655849) (lf 3825655849)) (node (lf 1827037) (lf 127552476479496) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 134151425392676) (lf 2072701) (lf 2072701))) (node (node (lf 3825377289) (lf 819734302253563920) (lf 3825377289) (lf 3825377289)) (node (lf 12953575599) (lf 8855401025763917086774) (lf 12953575599) (lf 12953575599)) (node (lf 1892515) (lf 9002749776382260445198) (lf 1892515) (lf 1892515)) (node (lf 3457321) (lf 17181802604) (lf 3457321) (lf 3457321))) (node (node (lf 8486322024707295297670) (lf 12080234548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044953874094915720) (lf 85222217744406) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1941613) (lf 9076626827968315326484) (lf 1941613) (lf 1941613)) (lf 3195235))) (node (node (node (lf 1140924423) (lf 14228676692) (lf 1140924423) (lf 1140924423)) (node (lf 134702591025331) (lf 963882476215304222) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 1099009161364930670) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852433461) (lf 14496235552) (lf 7852433461) (lf 7852433461))) (node (node (lf 9731948680) (lf 1135024766928781398) (lf 9731948680) (lf 9731948680)) (node (lf 12886417588) (lf 963864884029276204) (lf 12886417588) (lf 12886417588)) (node (lf 6510321749) (lf 78074720927756) (lf 6510321749) (lf 6510321749)) (node (lf 210014640652350) (lf 1153056755543883812) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 18144022421519) (lf 327710) (lf 18144022421519) (lf 18144022421519)) (node (lf 140750441922744) (lf 8855446073854818779212) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852564549) (lf 7969885230639977381902) (lf 7852564549) (lf 7852564549)) (node (lf 3473723) (lf 9003056044246666379320) (lf 3473723) (lf 3473723))) (node (node (lf 11611234443) (lf 116561118134336) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 138004279394336) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057873069) (lf 828744798566613014) (lf 132507057873069) (lf 132507057873069)) (lf 3252619))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 13690847308) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 17181138976) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507057823949) (lf 1071939182068498454) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731907719) (lf 15033172035) (lf 9731907719) (lf 9731907719)) (node (lf 101716973625493) (lf 138546787237918) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 140754334695542) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664461525) (lf 16509747232) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 98965710602256) (lf 14161191059) (lf 14161191059)) (node (lf 417835) (lf 9298167914032467279916) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 9395503116) (lf 8389369933) (lf 8389369933)) (node (lf 141304224686273) (lf 127554489745446) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 2214846481) (lf 12885426206) (lf 2214846481) (lf 2214846481)) (node (lf 680003) (lf 1080981565829988430) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 8781695092272004923406) (lf 15638241477) (lf 15638241477)) (node (lf 3440961) (lf 8707908145663846449220) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 131955757547606) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231057) (lf 16845832248) (lf 5302231057) (lf 5302231057)) (node (lf 7584211023) (lf 129752439291926) (lf 7584211023) (lf 7584211023))) (node (node (lf 95117487743109) (lf 131954482479134) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407855638) (lf 1135002771930857512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571270) (lf 82472499068936) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 1044943972181000224) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080563219) (lf 79170071937040) (lf 2080563219) (lf 2080563219)) (node (lf 2056347) (lf 8855392014166615818286) (lf 2056347) (lf 2056347)) (node (lf 6375989279) (lf 8707836057283482812428) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 134152767569976) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 14362001448) (lf 1466531) (lf 1466531)) (node (lf 15369674949) (lf 1130531058946473992) (lf 15369674949) (lf 15369674949)) (node (lf 7449927719) (lf 891794094777696276) (lf 7449927719) (lf 7449927719)) (node (lf 3178833) (lf 9076870059731589120088) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221601413) (lf 1080971122617221136) (lf 13221601413) (lf 13221601413)) (node (lf 1071961176664260774) (lf 963864884028997662) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438002440724053245970) (lf 16846340214) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 8781623039076013375510) (lf 1974385) (lf 1974385))) (node (node (lf 25840603750407) (lf 878307492533633076) (lf 25840603750407) (lf 25840603750407)) (node (lf 7010591510958326464662) (lf 963882476215304232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794713) (lf 1062924286098145288) (lf 794713) (lf 794713)) (node (lf 7852597305) (lf 140753461166112) (lf 7852597305) (lf 7852597305))) (node (node (lf 3825393685) (lf 783705505234534416) (lf 3825393685) (lf 3825393685)) (node (lf 4362592311) (lf 9298239976024551850036) (lf 4362592311) (lf 4362592311)) (node (lf 876645) (lf 747675606019473422) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 130856380121176) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120685952419553314) (lf 100067235512366) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 13356277897) (lf 891797947900542990) (lf 13356277897) (lf 13356277897)) (node (lf 7584161833) (lf 108861583835156) (lf 7584161833) (lf 7584161833)) (lf 3440987))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 100060793061406) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400518164) (lf 1130533263338471512) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986913395) (lf 1071946878649925664) (lf 7986913395) (lf 7986913395))) (node (node (lf 1140973577) (lf 963882476215304259) (lf 1140973577) (lf 1140973577)) (node (lf 3825639465) (lf 783720898397323308) (lf 3825639465) (lf 3825639465)) (node (lf 1827027) (lf 17180983304) (lf 1827027) (lf 1827027)) (node (lf 1711436585126035516) (lf 8560118002699601379364) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 5973155873) (lf 8265006115321614434320) (lf 5973155873) (lf 5973155873)) (node (lf 1441187619047702584) (lf 963875879145553984) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 108861181181966) (lf 1990819) (lf 1990819)) (node (lf 3277107) (lf 17181884534) (lf 3277107) (lf 3277107))) (node (node (lf 57728185999399) (lf 138550545711156) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 972862741730230294) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930637) (lf 9002983966861419020308) (lf 68727060930637) (lf 68727060930637)) (lf 3211625)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 11068316684945203691532) (lf 131955086458956) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1062970472097415308) (lf 882795697320525860) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507057627309) (lf 6789140491931134230550) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 16107724912) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 1080987063388209182) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 9076437670186895654920) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980628) (lf 972878680487821344) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7748434236364146507923) (lf 9664315408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548459) (lf 864786791201767470) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 1062926485121400844) (lf 14832804045) (lf 14832804045)) (node (lf 141304157569216) (lf 135251071254566) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 53328528793617) (lf 14362001438) (lf 53328528793617) (lf 53328528793617)) (node (lf 1728707) (lf 9298239993616737894484) (lf 1728707) (lf 1728707)) (node (lf 15906676901) (lf 675621310113693716) (lf 15906676901) (lf 15906676901)) (node (lf 3547567) (lf 1153051260133146692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 89619861667856) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 138554572243056) (lf 1433647) (lf 1433647)) (node (lf 7584096333) (lf 16845946950) (lf 7584096333) (lf 7584096333)) (node (lf 7449927759) (lf 7305739397988488773654) (lf 7449927759) (lf 7449927759))) (node (node (lf 774698310208405636) (lf 112163272884264) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101717107957911) (lf 1135006070465789992) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 8707538817509052563464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805928259766) (lf 140750776483872) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 5838921751) (lf 1134986279256309776) (lf 5838921751) (lf 5838921751)) (node (lf 4362575917) (lf 7822284277342989189172) (lf 4362575917) (lf 4362575917)) (node (lf 6510321697) (lf 1153049057351761932) (lf 6510321697) (lf 6510321697)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529))) (node (node (lf 88255274378863047984037892) (lf 95669054717996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 1130484879725854732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040927463) (lf 1098959680723746836) (lf 16040927463) (lf 16040927463)) (node (lf 3293523) (lf 1153056759033544792) (lf 3293523) (lf 3293523)))) (node (node (node (lf 7231862348606289805445) (lf 1597470) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8781505959233624260750) (lf 864786790262095902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309215443) (lf 1130533261190987832) (lf 16309215443) (lf 16309215443)) (node (lf 7584194665) (lf 9076843001849941131286) (lf 7584194665) (lf 7584194665))) (node (node (lf 96216999387275) (lf 107214598160438) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651826838) (lf 117653516173352) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101272277) (lf 140746615422984) (lf 15101272277) (lf 15101272277)) (node (lf 1693418338862694456) (lf 101166076067876) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5972959255) (lf 9297942718657935556624) (lf 5972959255) (lf 5972959255)) (node (lf 4228309039) (lf 8265060179407863906358) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1044913185855111182) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 130857453863016) (lf 3227941) (lf 3227941))) (node (node (lf 100617059360903) (lf 116559910174766) (lf 100617059360903) (lf 100617059360903)) (node (lf 15638143173) (lf 698140415546802196) (lf 15638143173) (lf 15638143173)) (node (lf 131957033582820) (lf 130851816718356) (lf 131957033582820) (lf 131957033582820)) (lf 3375457))) (node (node (node (lf 11208351879) (lf 13690830915) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 1135007169977434142) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771141) (lf 1130534363923857512) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880275) (lf 11140382752) (lf 16577880275) (lf 16577880275))) (node (node (lf 2214731789) (lf 123156241842254) (lf 2214731789) (lf 2214731789)) (node (lf 532537) (lf 9297969755648862617644) (lf 532537) (lf 532537)) (node (lf 1728715) (lf 9002839845076273135624) (lf 1728715) (lf 1728715)) (node (lf 141304224653533) (lf 7969885242734605287460) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330573028833030750216) (lf 954842291477528592) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1441187618913452064) (lf 8265096213702441074752) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7315726437) (lf 130851414065166) (lf 7315726437) (lf 7315726437)) (node (lf 3522869) (lf 8781541992974418231352) (lf 3522869) (lf 3522869))) (node (node (lf 57727112224777) (lf 116560447045686) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 90170355646496) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429613) (lf 9003083046053221351444) (lf 68726792429613) (lf 68726792429613)) (lf 3244397)))) (node (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 15033172046) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731143) (lf 16845684774) (lf 7449731143) (lf 7449731143)) (node (lf 139104127393965) (lf 8781388851895389683734) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 10939072542) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9002839869819446395028) (lf 1080958476085461032) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 6789068426640514777096) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041811574325428) (lf 1098979471933243424) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283283) (lf 131951059927056) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 918829986730311726) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 118756651761676) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 9003056034351061729318) (lf 3187075) (lf 3187075))) (node (node (lf 6510092321) (lf 11543085096) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565911115702338) (lf 698140414741495816) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 9003074085041038983332) (lf 7969669061156398088212) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3293509) (lf 8781623065464292442182) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630683653) (lf 810727102260609040) (lf 4630683653) (lf 4630683653)) (node (lf 96218744414351) (lf 105557411561502) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890732108) (lf 16846225512) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 132507192090799) (lf 9076626829067826954262) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918828891648401540) (lf 138549404860456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 135802505339063) (lf 963870381587218472) (lf 135802505339063) (lf 135802505339063)) (node (lf 5973401685) (lf 1153003977105915912) (lf 5973401685) (lf 5973401685)) (node (lf 1112522164304265398) (lf 1098997064119549984) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100065692762246) (lf 1080943082922639376) (lf 100065692762246) (lf 100065692762246)) (node (lf 8389107757) (lf 9298077846437966217268) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 81373390077966) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244301) (lf 118760544075846) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 112161729380396) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 1130504670935449612) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577847527) (lf 6789140490831622602772) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 1153055660595642472) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 11543085091) (lf 2617319431) (lf 2617319431)) (node (lf 7717953587) (lf 1080959575597105182) (lf 7717953587) (lf 7717953587)) (node (lf 1744981) (lf 1130531062973005892) (lf 1744981) (lf 1744981)) (node (lf 141303419363561) (lf 9076897045045469675542) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783705509597364358) (lf 963877535526600768) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 4362543159) (lf 1008922871206674472) (lf 4362543159) (lf 4362543159)) (node (lf 778323) (lf 107761266884616) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 127554355527716) (lf 2072827) (lf 2072827))) (node (node (lf 2214764553) (lf 9297969740255699828752) (lf 2214764553) (lf 2214764553)) (node (lf 516143) (lf 1008906378532208694) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 140747018076174) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 130857722298476) (lf 3211559) (lf 3211559))) (node (node (lf 1035927981531652258) (lf 138550143057966) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 127557845958852) (lf 16845537300) (lf 127557845958852) (lf 127557845958852)) (node (lf 15906726059) (lf 7969822183543728963604) (lf 15906726059) (lf 15906726059)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 1597518) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593222676) (lf 1080969471201902622) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406084) (lf 1130534364192292972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389566565) (lf 12348489760) (lf 8389566565) (lf 8389566565))) (node (node (lf 79724123619464) (lf 963886881576763476) (lf 79724123619464) (lf 79724123619464)) (node (lf 105565532897460) (lf 918828887218683948) (lf 105565532897460) (lf 105565532897460)) (node (lf 1663131) (lf 9076770936559321677832) (lf 1663131) (lf 1663131)) (node (lf 9445872513899808129212) (lf 8781713118765142343716) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 221203) (lf 9298113855443775946768) (lf 221203) (lf 221203)) (node (lf 1153027620231151800) (lf 1135019264605536332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852630117) (lf 7305739393590442262542) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 9002983986652628320312) (lf 3359035) (lf 3359035))) (node (node (lf 3154485291) (lf 138550679928886) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 107762541953056) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016824881924623227781164) (lf 1153056754470141972) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3285391)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 123159530176596) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 1130534359494672422) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368015970476) (lf 9076545764274534137878) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81000834017446539126980612) (lf 112163272884254) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424767508519) (lf 954858784151683112) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415303) (lf 9002677715489687502856) (lf 135804250415303) (lf 135804250415303)) (node (lf 974935) (lf 1062957271447273504) (lf 974935) (lf 974935))) (node (node (lf 116560313360530) (lf 810727101253795856) (lf 116560313360530) (lf 116560313360530)) (node (lf 1466523) (lf 1008901980485697582) (lf 1466523) (lf 1466523)) (node (lf 6376054863) (lf 17181016076) (lf 6376054863) (lf 6376054863)) (node (lf 3326211) (lf 118759604551736) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 12885426216) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 1130504670667014152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274567) (lf 9076473705580984451092) (lf 7047274567) (lf 7047274567)) (node (lf 3227975) (lf 1153056757825585222) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 107212048023568) (lf 11074084997) (lf 11074084997)) (node (lf 131404458746023) (lf 131948911853598) (lf 131404458746023) (lf 131404458746023)) (node (lf 1513271053890715664) (lf 16846274670) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 1080995317913796782) (lf 8707754997987748134934) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43432789811215) (lf 1080971124496269356) (lf 43432789811215) (lf 43432789811215)) (node (lf 100617327796375) (lf 1008911876090232872) (lf 100617327796375) (lf 100617327796375)) (node (lf 729175) (lf 828737101985218568) (lf 729175) (lf 729175)) (node (lf 7986815065) (lf 1071986461069115424) (lf 7986815065) (lf 7986815065))) (node (node (lf 117659959222406) (lf 9297933711458680799248) (lf 117659959222406) (lf 117659959222406)) (node (lf 12685058221) (lf 8265096207105371308084) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668572) (lf 8707538820807587446798) (lf 140752589668572) (lf 140752589668572)) (node (lf 3359007) (lf 135253218738246) (lf 3359007) (lf 3359007))) (node (node (lf 1026919682161262724) (lf 123156845821996) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503777927) (lf 140754333827084) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 6789149498030877360148) (lf 16577781927) (lf 16577781927)) (lf 3490135))) (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (node (lf 16308936883) (lf 1008905279020367902) (lf 16308936883) (lf 16308936883)) (node (lf 48933972254741) (lf 1130534361642156102) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507124990184) (lf 828752495148040224) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1187857) (lf 112155421147171) (lf 1187857) (lf 1187857)) (node (lf 466999) (lf 1080981565829988392) (lf 466999) (lf 466999)) (node (lf 1810643) (lf 129751499767816) (lf 1810643) (lf 1810643)) (node (lf 68727329366077) (lf 135250937036836) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5972860937) (lf 8264961079325340647440) (lf 5972860937) (lf 5972860937)) (node (lf 12819292335) (lf 8855446061760190873654) (lf 12819292335) (lf 12819292335)) (node (lf 1990891) (lf 1153011674090078222) (lf 1990891) (lf 1990891)) (node (lf 3391789) (lf 134156391448686) (lf 3391789) (lf 3391789))) (node (node (lf 31338833174565) (lf 116560312827956) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557845958792) (lf 738675561106538518) (lf 127557845958792) (lf 127557845958792)) (node (lf 68727060930667) (lf 9002893894868871446548) (lf 68727060930667) (lf 68727060930667)) (lf 3228003))) (node (node (node (lf 2751537159) (lf 14362632278) (lf 2751537159) (lf 2751537159)) (node (lf 134702322573477) (lf 116553870327838) (lf 134702322573477) (lf 134702322573477)) (node (lf 9003002017000365523092) (lf 1130537662861443182) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 15570108448) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9731932296) (lf 1135039060579942512) (lf 9731932296) (lf 9731932296)) (node (lf 516157) (lf 1008900880974069804) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 81373255860236) (lf 6510321741) (lf 6510321741)) (node (lf 210014640521278) (lf 101166210285606) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 86441664234464075638292494) (lf 11543085086) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 140750441906360) (lf 9298167931624653324364) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852564517) (lf 9076689875064563744782) (lf 7852564517) (lf 7852564517)) (node (lf 3506491) (lf 9076843020541638803512) (lf 3506491) (lf 3506491))) (node (node (lf 15772000427) (lf 117660629778496) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 130852286480416) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127639757) (lf 891795194289324054) (lf 139104127639757) (lf 139104127639757)) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p34324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fe0ae81691b5104ee09f80150275444e88991151cca07ac748511583de07c472f5113998a32fc0f68cb8a223068402281b8a21f443c6d48e8f028e3802887d10f1b4a05546c7510f82c205246fe510d8206046a34bcd190c9a3472349c509099e14ea311c6970aa21a4a30fc6230a9e187a885c50d0e0a14fa3b0c7fb0ec12dce33d867d16e544263878540a20f16540e051058ba618f2881c08d015d44063358690a1ff143438750fd856e0ac419450fb86be0b1a87cc567004943de0818138a1eb15342a7863ca1e716342018622a1e3027450647ed8f021fb2877c58d203906be0cc8031041a06ba876c08d01a543ae36b87108d6b19ac34a46b18d62156435a50e98c2e1c32873c35d208d439618b8224a1c70e24284850b075d150e0ca90e28a83150c26e85408ee720143b950e3830e2642870c225045a07f405850df857a12a238dc1950e3543760c98187130d436e04680b0a1b305ec058444b889619ca86bc08d01a9435607480ef19f941ee13d811a9e3f3c7c83d50d3834a07f4012481b80b2206a868c35d06e9433e117863e9f5716b41dbc383076d3e0e7c186c70d8a3de27c1cf830d963eaa866c38300c60ee2865c25b0651432635e86bb1ee5431e025811ca18b068c2dd856a9e2b015c02c8f14a187190c39650c18216126c22a50bf8b7601a40ec4953a17e255c33c8952a17f19ec33e89769017203439747ad8f9a1eb23aac7551016021285ed0a70f4d206e1c183b70f3702143cd880b90161cb23d9c81b103a1eca85dc0150036035285ccc430d72311a85bc1fb048942d640a87b7900a1eda859ce870d723a12858c56b0db219bc27c47558706066c3aa879b03961a8c1dc50af8b5e173a856c9a3085226a2855c199205606ca854c4cf0e2920461a483668e47204439187d10a65200e40a86cf0e4b1c94401439b87020e6a1d9c3830765429e405879aa14b397473f81e31cdd428e27284f7080d42860cc81ae972f055c0a581631b252e568508b9702862e52850c15702962f3a84ec3350dc5426684c86550b161bac386900f2139427e0d185bb0ad600640ed509d899e1a3a84cc6550b161bac30d86190e1e1c3419d850b213214ec10c84eb09da19048078fd920021a4413e8328a1370e042b9839aa1331c3c19d8641201e3f6480081fb0d220a24111426d84da15d401a81b0a12f07ec04980d2a12b1a2c37a40b782060472059c0b3001602da845d08b0a65424e28783a1080d42460ba835102560602847c17506aa03240c1506b869241aa340c6870d0215aa37dc69f0df5423619b85f10dcd422e1b590898faa1f5c3c55087892642163de8742a107061c4c9471b8326280237bc5130ded048e36b86f50dee19ac2c5856a823f047c006812286ff068401f8593051206fa1bec37f06160df238cc0070e361c62840c5d907d10f0603a83c0a0ff1c0483ecfc90f9d1cf6402873c87830e2c25285bd078141ee7a18f210d863d4a78fd07b1e3e1b047a4507b8d961afc794507983460ae40ed50778aea06ba83ac5b503b541ce2c285cea0e316f433582bd0d6541be1318328a0db096c164506b86620daa834c01b0271419e081813ca0cb0e240d0804d0049418e2c683ff075d41860fd822297972f345e584f88f2f1f343cb474d901a1d3282fc66b0d65417608283288ea7127c35947218e421d4a04bc17b012d416e2cd859d1ec141662dc85c1048d412e0d1904aa0af40945e1504b83b616d42e083dc8e7f412c39f50558c4a092a829c5d30c7541462df81da83bb068c0ee504f821204da826c103026d412e40e87cea093157c348504783f6092a822c50f08f1410e2de904187160f0281fc38b0b820f0281ec1a30b82077281dc60f08111cde3fe8736a0730cf41bd47ef8ffa1fba81bc66b0d1d1dbe28584068e531ca43b750358a1a0d04819c6d70ded40c640687928f7317040ed47a5903a1ee2393c7270f491d7e409875ea05f3f543e8502d8f72207440747bf8fae1efa3dec7250f7940ae3cb87cd0ea140a619d8ffaa04f1e4c40687e6a04b05ec06a50238cf60cd437250218b8e06a476b501fa01a40762e9861aa0371db44028814a03316dc31d501783f6091a80ac54d0d5d404e80986c50d8e3a3a809ce910d923ac2808ce971d6e1b2c75d500f8ab2157c31d500d8a9a153c31d500b8a4a3f6a804c5b70d5d401e0418cbc8ff31c9c3fc50059f92203a801c5250c4e1bea800c33b06e93ffe168824f863a093a7fec1a5034e0ca27fccff906d13fee0fd82289ff30dbc3804fc38c4e3f0a7fbc6d70686185c37c4ff58d761ae4758477180da0352395c72b0ee20a9a7f9cfe506d13fc67f283669fdf0bdc73b476b90261daa7f6c38d071e13e2115c0ad036a08aa7f5c2791fcd3fa612d8fe783f60cfc1944fe59faa1e127f1c1c51cdd3f363a5864390161d52320c6410aae190a06dc0bf1f99036606c801301b51f6e41383670f1b1ca43c646fd8c521a8437e47178e2e1f6c2a54fe18e0208d441187658ff61d927efc6291fbb14a43804fdb8c4e1c027ecc35d0e1d3f5e08180249fab204c4084fd380ca03527e8c7831f9f207439f4fcd8a4e05d431383590e02060c7e5c8250e8f1f5c3a34fc9903a206a7e3c33906e93f1619f82249f870d3429287011f830dac1b7c81b103a1e0a1b6c36f05fe0db27dfc3e50809) (ReplayFast.packedGroup 6 0x207640e83cd1da53846284869309ce11e2707d00d215d207640e91df1da92076259881d1c220f5c0358ed70d7e410c76f481d903a3b4c76b86bf0d8a3b7c8388edc8fef1fdc0e6481d9dde3b8c40e8e15029e383a70ac6cb029a38528f0c5af2291477e1e58ed2819b05f40664ef18a5a1342771cee31de147761f8909aa3b73b9c21d4eef9cca1b2c72f4e1189660f1c7308eef1c2147667d590bd0871475e2c185cea3ab2a040958b54a3a716341d751d1851611da8e7c35d06f147362dc9040a39719bc8cc51c98a1211e28c3ced308321f2480991871dbd471e7708ed90faa3b7240ec3c1103947162858404a387045c0874ef580663bd28e0c66b233146fe2be839ca37b03a472e51bb89d214fa777c14f1ddd37e66fc8e60a3732c740988b0aa36f16c48a051b584c2043a3fec7fd1d9d4576019859f1dea44ac1dc51378a16101c775c4e90a753b9e3d587949bf3398c2438df89dc71b2c771481d903a3bac35f8ee6a26b0f9c04b4fff86be3ffa88fc3f3073543261cd8545076d42a6813907aa10302441fd9080a13341ec2b980370fce40c41ce50958b3e0eda83dc5730b9141de85e843ca0273eac808d12922793bd61f9909a903b1b0c3658ef49027403c8cc48058e160df23feced703ce3b323fdc5bb03b11fde14e813a8fc703a46ac47e180c644da3aac5ab0ea91f7e2c590a88faf169489a47d58ba642623e6d01320211f2e1c4911e8f93018c8ae473387061cca3e3c10520f51e3e35c90c88333066483b413f82c604fa37dc6d721290e5e29086fa830705d40c141b3833206ca0d8c19903610e061c0839687330e041cc439f87020e7a0c2c175030906060ba818082ff05d40bf41cd833607321dcc383077107260cd81c8838f066c0e343b587060ed23a4c78f0e911dfe3eb877e8f031f5c3ea471f8f021c7a39ac7810e691dee3e6877a800f1f3400347a18f9a1e823aec7fb0eb91cee3fd873a8edb20143b6477d90261df238ec8130e391ebe40e87ae84b31fdc12c47ab8ffa1eaa2a5c7e30a951f163f0854a8f871f7c2a544db8f96136a3d8c7c709b51ebe3e184da8eff1f2426d477d8f8a136a223c7b1088d1dee3d7844686131dfc18447798ef60c223b3c77d06111c763bc830884b31d9c12c40078e3a001a38fc71f000d448e375858b224546ce2d6806308320eda88cc4c9223144f6031913ca20f068488350bf834642fa225c6d9089506be2bd81aea1830e3c8604fab80c63eaa840c38d21011bde36b86f6a11f149c847426d83da09b28d8c35d2001418e1c49062821f05e408746738db219ca102c1a5040907660d181d883af068c0eb43e9871a0fa20e0c1a1038106fe0d081be837706840dd41bd834206f20eac1a303a90ebe1c483ae8bb71b6c2ed46f58dae1bd2379c6d70de5099e0d3826688ab0e3c22a41b9834206e237cc6d70df141460399050a27701cc89d503d80ee40f27fbc5131fed46be18e8317059146b6012855b03b112962529070845b0a041944227844e0c3c11651ab80d6410288ec037223946a600d80aea34f174c30c51a5811601041eb4fe986be3fa20edc069034642fc2dd8239047e076a8b3c37322cd468e034914c8eb71e043ad51a1807a02da8cfc3e70815076e0ed919d855a0ca28cdc5b7093a40228ccc5b70d59465e045800b01ad41460d182c520a1449689285c8a32b0aec17d519383460aec2df81d6a29b068c8a651918fa21ed640987b4a23b0e042b9911ca3170e0c8c5505f8b7e0aec82f518f80ea40fa8c6c077207d1fce2c587f2873b0e041ce41cb8336072a8bdc341065144d60cd917b046244d2070c0e1010945162c591448f73068c3dc518b890e0ee23dcc2b90f7146260389040a2a319ac2c89150a30f0a74358514d8b7e45328c2c66b230716fc3565181809602da406c3a109a11fce37586188fdb1cd43f685c88fbb18d42a587f3101a1f723fac7fd0fe91dde40e8777061145fe19f8298a2fb160c2e986530c3945ee2d2841f076d45e60d187b8a0eb068c83a4481807a022a23ec47d09be12028bbc33b044545d62c28657215d45ce2c291718b62173a8b7c31d048945b62e7856b040618dc125516b861e09128b4c2bd0279459e14282fca2cb0a2c2398694a2c70a2c17e427b850a09ec19451618b0e0f628afc55b0aba0092157c2af065145761c182a30e6644f4894d1290f41100620083fb09f1456e02c9130a2b319b419451578dd61c3a8aac80d0fba152a854c6eb21521a3a8a9c1a303b5454623a828b0d29453e00d80b4a29b0aec0ed514b8ca616bc31f51498ca6414a8a3d1210c31451633586eb0d1d202e10183288f27202c3c95143833616ac15181caa28319ac356513f8c8e173a89ec19b0b5a072a89dc5b520f144e62d78644a26f0e0c0cd85ad03960ee414e84830d6544d63d09129039144ce02180b6a2630e0c2d48485077144be24186b0a25b11c408e512ba0621e72894c7cd0eb1449e27484048c7b157c31e449d8abe191224dc49d093613e2892d0a70fc9448e30d91218abe1a3a257c6f1065112b625684e7095d447e33585910ad5447622f839c8e6716a424683b8859f1f3439942cd859a0c54167426d833209b239cc7fd0e71446e0068009026d0a6e0048138852f0a6c1868296a233142488bc52b0a751ee603b87b8a22b04fc6d2815f1d1d)) (q (ReplayFast.packedGroup 6 0x148c94d52ed88821eba975d1af048d49ae37f923f05c649aa95cc69f2561205e33d83370bd21b8c40a88170eda1d8495c52e986de1bfa973c50b222d4b3628692cca5cb0d7412352e38b7e075a970c50120454b7e228810ea5bb0cf481952db867a1c241bd52c18a520d6435392c0a5b301bc0ea52d783ee071411952afa55e20527eec3591fb91ca639486d4a5ab191c3864fdf86aa3f7a969cf230dd63c9a968c33303520b9c13b52cf8b1e06f2966c70920654b2e28386e6a593073c17c52c7857201cc82652c5822a37d2961c6cf247e1bfa960c1310e064afe7e58184a0ab02e482a52bd80e6075295dc58f03751de63b98778a037406c13952318a1248c295cc1a904220c1c13952b78e0e0df295ac1bb0b26163c37c52b38982118a846c507211909d61818274a563110425b8492901314ac29f47298e522022957c7b708c54ab60e790fa86cf0d341b352ab8c1217f42b552a9869a49ee290927aa54f0d3437f52a58ffe1b4a951c7bf0925201e3c08806a5433f2494fc51b24694a7635086ce8f67110425b869f08c61ecc37f529b86b249ea931c34324c54a66285853aa52b029c94a4fdb8a4e0d647ed52978c521c0294ac0a100494a4e055861724d14a46274840a9fe33fc4372528f8a5248d2916c5050d9e48b4372528d9fca1b9a945c50d0de94a2605580fea50f171c36952638a1a498a942c5bb03ad1b3635086ff247e1b32941c44d021d4a060f08f06a4ff073c0688244a4c71c14931527d8e0a150293dc69f0dfd49e64079022a4ef149c0648184a4eb088c939c58f037d49c640a86e4a4df0cec91e526d889212a2935c67d0d9d0a960e282a4a4d33bac20552678b8e1b32932c06f004948862a892208eeb1d943ba52638c1a40ca930c6a1248248d292fc2df0d4248d433c84c524814976307925b815608a292cc5052045495e03a904c97d32eac0a58be8a4ab0cf491e525386b21bfc928cfcb0305493e3198700a49b207c925cfd5204549169228a18a4930c7411250e5a1ca0dd2923c5050cf21b92922c63313a9490e80286e4a4831b3c91fc72510411dfe3bf8824a47b0d741bd523b86ba092a235c46b09f148e635386fea46f149491ac3530d421bfa919c4e708ed48c629584c90a7948be2da81d6a45b1c9440a522b8be228ba3dfc7bf104948a62c981baa44f205439286d4a44b0fa427c5223844607fc30c52218abe186290fc35b1f8f0bcc7e3447388e6188a90ec0490371486e092869905952a962c481ba8e8b0324552473b8e761d1290cc03f03793f5e0368fd6a2f7096c8bd52178aea00b4397872d0e9a190c0cc81b1081e0ccc0fb87678b42015c20781cb04a60d3c11a87650ecd48462168433242148562c485cea37f11848df506780de419a909c269023d18f62ac863ca37b00ac8de52118736483e8958faaa3ff01248ff42678cda099a906c589215d462e2ca804d2315482e0ec8fe922a541e60399078a41301242c9828f037d128e2519040a40f165402683aea40b167c01685750fd9480e20c881aa403157c2a7869481c300a402980e08fdb1fb404251258b36193420b9124a3ff16248fdc287037d09be13791faa3fb16041cd51fb8afe06c288fc581223d47e62d2802901da105c40d51f787ca176a8fac25b0595430e04290c3039147ce2e081d884370a0c10d5125a24a0eda3d8c7b70f6147c62c981bea3df096c1af82caa3db137425551eb8b72197a8f4c33f1ff5479e0558408a3cb16240de51e389ce14ea8efc7b922760f5a8dec45f0739086e10d81b8a36716d42c4918ba2a607640df8fe90379461e2ca81bea30b0cec1ba8317045145b62ca81bca193019c04550a9807e06e2207c5a103d20722204c40909c2103a838c60f0cbd419e12087faa07f42a477a50138b3e1f9c3f29031214e426c21383b69de301848c5400380063562777c2190bae0332771c35b06ed39ae01983f30f4d39a6299877d0fa11e9e21d87a90f4e40c485390c89cc7193476d4e1584b60a426fcc5bf03b1032e131844a80b7080c2b540039cba000c02d91a301963b7c20c8a810e723832540c2b902751ce60be848d1501016e06584190762000c03481a300b6397c39c83d50b6a398c0ec91530d921b0c1af8e691cd61614335905122da37e447647399cbe399436086c71cd64614734405b80b60f5476a81671d9d016e76b800300d2032c70a841900ba167c1db879f0e7203a42df905103b208bc02d8e0c9c2b3b3c3608ede903b42f41db47f788ea0eba3f9c5570c310336047820480b7016c06640cb800601a481f8ed280073564766881d00060f541e991b30f461d6c3cf87ab237a106472e8ed51da214c48ec843d07e2191c76c80cb029e3832065c5ad00ba1fdc11782311db616bc8824003903a46cc3cf87ab0e721e7481891bd00ba10641d88e5d1dae385476a83d11da2000c70680670fe5000e76a83d11da215cc0be80cb0006461c1ce85c708ae3bc421e47f38ae646cc3d1875b0f3e1eac3ce90310b5a017420c87f704623b6c771843b07e23b6477085d30caa1fcc87b8db49dc715cc323864f0b8e3b6477090130ba61fcc14e90671b691fce01b839b073a0fac23087f31db9385676b8e5d103a46cc3cf87ab237a10641d884b30a620f5c8ec843d07d6191c327864d1db23b6c770858d0ba6186437586c51db9) (q (ReplayFast.packedGroup 6 0x1643cd915a8aeb157c310439180b24812162c5bb0c7509c632a85b720a5072686781c8841701641dc40318ba64312002c391186a00c400286cb184901560f18c0a800b00c41c88c3502f2001409b82bd041500160188be3000a01540d8c4b3023205245ea411982f21394279811d23a2046a02acbe3072230d401886bf188a05245ea91510d8a3102002cbe300620e4461a80050362305413885a104de12cc191831109ca13cc35f8c4500aa172432386c5188231242c5866b0dd645143488119051211e411183ad0c3d015602a87e684e3078c0f48c0b007e2e6a105c6bf188906c60d88c2d0b8212cc27684f3229a12ac820420985761aba0d8cbe3186a167c778879d00ab40c402a815317350156020803d185244745ea4031872230d45d9803100aa0824616859f03622e6c020803f1852302c0f681e3184a30548d18ef5264631143c88be3214e018424683b8836307bc0f881e91816309460a804917aa4c8c0d8420980aa00c41c88c3504162e6c0f78209181601245ea420b879630c2104c1f103d2309460a87b9036305145f1405580622ecc27b84e500aa01046148407265101561c88c35006209bc104802718622ecc0028b9b00aa09c410581b1184909c6997808484df15cc2ba8c29009a302a0d8c72f0e9a40c4013826f188a0b140d88c2904e201245ea91bf188219ac144869484e3009c6058767009d06c6013804d0096302c5ea81b104d209c435a8c40858b1d34818802708ae0e74614804d1816457c0d8426f859e1fac3979031004e16742e486470d723104624826f08ae11bc1ce8c2884df1bac19183112246188c136c1b50445082e397874d2062009c1058c290ae60e7422b826d0d823112136c6c718824514624420b809a012c605826d17a901560bc805900ae01546168c1517c612840a082c5057231143608c24841300c40138391186a2ecc002856d0b1a163c2c58c2918163104104820b1736013c4178457073a1e6439a872104de3094997808500ae015439b482f98164c9c3a88767a42606c2105cc41181630a418884e5063e13cc01e8bd508fe0a64230827113bd08266058c4103da07bc0f18c25173630548d1911e806300c4618417383e207bc61291fb181503860bc817b0aca43e2018c391186a2ecc002832302f205cc188817b118600940d081a30aaa158c1118c0b182a00c42ba85a103c6238441785c90fce1f943f5874d0c860b3c85081b1041608241e883c3173630b48fc80e10ecd457e238846f17aa09c4620511f8d723112417c005072230d40bd8179118600942aa856306220c8c0d08223034630542d08c0b03c6238461a864d0342302c0d18c1503c62ecc018817307a22e6c0768057105e021407c80b9242d23865d984f709ca30a4203903f0c8e1872461cbb309ee13941c48c29080e0fcc43843919766001427b817909ca05ec1c888c3004a0e24614840707e6238461883d5173603b407f883c91c30e2461485610b06139427984b31892196430c86eb188211dc22e88e49187447c6188311064606841118563034600142c18bb309ee0c6427283cf1852101c1f9861d0ca630f412388c30c66238288fd15f1736447c1e68c2ca23f457c5cd8bb30342302c01892c70f220f4c88f8c28a58f068c60a80630b5a068460581790c86429c778913107722f8c622848302820af414e8c2503be44f28afc1a11816068c60a81e110a5428e0bc817b22bd22e61188c14872300141c8809f8b06027c2e74391a14622e41c8913f8b660f62851c8b917360e446148bb3000a0c8c18c90a301da0fcc1e48c2d00b244fc2d785b5258e30f460a82471786105c1188b16a27f160c89f9331a3c230f289fc417227e39aa963c323063205ec2d785b5048e037245cc39111720f5461848b9985200f45ea8bb309ca13cc259845f08f2428c1f98a088e6f2f8c9638c1487230f3c99841af82f204e204fc6591891001645c8391185201340208c0b17364cc400281ef079e30d2002c8b918722ecc1c88c29009a302c10680411736009c0d7874f0ea21cdc16783f501da027c0028084a66301045cd804b17aa057c6184391976630e445c8391041a4cb4605532f81d62fca996c04917aa00fc5cd932b82ae2fca1c8c4e509ee0e442068bb318720fdc1888323045226da994c3f313414c9e3cb911e8f270e6c3c98084a64b05ec12080dca6470ae488d53218a3a4bda8d6c5b503b141960d191ac91730c44191822909ee139461c8bb320ca102c605820d07ea22e2832cbb3187213dc0bc84e502f606848328025081a30a41fb8870a63f05e40bd931ea18705ec06e9025045e037c861531f837a06842a98024a63b0d2c1b448b982f205ec45c88bb00494c6e096817e8df714441a086faa633170403b918aa62f0a240dd53158bf6181c2b553138b1a162c23b5311834a068c122530f8c16144c22484cb07424bec23b8fbf0d014c3622484cb08f14c2e100824aa6130e241c68404a60f18142fc856aa60b1a0c344856aa607146c94f907d0a654bf60fb80c125f94c062ac854d0d294bfe1f083d90b66410297ec3570c663f8297dc5cb25f30eec1eb52f783061cfe39f8532a5eb242c0c78986a5e715342ab86210cbd42d6282867f0dd242d495f52f18baa0fa295fc4410972118a126c359257d0926126831704914bbe3058404a537) (ReplayFast.packedGroup 6 0x30a4017857f035e31142d48c250ba6194c35a881b083218fc1208bc28d6b037c0738bc3048243b20d7cc450b5205e460a87c917c606bc24183b9026e1e8c14e875b227915fe622857f01ce2f0c037806d182a1f245f1457f988a16a402c808510361cb420c90a7178601b489645459872304c616819900f605cc61883d90a8a2ecc8fc93308a8b30e43eb8c13185a01640cc858302e605ec8098403016a4364103821f01be302c04286b50e5e1cb4622874d214e16c485085450afe206c1dc92f509061ee42e74c13833205cc1e48c3109da13945f9853b0a6226a239bc4170e6d30468a48c38981f19648914bd3822a241a0ccc199186923860d08045004906660cc87d7984a010c9958bd48e43037c07390d7178509be06f80e720ad0666612872103322f4c137838b02e623843eb4bd3987205ec06f80af223e40ac8dc47d78fae0212470cc390e5e40c48dc47d782f205ec470419984de0e2c3908c2502e605e40bd80b521b2081c06f87d703321d44167808511c3014447047d7987205ec05a821f18151c861378c25187205ec013802f005a00ac390858d08060ebc05a83c3043e30446098bd28e430464607426f984a30e43eb85d302e630e40bd8c2d00b2167c3909013010a1cbc16790310e9a1fac88f91b9016a011c021826f18522f542e4839d237e191c22b8c41224630628dcc3eb0806426c614511f82e630e4103821f0332302a809c17b23711c8602c8c3902f6037c3908027005e02c42018c288e43037c0b98c3902f6404c05880af07d6100c103821f1852426c60587990e420662809c0df0b3e05cc023804504de30a460590130166081c0cc874b0ea2429c3cb83b7084e0e6a809c047185209bc2cf817307d60e6c3c89013214e41ec21683b68faf309403d8c390fae037c6168c3d00b2447c0bd91f30161447e0b9826f22491f5e3eb8c2502e630e40bd8c2d187a167c861911f2373009c9a150c3985a068c03791b902f205ec013802f004a0e2461447d7984a05cc61c817b182a015c2d08c2d187a1f5c5e190c325ea206c9a1c02f005a30a46058403240b087c05a50c380ae002401390c2a3e7100c1ed51b9a5ea206a896cbe30e663112612c005184a44b406880e302e6240a896cc2500f64812612c07b1849447e6168bc3186a30f42cd841f103530960b980f9223d05ce61c8055813e01548a28c25023200140398172984b30d40f78c0a80ab01545cd4173813e2f8c61a81ef1816163c08c8005001205cc0a28bd4917330d40f88c24813f027c02a912d0232001403a806d23c230f45e18c2d000a01b418c807306460914071841f117203dc4a3409fa25a0464002805506460c6404f85b30b6a16bc03c8247240904660228118a25b015489690b4a093160c824512d8b6a027a85acc15181607845cd4c1388ea1b146095025809644b262ec18b142d04662c7821f037901565f9831902320c441ba84ed204a01ac032933321ba01a4004817909ca0c7c043911d0a7e14ec26783d5023a01545e1858f037e31743ea8294a04b40945f9831902320c441ba84ed09ca0c7c002803b216a428c070808b237214ec1ea84cd00aa454c35682caa373236c8f9502597e60c6408c831106ea05e40bd8067000a00ec85a902500aa068c82880250716019c0bc84ed09e604e425384cd11b7213c0c5818911b54096033800500762fcc18c811906220dd404583cd179e47845e3933290ab21546084be7a04a2f3e07a8004836308c420f91b914a104660d8811900ce2f8a08cc1b102f2001401d90a3216a4d141e983d502322f3c09c8137057a4d0a5e7cbdd17ce056c5e7534580aa41e45f150b5843e42d29a1c4ed09e60f341ea84a6836306c4631c0090076001260cc31109ca187c30e858b0de9215663181e3183106c69a18855036201a402a91e10b0601ac034806502f64cd49a385b1010e173c86c860f015d06c642a93430116001407a934500aa0f540d88c30a68b05e40bd81a3229a00941c584ed024a13cc2588bc3185a31145f984190e7121569a1934910aa068c9a2534980d24d129a3c4ed024a13cc2588319064609145e18c2d182a30f46228c5d0462123458e534587a6015661a805518294d0e2c781bf050e2fcc0a18bd4a66b13dc2728407000a019403580e317862ecc6148c2d08324cd2991d32321913f367e690a0a6830c8c188817b016202cc0228224a67f010c057533d81be206a99dc17902f6068c03b8024a67313dc272817b016602bc0238404a66f105c43b533587e6021c4b4533393f606244c5532f8a52060a994c00901b94c9e773839aa63f15bc0f485c8a2b701bc06e511da2b6447297ac41718594b1e09886a717d5485e84792139fa20da2902c0ff01b12f1e5e38c5d8836106462e51f382f205ec044802523a321a40cb8884a2bf01dc8f94bcb8f0a0d923b0c7610f112f1e27b84ed09ca13cc5e58417178d456e480914b83222452896c1792259451660a81e91869447e071890281d714a49478fcb2121038e5f98005176603ac0718b9b00ca2f0a88ed2f512cd43e62c090a120560e6a867c419116542d601f931ea09319642e74c8190e22224211887698fb045485a48e190a60092461c5d3229521560bc817b07120104012482f90aa00923dcc65318fa46dc640479b8b6a173a3b3d0490c351cde2d2881a8d6b)))) (q (q (ReplayFast.packedGroup 6 0x2f453a53919cee4f0412d807303b216d473f81f127214f060e181d7259616d40f88e7ea77f0cfc1ba8b13067e0dd406f8abf1fc639dc7378b4b03ca096c1639391a72232f29dec68f05314e969d28a5496bf2d7c58653bb88aa13e29dcc52306b23094098937896bf2d7c9d78a6aa76f4edc0f581e51cb54ede65d81df19714e765518ae1157228f41a7939ca76b0d5c93d53b38aa2173a9d2c1c52749465e0329196a7230cfc033939101154ec60f68e5aa72306d49c853af86aa4e729d6c03b04454eae19f837aa73707ec1229017017218949cd932ea75301a46fc53a7849609142dd93a380d2454a31bd1470c6e18e49d1911ea74b0b7473853a38db24d32324cf471e8619247a253a1802602c29cfc03d052d4e7631492fd27373f2c7ee539986c64e02568c08315a14e5e88d90c8a28f18248a342a782560a9a9cac52921210d1e1a382d706d14e4e0958dfaa72300f4148538f863a0a625adc3310dc9136e8758c0888b307ec1a0860d0df20a2411243ef96b62d3c535850308b20fbc29484daa71b1a6483e538b865e26fa850c9bf2142285a9c4d00b142d17de3208e828beb1c4c74445478bee151c2fa46b78b6e1ada9c0d38114594e1e3078226a70b1c4c74d53838b8e39fa37bc60b0ded493e292924ea7031b749bfc7111d114df655180bd14794dee1a59264a3e747cc41353799f96060290dcc29243606029bbc1a7269d41567ee9055265d4a4626e9290a6eb1b6c0ff8328a5fb14a497e533586624cd41b5537386aa060a9b8c17904ba3f9a916c679098a48b22cbc6070b2d4dbe6b192d91dfd4db605f8b68a6d70b2c03981d8a6d31a3c14a53679322499450b536585da0b6455c52978a1e4a5a9b1cfd106d54d861a582ef242624d29afcfd103054d762e98224a6b70c74187832300b54d6618e830f05254d5e1019348a6ab097c339535385260a5402481bc95f317a457c53518a0e28329a7c25d00494d3619f8fe71ffa097c2b54c1180d230429a5d1ab0012010482083dea693091c995824aa68f0f941f38204a68b139427b93390815351e6a38d4503c6353a9a1c04707c1016e7fe805b06514cf61a5834714d54cee02291e4a66b1e147ea881aa66301bc8a641f3838607ca995c06f22a54c9668380e51a914c7e0768d06a637097c194531787120e2c1eb52fd817a060a359c5510a9a1aca929c33f24a54bd66a48b1fa5ea2c7c05f8a54a5eb02f40608a82a5d3011c1d752cd8d1e3b22965ccbd256639ba8d5c3e123560f5a959c06903a93fae0728d1e860f07ec19f80e11fd6088a119c30704654a5e1d08404a527024c1025265817e149c0c15253844a48e613c8328a3fb07fc8fb51f38f1a0da28dfc1ff0bb546e62778404a2db179c96545978746165a8a4c2eb06d9451e19f81b7225b07ec112511f8c6e18e42b546cd86a61b32883c5a1263d43e627e92b2a1b3143494950cf86ae4a5a35ac1870d692f9e0378be6a18701641db4c7d866a31f2850c52525f9421e291931a902f0b9c40b507d8a52494a1c8c1ef07211dee1c3877a888f0e1c2234259833e0962614c529185130961a98c24a0af00e48fe50398b264c5a809c037237d128e2dc84a29f07019c87b4d3d8b1206fa10dc0450435318e030873287ff3e0c35c86c10d7e3dda140c58f07fd099e1408266809716440254c4587164cea61ec04d22d930d619e92cc986301348834c2d86b23f3c7e485291852060434c8125095530a61ac86fe984b148491c4c198a420d3434f92e9179d30562948fcf1f92060415086fe9827146c2994c1180ca09225f1c7cf0a652f3e177836c9767421c0c04ba3862e0c2c11249358a4604b40c048e18e0e40e2459c53320fa1bfa458c3e30a06136a417c24704960234932481b8662491a3fbc4851a791f5e30b86f687ff011410f81c087f30fe41ff84f88557162c01842a985560c0c1544267820a099a207c057081d1f262c7821d0379012e02587f68f7332346b581e91ac11d366ac8d6103c23232397c17902f62382390c58b228d1ad60c5891484df40c484d419980da0372070c26f01c206645d184ed09ca2e6429d853102e626a22a2c065179d06660cc8173010e318c0bc817b10a620ba0cccc63187215140cc80048a8b318c1378173187213b4279806b00ce12a42a280e30333436420181988a8b246c49a812d17c5066661c86b5033109be13783cb0a8915fe05586188a8b09bc1e88c6302e615fc2a287208d6b05ec35a4545810e15140024721987205ec99a86b5843e02ba2bfd33502e615140cccc0b185200e40cc454582f205ec07a8087185a2f0c20c88b111660092137c0e1173507262d680630c8607220d7c5830f3506660b98c3902f602c405783eb040e087c87c8c0a81c31f5c6098c2d033205cc2a283cf185200bc07085b10afe428a070c1990a8a0f3c614802f182630b40b98323063203840d78bc300de30542d68c11187a091c97a933d01b106be0178c39182630b40cc817301ce106440d85a5229230f2070c1990a8a06bc61283cf185200bc3eb8c13185a01640b9817902f6038439080850e5a190c85387e1182a068c012826f219e2f0a137c173182630b43909325187a169486141af833215141e78c29005e304c6168173188a16a42bf81af187a4bd4137881a835f05cc6098c2d00b230e42a28199079e) (ReplayFast.packedGroup 6 0x2da65b78b691696131491b86a12481500e86b940180e201941ed53ff801204729a9c34126a61be29fec64b1e494fee125824700de435a9fcc01f002202ba9fbc52906b206029fac3410d16144437c4c1586b23052997c359265d1036287840d09de11fa9f9d37f1573487c55c52278b8e489c9234ab993e62ae44c880df0256020c6fd939719794fc62c2868f27df15642e753e9a7d24fb651e8e76a7d70da47e89394a7d342849f3c33921a1489e2628679244d2df62f88b7c8927135424953e587760f7a9f1c08315c14f860349074a7bf189405c8248a7bb132c22493db874241129ecc58b0c354f5e03982488ff306940d182468ca31fe432852519fba0d642949250a7ab163c30d480b8db6202a9e9c23721f54f4622484cb0a1e0e8423b53cf8b06173c9e6c5570c351d3e3a78248a7974f0c0398244a6371b6498d53c384960914662c5bb22a532e66628cbb03c632e29e0c34101a61bdc68890f1a1e226fa9dfc00b01154ece9b7803b002602ba67ed3cb01ce33f29d6c66b202a1a3a9d5c7bf091d4e9622884f8960719d434586cf098a2c0a9d0c32f06d505b63a1873d02d94e762a7868ea73314843538c250972110409792a2a71f3f54923521b8a520d647e78fc924354e061488593052939d629184b91ce94d4e149858f26a54df619b9246a6f32094381536d817a41f239dc35924c903ce39d80f2a50300f408e51bd8a26182c37c50e1904a1d1c49a50a193a6034c8505097869a0daa69bc06d026d083e0fb820e991b01940454bb39fca0daa3f7c3f120ad08d61ab862904691e5e28784048ea31a8c22084b70262124a3a7c5bf0d5d1d2e0f68f068be732346b181eb1ab1152627884e308f10fbe2918bb281a7034c2a4860d07de17d22bdd36f00764e822a4d09705a6034c19f92810a921be4742851106da1e1c39e89a9143e13140418e7d197a05c41e884611cf115261f7909705f60a7474080d30dba0cfc103826901be0a2c34186890512368c1128e5d044e00d40d281ff0af606cc3a5874f0ea2190c85387ef0f2e152432385f30e2634da2f9c68b002200ec0239305197a39e42cc91bd1cfa134424183bb041639ea2a4ce811cba15ec11281ff044e081c2a385f307d615242e890e11d06004401d90c5197a39bc0f0805703954a061f78a0095472a8c76b928119b92a8e55181e903de3b32965d0c926de01a416852b78b96197a51ed365147943b60f18e70a13f0194034824484ff0c7413f8224a12f0fbc803ce77157f0bbc51ec2f1157d0fbe4d480d307de28f41ae81fb151e180430985dd24de1c1c17986d702e63f9c58f825f200e42bc84f90a4a00f034c1f78a3d06ba07ec54785dd0dae0c1c06f824721ce01bc9b79006951f1b5c19f9253044a139414486f8947b28f41f782f315711bf61a786fc947b0fbc17992cb07de43b45f98a8f01a61b5c19f9007256e425c3758b1f007a4e3c51e52cb8386020c96552b7a00e425c0da803b044d425e1f782f301be425c04550ed951e4eaa69bc33f0fae1bcc14490e096bf339c78881e11dc12c7e19f827921d92a8e66881e319a52a3e1f783711d1129d61d79207008e088a1f7d1b107dd29562ad85610c7528f619f81b527590fbe06983ef14aa4adc5478629154628f452a829d038a4efc0eb9285256616d46708f2503e23d3a1f7ca7507de2a8e90f8b5e87df05d4069833f01be1c1c30686fb0dee0ddc3798317068a0d6c1128229161a06d41479207017a4bf486d8d370e9235b41f78d6494eb034c14e835114ea2a8c97e85290e8e20949ce87070c1a1a8438186250cc129d614e93790386075c96c92b30b6a2c7a150c5b127661aba069d39901a60a841ae8a7506be2d2c350936d20f94bd69e687429fc71a7c83e42a1a702034c1ad82a125b24bd2150c0d306b62ae4150900694d74df458642a18542034c1ad8ab906e20c5c06f93d100ca29ac7f1937d81d62952535cb0d14d602f46ba42a181a60d6c9be92b305414df6069835b13e64de69bc937d05ba39da9bcd3c327824e9273ac4411765034e9cc80d3140118de1ac852926f23f720e9ce75053e3a6a069d3cf05e64f4c06981fb01be18dc0e993d1200e2ae231bc33f01a64f3c1bd82f327a6068c0fd91532692006431b870ca7a30cfc9b793d0917322e45cd53d3867e0dec06981fb048a405c19f80df0e1a19548f4822521ae068400c863797e618da9cdc35927354f46136808aa79f46c40694b1384b60b1a069cb1301a64dfc0e182f325b24f3a55cca3d01d62ae29e7d2cb1a92020c9be53cd8e7a05ba069c0d327014e4e6ea81451c5943b610b832881a72c4c17980d3212f425c8768b0d27262952876d3cf00ca35249be80bd1fc629aa84bc06700da4f32069c33f01be034c8768223212e4c92876c0df21da4dbc9e640d385e6034c06f81b501164f3e8038ab9272628f2069c0df223604dc045801b01a64f36803937d1a914f267378d4904623a0a9b7c03b011533f664680ed19f94b8e5ce8c2703e230da150c1c303ae4b8c0ea92d90b6a01cc58f8ab926fa34e49b782a11ae52c7e58f93c8a79732340728c8aa79332349b781f11ad54f1e0338136a78b309c60b81e517394f0e51e93c18d4241f29dfc2dd1dfd4e4618e822296274e649df833f06ea2c4c06f8abf1cee4f0412d9391059616fc0ec806f1a92)) (q (ReplayFast.packedGroup 6 0x243c27e8911105220aca5e94b709f610a448b860b261e0e842048fbf0cb616e434090411fee533a32dc60b292213bc20480911f7e53b41a194cf015e410402185b308fe1bb432d54ed8c1620a441591bd0d0216cc32f51f78bfe47da343c6110d0e1be2957c517097614ca33fd2590cfe4abaa75c06f235953a61ac8184a9a31a7c24b532586ae22ca3a8c5230ea1435686a9324a8770624a68413186a204c29a8c50126a1493e1ab924e84cb0994a1d44a380ea128a417c32301c2177418882288ff31fe441747b38a421ecaa73c06d21ed1d560318754a4d70d3493554e58752470c01254e38316213aa70c18b12f941fe28d907f0a65537e18d84f8a9b7536c05a54a78716068ca5354679ad2519c78254dd866e1b92a6dc01b0239236e29688daa9b30c2c16554d78026002405a54d590fa19e444a54d38b220ebaa30c0bd28c153461a58934a6e702f49b954cf8026002405754cd8b8215aa974c40325d1532e82884a6a99313fc27e8ac4a98f0d0437c54c58a364a9aa61c31506160a4aa60c107023952c60d094b0a97f2a8c91c8c37173a07a460b54bd8a022462a5dc31d04b64d22a5cd3031241526e296949aa38711348e154b789fe2432a5accbd1cfe07a4737444b84be112aa59c60d27e952c60d28224a12f0cc484b54af8b1e1882a56c4c312c952ae2ee80e0a95341ec813909aa94f170498a495ba606256a890c58b22421882a52c5850b120a4aa51c125095152861b792a6a93f481c149549d89fe13f4504549b8d6a14b42a18900a9331a844f8427f867e09faa4bc4ff09fa2392a4ad30312114c7e1a093050df122ce28d88b299174c7c07880ef1915524e76a8f0503c2336aa48c513080915d62a88574a91f0d5439f548d879603f2a45c0a90049470e12e91c2a913045c23f54878b1e4862a42c50109fe2842225c6850895520e28084ff12d92ae655c8e5ea62730f423c828f08ed11b6989862088d711b423554818b1a197aa3fc297052a0cfc0de547d8a0213f4511547b93f206444c454798316065c4c352e98b1a4ba2a3bc31506160a629c0c25d053128d601e829885b34e0417682d9146951d61978331138551ce1858290a80f501c6a4473f8a3a1cfc0c05471813a26229afc34b26bd48e61419238a8df1644347459b8b361722a36c31d061e0a6298fd31f197951aea358eff1e0e07c4669546ba8d633740f38cd4a8d707a40f28f20a8d301b40378b12a69f3ff49a783289fcb3f941b6546784623d1aa32c5590a9a1a3a5d9c33117662d6a7f9c81b06623fcaa31cd17041a3b52909d213030551861aa9320a70328dc16e8a62a5ef14741a592f6a6d34e049b4545f8b8a197a82acfc91f9e07ec1af90548263148c09881848fb70d343ed927aa8bb15942a98694a7d706249f544938926408a328c6511045516e0d48db4a8b330f495d91110811515e28886810de930b62248c2ca8ab4014373545386520ab412252f583523ba2843d087097e04b497a4fff86a23ffaa28c58320392e362c98690967f2cfc5c68b44967f19ec59f53bf80da04e20e0c58f0381376603293bf01a936fe005800901a936de01f808a854b36fc6ec81e31b6d08ce0e282dd04660a92a27c175132148fe91f86d2a89b0a740e6540983d23c4297ec35725f948761af9408881b48a495d9111186248742064b3f8cf22cfa5bec1a91cb9084e2f48b7c83f308c4788409b83f2026c109542d86621b9a858c5bd21614e5608a92bea1c31534a164b9197224e527ffc7430ee60a9a5c8c7430ee61a841534b7f8a0e408a5bec67b0dc50a9e12982d5054d1ba619a86e8893b156424e4b0786b22c16870927a84d702e47ff42119faa1b8c3af871d04d6084257ccaf916fe2c1c2f58b9095f32c142f38af8960b2df458247d786861f5aa25c343065151262c88694a88f163c30c54458a9e1a425c6c67d171919b63368690a8870d0c30b90a11fed510630690a10de550fe2928a82a7d70d649f5543d86be405a7fcc34d1ff150ee2298672a873339c0768d1ea86f3f3c7e49054a86b1c349375433865a50a2a18c115143d50be19a916ca85b153c322542b86760deaa07d40f0f0550a61a6941aa84f1e0ca12cfc924f5508e17b93849fff049434c86251ffd50862d9856aa83f19ac98086aea83b02e4122541b85c60da23b3c58b0ecd502e2c7940aa833073c122541784c20ca2a0ac1fb1ff6504e1129411808a34f2a07cfcf265d50360f78f20a81700fc0df54099f9e3f2490d831d20a94fce2c285cf0ab21a429f6c589044d4cae2da932aa0ab0d6482a53e9807a046a9e0c54d0d214e2686d8222a6cf01348c350f18b0a1a42876c00d002a022a850c229044a401e02291f0960746f43894ab9a1da3a42069c0d315722c0c17985f49607034c90f8a0115720bbc9c24ad1808a010c1484ab9a1424fcca028ab905a628041a6836d0f063f3c9b34ab9a7e64284a02900681a72ae451e80d314020db41b7938881a72b449f9834101a62c0c8de90f11a0d2c0e55c93e9278228f456893f301a619d434586eb05122da41b68d071d0239743c3820d0e4a2c0a9e0cad127824fca9c4c34d271228aa9f1ca2b085a285a568cad105f64fb4568d0a127e6501406f80d3276632f49f1842d15a1501e0738cbca80b0d744704b6f869a402a162c5d305892c0e57a86a11605) (q (ReplayFast.packedGroup 6 0x426c1c080370cf254aa104d067176a305c10481e9173a019407a8db687ef10446158209115a0fda2efc5bb0c890fde32385df0db230ec61b8bc50af20fdc8338791182e429c0f481e729e22e74613848306fe466485c48ad8822195462545df80ba10640728e6a882330fca938c2b082e10442ef88ac956703d49b748adaa4e30ec352c6db0dae511a208d5271856104432386a51856046445688af87e62ed2456cc2b186e15cc1d883db115e0e6c81888ac915f04640198bb4915b105c2d2879d0f520edc21d805101be36da352d5271856197c208c4170db61b640d085890d4a15ac47183f107e622b42088c3a915b1b6c36b861918751a962c484170db61b5c2e586191876177e1f8864b16e9104608c8c2087332dd447185cb0ad508261048c2a853f017420c90948413549c1c186db0db21b5c0d0829f006e08242bc83990b120fc456688af115a0e6c2b587910b3216bc2d885cb1596192c2ef8c830d361c5a1ccc209053e00dc088952709c613c41cc859308fe10442a4d1dd204e41ea208cc7107e211845624399841215e414f80372a4e0e0c36d86d90dae06841cc841107e22b3445788ad07362b2c2ef856b0f22192c2cc864318de1c5c86285b7183631cc352913c88230e64104952707e2193c5654399841215e414f80370c8e30dc2cf85c90fce40c48ee4209841254a410483b1073217141eb4399853e044410485492a4e2aca104c29f2a4e0e642088209156710541f98ac508c231e455991e118e10826a93839908220a7c10483f3158a11846214209853e549c1cc84110b3e044418986d706422eec80984610d721e4456d8ac52132429c33d8647084a2aaca848fab052a082460b44118db21b5ca874399853e0444a9384e309e211fc2c98b8d0732132c2088ac30d3e133c56e8423159d2b0e34f8ac68823311c8db8c368733115c36d86d70b3e4264323864d0c3231ec6278c770e1a1b0488c91c11eb50a7ea9384e309e22f5c904829f08ae11dc208803307e622bc1cc84cb099e1e448188ac71592190c3f3869f18a631fc63a859f207e10a45614c7f8db61b6436b81a10b1215ac2d885cb0c323d6a629d07b18a631d6639951d0d6253e460d441197ae482427884e3053e11dc22b95270db21b5c63f8c87082217741f883810996133c8188ac70fce1a7c83d8c7518e61c348cc865ea0f7167c327907a882310448fd858f187510469048bbb18fe4afc08c8410a57f313c3638c6c977731e408c8bba990f15cc2be8c7098ff1054629c5890db61b6436b81a107e222bc26584cf0ad62b1c2d885cb0d3e1c3464343f780660fda14fc29f07e20fcc20a4c218cb22efa20acbb5023230ea208cbb717761b1c5dc429f97ae549c562829f050e047a14fd5270dae2b3433c8bd72a4e1b5c566850524121b6c5c9829f18e2167c2088c790232163c30c8bbb0c8e40fa208c5730b3e193c2e487e70fca40c485391dd2a02000420a841107721ec622087b1257d2ace63f841715850a7e62988af0db61b6418d8321034216242b585b50b620b246108c85053e2aca104c6d90b7e0822a96d0ed024154a62c99528a3f701248fd552b97ae482462155298db21b5c90485490d1d549e27a84e3080e046420255258a86526c48a511d8e364472a91cc5b186d313636086b9189a2e3462c55218d722eaa62dc1a10b12316a3a9c6d90b7a1d4aa8fc02f23b9533636d86d907165332a8ec6d92305546e36c951a984713ac1c481a10b2a138c36d84f5064e42c46118b8d0d723082a8dc5bd093e1ab2a84c6db0dae3d6c5de821f27a93186a81859507121b6c27a832709d6138c0d095090ae2318463490b10d7e3212a84d5090b912e3636c86d717195466a8180570db21b5c6179519171a310aa8cc5710d72311c2db9125187d50866238667188544be39690a7225e53c25c6c28917190936294824c98b71b6c36c838b2841315636d84f5064e13ac2718c5b18aa0e2c8584baf805200ac5d743f787ee0e6aa8bc46f0d1d234634f88d0aa2b0c4c18d86d706ea1c3aa89d4792a2326440c48a00aa1f164c347550d8a7643aaa85c64d187d54263268c2f2a0f16e461f55058a9a1ab2a81c6db0db206841c485950ad5503e2bb845d07e20e02993c3f10af24c9c21f497b867a503a4b6c96d12f617c44b5496d8bd617a44b6550187e215e41db80010735396e65c81ef03d2396a9bcc52906ae423c319874726f11af61a685010d7953fe26084fd182553f63078660a9f704ac84882d502d90e7e2c0839ea00f0a2480354f9853a44f2a7bc3e5081553d60ef8f10a9e70a74321913ca9e316b48664ef399d6053c6544e719cbe39c40f08cbe836700e40d94eed9dda3bec22e8ef2a9df06a41728ecea9db07ac76c50ab8a1e11da1cfd0ab073d52f603481d8a7ff00549ff54b78156089a54cc5eb1531528609583510e7d503e38486f4a67f503c1b646bd8662304c45987d10fb23f543c68b5b0d7a0da2414c80316b51bde19e87070ded1bb629687128a5f13f44888829105652f4a5b84fb0a5e243c21489170c160e84a4884091f7e13bc1f3868108fe3fdc99f452fa97a52dc297860b0cb7245c214890e8a5f196c29784fd122220a441594bd296e134c9fa8907121e10a448b930f0742172c489949107b610241f3803b015e1f5c383890b0d3e0cb4a5094288cb7) (ReplayFast.packedGroup 6 0x92a452c54d0aae1872406c11513491fa6825835f23591d4e3a98dff09123ab23a9c487090a3822396c5090a751a9673f81ed1ced13c647788a50192231220ad20f0fdd104601c839c87ef14344bd4327809a082462293188413082419383d108220fdc61386cb1865104620a83270412165427184f106fe104220ac209064e0f4461982090b2a0fdc36c86d70d1e1b1462143f7864e08241e98c36864f10543968415185e06841048595299a1a9461182092a064d9c40681a10b2a53342e287e9115e13ac1c484e30db613d419390b10d4a0a2420a83f70b32015c3a98085059e1fac1e18c60901b08249b386a5051210545d08bab18b62b745d346a5882a1a94396d523185d1a9620a8c2f041216541c486db09ea0c9c27584e3034242c461386c1188d10561d882092a0610542da83df173a0824a8184150b7e1b6c1c486d90b2a43142da872d25c620343528c830d823142352c80d2a1622bc10484170d4a1cdc569920908de2ebc974865e901b0fdc6368c6f023247e45dc472d841216548fd936705122e7420a95030b7e16d485c8bd902ae2ff2352c05907ee47e48928571177510561fb82092a0610545ce8c3b186e04642d78bb5187e47e49e291ff17ae057c1e78c32882b1a945ce85c507620824a8185c307ee4d9c02c87e9101a1cb4457808500521052457c3f701da1052396c72d29e644ba406c3f7183a307c08c91f917611a963528c1704124d9c2e287e92a0616dc1d88c470d82546461347538b8a08242ca802b0ea604647ad8bdb0d8247ec6274753841216540148baf23f61d4a352c2092a0616dc9b38bad0d822e7c144952087ef0fdc5ce8ac3185e082461e85dd064a0c4c11488af0d4a10645e246a58412540c35285b70b7630f42ee8325062608a4561880d26ce01341c484eb06361b5c19084f1034222bc4568665126e02ac050920707a2021ca728693094e04ec38882f3059124de86484eb09e212c41e8831b06420b446198c17188e2f9424282a316a91a961048c3d0bba0c941898229101a1a9432f8937115e174450c48af841201344574ac3878e082249bc209078e30ba457c06501ea022a406c20907ee0f4c5ce45d18832105c5e6453189d6138ca8643f78bba0fdc2e885308ea72ee45de86c1176d174610495030ba2316c8f545d18412540c2e5807b07bd14c61fb807b0412540c29895230ba20f7c27584f10b5e16c42538c3f186630bc6238417090a2e1a2e8c64b186e16bc61f453187ee13ac271853b0c9e17141fb807b04124d9c2ca8c3d03420f7ca6685310fd22b84569842308562b2c05589368a6308242ee8753187910468fd847a87ef0fdc10495030a6216ec1e183cf0b324d9c208880d0c9e15bc3f485c915c21f9485385d1085630bc7d58c168ba3203432782092a064d9c1e785310b761fa41fb8c3d0bba0c9418985d10451203610483cf186d1fa603d8325064e0c6ca5f92e2882308241fb95030a6216ec1e183cf09d6138c29f88af2a290fde10495030a6216ec1e7864707ee14b4267920707d630dc20887e90f562fd4078843e87ef08241fb880d0412540c29885bb07860f3c9b383130642481c2378471052a22be61b8c17041207a4a8c4753864a0c4c11446a58c9e192c63745d1841230f449b8ad30156481c56584cf08462b82298c209079e177432f8c3d064a0c4c11483c300f6540c2cc9367064e0c6c6178c3f186e0e0c02c84170ba2192c2b79125076e23c497194bf0f3a401c2df942122a9117603780d487ef08241fb84cd187a13d427185dd081602aca928bf487ef132c903420988ba316c61b81a108ba0824a66859318b60fdc03d8c430d720f84a8d8c46841330ac10483f708ba316c61b864f2a3e40c43f38411a20e305a104cc3b0a62046445781a108ba163c62d82090822315a298cc2b08ba316c61b83f7005e01ec22e8c5b07c2549c2b9909b0f2240c432187e716321d4c35285310c8e166a3a9cb1908ba0fdc5618c1d0b42015c0e5829d0d421d4c7ad4ac388ba0684a66859315852c6622e8c5b07ee068461b8c3b03d2163ca668c1687ef08241fb8c5b185d0fde1fb845c958b106c5e4445d841230ba1fbc45d186e0fdc5ce453187161b6c36c81a10b1e541c2b543f787960e2ca9386d9034254a429886c50d7e31e464286a507ee16f4955453187161b6c27a832709d6138c0d08c6718d2163c35c90b118d511761c595270db61b6427184f103422b1458c8b7b18ae31bc1f885b90ad6164c63883cb18ca11dc22e8c6509d6138c5fe853b0a622de25bdc38b0db61b640d08c3f0b7215ac2c98c430d8a0f2c6194b19958a0e2c36d86d903422e9c5d485b90ad6164c5d58add8d721b145d6951b17492b165ce952715ba164c32586250bba138c2788c2b0cbe310c1f883cb158a30ca56ec03f0c9618942ee952706360684a6681bd1856197c80b83f1163218cc5ba4ac588ee11745bd4ac398f21ae4a8d8f5a8823313462a43f78db61b5ca5742098db6104410485af0c76195c6254209882230ac1fb83f107e6082456181190caa2efa561cc2b07ee0fc461d4209aa4e1a94636820911590fde61b952707ee1a9420883b1064a0c4c4568209013208a41ed803f201a06f2456c6db064a0c6c31d86410b7609121fbcc3708220fdc61595270dae15cc1048bc508320a7c5bb879d2062))))) (q (q (q (ReplayFast.packedGroup 6 0x2c6444445698fa23f5444a86e7066e21721ccc7230dcd0e3e263853286f308dc46241b1828222240d88379107e10c447141b1828222244bd81b1071e0f5447580fe871f21942b085530cc6197c383862083630504444838b00220e2400f83d703620cf44bd838f0e0e02d407d8019003e48f406e41b18ac2154c310838b0282222443284c71e8a06c47a384171e6d0e3e4bd86470ad215842a9856506f20e64218883e86f3108c215883c836323d447185f1117905062b08553176a050438587090a6e14d40d8861b173e210c61c8c3b1fd906c60d881410e162ed42668bb7108d06c619d8bb5028214d429b87090e1615842a98c71015618640ee8ae1063206c41ba41dd864a31aa0d8c14106e21c2c38485610aa62ed429b853518e202ac30c886507160e240d88c69202e439c570879b17ce0f6a0d8cbb5099a2ed40a08019003e14d41b8870b0e1215842a9853718e202ac30c833b0ab6008c00885650d5a04e40d888d105e641940df924905a106c62ad85650d5a2e920a0c55b0716008c00c8565071e050426e81b106760dec1ad86af026e12c40ee41b18282143428485530aca1a3c432838b0a1615840088389003e188405a866110863e746998fb91f1e3eec20b83f311ca23d20a0c53f0a560de44688023105a00640a0855b0aca1ab492a81b086f32ed441683f7067a0d6c1bc82f3099e5172416c82d10ed220e432838b1f7a105c7cf482d8a7e14ac4168bb511062f145ed8c511056061c4274c5190ca0e2c6a58c4f88363aaa441c53f0a56219441685610aa6008c00c8011003e0374937923d0cc20df4310832b06720b4c08d8c51112a21f4441869f24592f6e01180190272219420c841717b635025e2c86501fa2b161ea86628ba31744432838b158a317a416c5610aa6008c00c853f0a5604e4416861903ba210c5ed8e5283bb156c2b286ad067649bc1bd835b03b920b64478bb50ac2154c1c68389173e101c30d80ab105a10b443b4a558156101a0eec8d1036300642ad81dd003e0374432838b1f7a3e7c72c8d8d03623c6247dd0052119227644e812d0d3e396244fc5050882045433f4865978a227c44488fb0a1629545cf85dd0caa31142b0855b0046004429f86450a5648f419c811b18a222544418c4f10c931462a985650d22314247dc87118e623ec52a889f11122f143858bb5099e154c2b283890d1e53547dd83f11f2131ce47d8a55113e22245e2870b0ac2156c2a9862124de191247dca55113e22245e2870b0ac2156c19e88fa978b2ef45e24c71803200147f68313064a08241114bc59d12227c4448a550e0a2f12636ceff03c63c8260fc3f31a55076e19d81da91d7004400f80b4913f538c4758625098e227c1ac8c4d20fd227e4508423113d2fae0c792fc91ff0ce460f48fba47a1912475c38d071223ac202879710fa538c27d8625098241fc1ac884e91d7295430785dd188a189444a885d109e140419b88d3a8aa3f72460c3f307e2343a45dc89f25ee234a453c34b2741210e45d88ff118217ac475482d905a156c01180190aca1ab442181390d3e04b45f58e5917da2b843864847914e211c47d8187160d234635088d098d7082411241db9752076c8d84c6984120c94189822498cf05746cb4c658662422a630d43b1fa24c7247ec12d11f923b609688ec98b742241b44bbf89f62efc6264c57a4961f4262ac11529f5314e415842b10ed31461c4838f08ff143c23f4c4f98fa21f246ac8d511a5313627f8870900f201c36a4c47823611fa379c3430c1a1bca622c513177d30ce2888c278e0e183496e4c238c1a44b2610c7070df530761a68c1c983f0bcc7714bfd86722ff21f7c69f07dd300e33c8c02983b0cb4a13942898370b9c97a4c0386623fc25fec25b05e60a52163c25b05e60d6c1634be586ae41fa5edc883025a213a5eccb19111d2f5e9db8e7090cb0ce44324bcd8fa23f5492c4bc986b650aa46ac42311a92efe1c6838925dd2ed65da85410e0a2efc5e2c8f711292efe5da85410e162ef6427818910d92eee17687da915323dc47a88a911fa1a7c762841b20f92ee60c48c18976f21dc216882a976b4c5c474c5530ab6173a45fc52b094d22ee45d88e90be222fa45dc5e70bd222ea5d8c7531c0123be4778f36975f14ac2544b9186a22e425d6cf3b1da6083468a4bab867643925d4c35d216d235e286852b0a71228e46b818911452e9ea718888873f00e41cf4ba5911e22542b0855310e218642f38f5a971b144c44a4b7b896613ec299851910ed2c66214887691ef23dc58c850b10e2223c212887696331b745bd8b8d0aa6159458c8ae1099e1a3ca6a8c04963323dc29d852b16312e362a085530aca133c5d248f78dba154c2b28b8d11ee14245d2d4d5259923de5c6854107163abc5fa86dd16f6156c2a9802300320e342b2838f09f214ac26786ad0d1e04e47658ec91c16123433c88f69743105c9284b8d8dba2dec5fa8b8c973f142c9844b8d95c20e2c1c48b8d07ae195c7414b8d87164cdc73d4b7b89da154c2b2869329aa1a3c601419d833a067c38e4b799f92493a58cc55b0aa60e242e791aa95c314dc29a8fec95bb0ce41bd4acb869a0da2561c3f51d3d239633c88e492f725ec471842f11e525ee211842911d1105620b8414926f00ec9a148ef9e92123471148c585664672457c5d30bae) (ReplayFast.packedGroup 6 0x2cd61a688b2965304b473a41cb85724aca016c02d03c2015c7e681ca843b085c10e8328963b10dc85e90948f2700bc02b879296330234021801095df16dc81985d30245117e17e8e768823160422f841095db174c2dc856a95d313f429947e18a1614fa0e4c5b70f22190c85381c90abe1f82570c04725d20ebc2c886f895a3175404883e8802300447eb4aa9802253924bdc011263d23f6008937691ef00449a748f58022515a479c0112699016e008805a91db00449ad47f980221fe2397c0110e5d00c600880308557004415548eb80224aaa474c011223d238e008930691b7004498748d580224c52468c0112609233e0089294918f004486948bd80224312340c0110d01048e00881228ad700442b540258022009245dd077053d22a64548d8308323e5a454c417083635f2451c0e724050e66280851b0731177e36d85de883f2fe4600841f178119fe282867e914337e416581d4913b08245f84899a00a30a244ac89511322ba42f38aec913317c42f48b34912b2cdc57785eb168d223e177922c85af0b5c9f548898b06220a20ac415185d220e32c861a90fb0e344df487784123032438c6d90dae1644a8b4415982e30ec61f8415185521b61048c17181a07845ce486590ca18cc3138b2890cb2c743148b86909f16c4356483fa0d63f4497e483d80220d7c0fd825b1fd24dc40bd882f15a20094a34941890570c741878290901b013461e91e9230d1ece00880a329151e9e3d38dfd197e05146d247a7972e325c0a18ca88e6f0ba41778aa88ba320344cd45658022163c018429b80221cbc002400d801a0a6a2b0c56107ea0fc469045619a4e0fcc7c2455ba8f628321c6c18b12fd0e2e9278fcb211d0e26169921c863f123475241418d3e49aa00fc25b2435006633c85050f65004618f814111120064008838d0712007c43b842d084e21c43b78b9f015e183c4474141898e050443694e3063e0bbc1c58435111d0e2e35e889507161f642a9c78d06d90e2e5df8c12863f0064415420b8a0231920e9c32d283505fe20d907e80470d5c319907e803305fc00c8023176a0f54432866310ca2ed42668705117a2b840e985d110ed074e3828bb50a6a14dc1ea88650ac2154c1c6838901ea197c638876f0c4105fe00c8023176a0f5443281410716228c0bf870f0dae2b842a28bff17f62f1c32688f282ff228c0118bb5099a2282011c14100461c4c00c88890282008c3888c45174e05fc1ea84b321d6311462688650022007c32f85dd0dde18340708fed016a145407d853301721f3c7e7932f109d05fe1c5838907ae1964432838b0712131c75a8e9d1d4a3acc20b83f111c5008e44494e311310066011888929c605fc34c81410046222444e80df0ab60e2c00c80110aca0e2400f86ad107a1abc241831f03a643ac3898711188a0f6425984cb01fe03f4a4b80b901ba02d445d883f1fd205cc1f88bf683a721941c583891d8e3a8c7578ccf0b4a00bc02c820b0f461cd4178808482ff008c44e838b071220f40bf8ea31d5e333c43e802f00b2219476380df0c8e105c39b8e6b0f4e07ac68883f11cda0464760417f913a008c0e9883d063e0504444838b00320e2400f87130e2231141ed83d90a36196425980fd27ea02e4a4b853301ba1f3c8f78fcf024a05fc427483d8282037c432838b07123a2c7468cbf1d363a5401780590e26191c1ed8659082e3a4c1f887a6863f050417782e9118d074e74381410046222444e855b071600641c483db11d2454c0e98711188a0504432838b11aa0bbc74693371d29074e41e81d3119d008e44e81410ab6008c00c80110aca2ed426784cd11061b5c09c86ad11522b8418f8319023a2ef446d48a991062274286853f09da156c2b28bb5099a1ab4011801902721b5c1c5838907b6133c008811d114623ac37a945d11522344166825b23660a42475c55b0aca1ab4186830b11b70b2c46888a9999a3a640ae8db091070e2c1c483db176a133445488db1105228e0a08bbc910705042ad85650d5a2284441869f1145239627184eb0a7d236e5da81410022007c45e8ae106261c3c32c80ff03ba2e7c05a48bd8282008c00c8139177a23dc42788fd17b922a60a088f5266623da44ec14107160e2417e82fb10fa0f6c1ec889d0cb203fc07e88bd099a1c142ad85650d5a21940a08bbd115122f60a080190022007c3888c45016a03740fd835f151d22761c4838b07b2050444e84cd1112236c44c489d913a228601180190272382c41e88ed114122760118019027205042ad856511461ab444e88bd0312228245ec69f11052266432838b1d8e4cdc757487d8ab6154c1c583890b9e0f6a42ec5c71f6515a62468e7a828305042b4482d86b620b2423c2f320d9210e28d90ce907f41f444c41f99aea07e47b141b186ba405a0a0c1b10282314c44441b1828206c4640838d071202ac81d482d85e647d23fecf2329da337a3cbc69f1f4d1d2e3fe8c6d03be1d2a0d8c1b110b915a60a08bd9111106c60a0888929c606c40a08889071a0e243cb84070812424c27d85130bba146c43e84c10ad214ca3cbd3f9105a223c1c5838910ee1e5c1ec80f5107d1e5e0a08889036221dc3cb883f90ca314420b84191aa51e5e1c5838d071203d41ed883d0cb24c243cb8b8d16f621f43e88337271d20f6432838b1d5e105c763482d8282)) (q (ReplayFast.packedGroup 6 0x3d9a74ec3571fc1362e0d281a122ee0072685c4191b1508d606481f7046923064608d0a958723045614e998d3e3bf2746c2ed180539d634f8e869ce3206c4078fc9255139ae0d181a1185511f661e804908f9396e8bc94ca9ca7144c37c4e098cc6174c3324df9899a445a6d8c69f24f612fc91f4d97836a23f2161c2c3057e0ca2631c3f320ae44ac6314d8d8b760904882466d84fa19b2140c2890501350602292049a571bac3904d2784c24b7a690c55f0c393456895829e8fdf0fc43f7864b23b5343e14582f899d716548fd4ccd8a0219ec401902299730a248f84c8785720ab40874b9f82f2233c41748bda6ce1022149c0fb06be411c0fd9311048a073c5cf88bd119e05e4194833b01560a4c3128c83135a267c4d0899b13460d342838525249a1c02642c97d0312267a45ec35f03f6091482386d90db631a445e860920192e7e1af830d04c2098c4678b9e99070d7c0fd8245039e1b5c1a18c83119e05e4a0b4c8386861b5c1af81fb105e41bc5cf4293867e0a4a640cdd7028a33aa63fc52129a10876104821c98fb01a49b74c7b8ca6514263cc03d219131de19d91ce908f0d6c42346878a261a1a0d9c581036531d62c2910098e714a4a7448ed862e23b2568c3fd15a131c630191fc97c308245f04c6d80764b2a635c35f28a508ce1a7823298cb0c54a5d4c6183224bda109c33304252c7e1048b1e98bf540c8c54351841248e2153c351054d23b619288ec98b70d6c4704c5384c619ca628d21d0f05313621589a2988f14044d64c2d889a11e246ccc5b0a6521161a1861724b520ee422883b032a236242fc00f0042217c91e835d03ba30b261cc343187121e6055938690d321e44344c458dae512a621c50728592ffe5ff931c8ac7158c2aa81a50342088c2bf94b098833a841f88ebe8f2716043c94c3f8b9e30be0d18c2f1e22078c7aa484b909621a2424c849003930e630694b098470d0c6114c2d86ba212260bc28b05ed2f3e1af82d086df0dbc5e74c0d8ca23f720d3d4b12092069a45dc33f052122466218328910b4a843c1487f883222ea43cc89106620bbc43c87db10fd21e64429119069a0bbc43c884b8312212a600c18926c12216448836323a2218c4424bff8f063f3c7e4889a97f740bc9574bc3899a15025adc72d0a1248ca47ccbc71a1e23e468348458326065c42248c98a3a424245bc50116b522ae263930291374cbc9ef8fdc912f3f54970488b8a3a131c441c5010a6521e643c8ff31121219e2618ae890c7131c35e401d8ace00741ad855d0d5e218c1ae8017004204dc43386a103463c3c71581c50256226a433c8970d4204ac7154863803a0d6c43348598346068477094f51e5521563298eda906b1404a6e44f19ac235cc1518d38882b18cc06492c0803b13c4429801d0aba15542e786d70ac6068c0d08c0d10da312c1e983cd0cae220c20a44f1803a214c0d3c1a3034230dc60681e3182d00760d1800f034a005c0d3801d106a0cf419480e1000a2fec2ee80b5186a1bdc46588c901ea091400b800501ea03842ee84f729220f4442a84c709e22f0a42ac1a30342215442948358aaa159c616883517fe2164455833906e61a44600888b07a60f5461f8c3910c5222e2ee8665116e222a61fc3d307aa11f2455c835185a177400781a5002e069c00e832909ca13dc00280b5080a30fc2aa85670d22177427b8017000a1394007801d016a10146208c01034606841e988ab07a22fcc42a815b17a930fe2aa800f0042159c0d381a1074204749de4c01801e008408d4bff90b20dd419c81a30ace0684429874b21e2218c0d481a105ce2ffc77448cb8aba15542e74835906a232c19c8c010aaa159c3488f649803068c0d08b5f1155232e1bd8835985a06940d38835065223260d081a3216a214a41acc0106e60ce42ee81a30ace0684429874b21e206840d18c3b001e007441a80ff016a30fc46488ca987f003c010850f074210142778c46919319ec4644c2d81c230b47fe4c3b9dba3c340f08ce2985b159c2aa83390d2221644298c2d17fe06840d48edc98730684429887903523bb2617c1a11dc130b619c886298573b3c66a81e11dfd3006007801d01be02bc6454bff8cf622425fdc00f002e00740578004909306940d3833b296252ac1944835909219ec41a4bf982b2324209fc13f02b605940b38c96827f04fc6758159193104fe09f81571bad2fde5fb8bf90296055c6cb4bf997ee32640a18cac97ef056c0b2814f19212fc60b1814b1c612f9e3c1852b18592f76927836f10212f6e28592689797396c65c8e7303c2399245bc8910bd221620c0c523025a060238ec71d179522ae455867b116d2f669af836c978f3a0447cc20d1cb9232e465867d11f1232633c88c892db068c73781a11cba003c00b81e1011632f249fc5b3231124f6350895e927325b449c893d0bce24fa5e2c24b00620912492c43508562a12155c927084624920eec209064a077411186550ff10a4e12d883d0db208240ee82ab052502c6009800901612f0612d92ac977f3a6474786bf1d212ef61a5936326e52ede10191f6976b04b425e873e974f145c5744ba586624a341b547238a3613f43919258973f07ec82382451ff615941114b8d817e063499f483f831a20fa0c0c189069605b60b6818096f70bbc1988b478312318259bc3410de9) (q (ReplayFast.packedGroup 6 0xdb4513878920e21d7480b85c503e530fe2928ff897f72bbc1988bfb131d30e65b78a14985f1b648374be3931e499450a48b795de2e7c489834d03f6064c198836b17e62fd43c1878517c63f5428388b7131e3fa45fdc2d713e12f8e53e82d7286e0d7c5a64b9f95de2744489819320d61e0c7e48b87a49e285238fd24f170d0c16182871e8f870c143e1454b860a152a3e2c3050f891c5e1828716800f0c140034719860a1c625aac6a116a92bbe57789fe963346a409c4afd8e762bf2157c35d067607ec15791b095df1f7458c870b12262bbc4c78187142a149c1ac873b0e821d1c7ea88250e02189433085dd0c1e26f419b86e301d619ec4f888ff13c12bbe4898aef14152c665138913085a2852577c42714292bb60a98e0a95530f5c2de91aa8fbb1f74512496d85d233323eec91308562852373c305066e1f3c3e88fc91faa3f7461494dd0dce199c2d185770bca1f72473c4c717c522de81189e0912748743e7488d898e14041c247298b8e4b441738728910f159c471488381722ea2440cfff21210afe2688eb8827b0afc084813c90f70bf41664875869a0cbc7e0924e90df491c8178866827b01cc09e486b9f9e11f63c187cf101e0da444186c9116d06e60dc922908f921362b193fa90731c24937401f86b60bcc00f4837867a15aa372c5cd0cc919be17993e689a7113c9aa44918d761b921c3c4a90cde12b2182c837098e0c121c2cc570a650e0e153877311cd0c1624888870706140444984fd10f613fc4378305110221d4214855511190e0e24888870a360e1c1c2884d02ea062c7344305906e20e44358383060a134c3de882112d925ee2808bfb204523d634f88f492db13fc280886f11261bdc446869f200621d241bc491110d20660e282a888cb0454232430590320c1441b48f585d21b3a473c821185120661c38383070a148440c48dd8e121f5a46dcfdd08364cba232c67d08c922d638286fa90b71a2c7fb453d8a1a1c1429e4841899a37e487f854090730d3441bc38707061a7c93d8521275520ce385942a89231244426449982fa1082248c49112f61c2424c886a90633efc0d0449990ea1244294850d07060e1446e86271fb6208441187bd0e4e1084418817d1bf222041c383830d3e1262418c38511ba189c1c185291fb6208c39384210192209c3c688b50922143436b896d114e37e429d84ed10b620cc418884128664ee441b8fe91071216e248850d1bf223747ed88270f1a229c46d896d104a1d1c1ac88e721b2216a46ec49112f61c1444648b5892225ec382870906b221d421688dd031a49947e78783229222d2473c93511cd236e4b6854109221c1443a8425111912464bd88930a522bb4385896d02ea223424888810a562aa440f88db0a0e4a644374491870612fc47a849095db21ac576850515de21ea576c18902ea0e1c1c287af0f062bb2577c3310a1206246fc936111012bb617787bb86624c72248c175070e0e1429184bf0efa1eec2484ac38a0e179c5d24aa99fb621d24bdc96d0a8123d647a84d290331df440c496d899a22042598523092223d63de8821253512461c38383025a124240cc7bb1031119e04182e502e1119623284d508cd0a8e15180c1017a2a12151cb21017e295a016c2a3005923ae10a835091d34e4c673471d869a07dc197871c91c707ec1868261044a3fec022802491b70e141c3877c89a7135426988198d3e123a2ffc5ff034119fe26192590cfe206426b878110cd235628686f891832b0c46048d18a02493494f48cf869a0cc435e850106d21b0c36492432989232e307902890d3339c0f28f1090bf12242428e2e849f0c5412748599d56121475a48539c5e38dc2428e30801f003c641484b801e2e7a424c00f163120f60078aec9077003c57747ef801e20f23d9c00f0f65004600780108f97003c5544681801e25ea2b5c00f11e9159e00788ea8ac7003c474455d801e238a2aac00f11b5104600788d4850b003c46841a7801e233a0d2c00f0f95068e00786808247003c09141a1801e15aa012c00f0049017e0c594a0809b08740de402180be450a00ed1590de9005e0268cb8801f068400b800f0346214c0108285003a06940458aa3119625b441d87050ace0a120d2c4110042157482481a10ac61554465865701be39740d28e811d060f4c1e68e79034e39ea2b3c01d10d1158e142801d00421044465870510d110464298285003a06840d184108aab0a1400e91d08823212c852428590a60bc4007801710a639ac04580df034606843a5855d0aaa0f341e980210b9e195c32c8ecf1e463c9478d8dd5034f105c3f7401d8042214c2ae801d0676069c0108371109107e694b84ef27b5069642981a30342397473781e11979008601088530aba155461f402190a6069461c801d001e008442c841105fa1bec08e41a5834a007419d94b11b16214c0d1800f002e06846178b5f0116158c07a885f0ca607e20d2c853034606940d084110ace3a7c17e82fb050a31246258c2f16be43f413d83d5079a0ad425645678822214c2ae81a30ace068474f82fd051630bc5af8f650d5a3d9c1ea86bb1e953a7e42c88529bab214c0d181a11da63c0c0ef8f1c8823375442981a303422d7c42c8c2f1e223b8400b802107a60f541e68f351e963d0420880630b5a1e448538ef1077244c4716848322d2) (ReplayFast.packedGroup 6 0x7ec19d880b065218ec32a8c68a0bb439c0ed9406a097183c874503b81c2038c443c5dd2681098e13181d1110d409e33e8a8a9fdb0d4411146ed85621bb2079c0d901e531362c193ec870f0eec2d884ac81e7008c626949b06764354a03842b086a406c218809900f603cc813837506b60d14307870726de4e5c0358fed0cae0f542e683d30b9631c4817838703413fb683886252076132c7f6503b898e39f2813c60f007640541b890c9204e195c1ea85cd07a6172c63881a1089e40bc1e684a8a05f13748935027a14a2fcc83888eb21c206fa079cb1701e629ea80dc2a31a914056034808aa00b51ac8af83de9fff0f7c1ec8587215d3ff617c83749fe3154480a4b0ba6062c2a7f6d47d1fc3131c83f4fd7889e1aba7e6c041007a11e27e5c06700d649b27e1c44f1f85349e0998d269f871aa46294fc1895a113c8044f059daa3c140f18f429cd702f47354fbda82608a2739cf111eaa078c7704e658db2180c6344ab987ae3ef41ef41e7957239940f393b09ccb39940ef8e729f7b0104a694fbb83f60cec93a90289f3b44546498cbf02c2330a78cc42b086a28623f9c54d0fe53ab666d8155194d39ae05f8b229c1305e482e4b75a446089a5b1c6631c1219125a4c0c114fd258e26f8ebf24ae129a4acc2290b1e088a376d37503411ba680d86e88047008c1cfd49b1d11008e5a4852d00463e74376402380460e7c5a4949b0a5a258c29789650dda13045b189230a361c4443393030a261f3c4ac845924392d8e1cf896312ca130429690eb00461bb42978b49067e526c38893031baa18344ac93411fd1258e0118b490a5a1bb48a389630e223fdc341856318e206842e5907092c70e7c5b1402396921bb45ba839f293639ac2978945295a008c4b14e6b873e526c263842b16ca2c3c27e851b0a661f3c7e78beb14e12fee0648962949f293c78c8a70949f02fc0608a4e88770f5c02083de873f39ac5fd87d7169210eca4d8c09180e3fa41cf852f1d593ee62e5866284570cfc1154e6b88760e7c5a4833f293614b437684db0e2239ac28984590fde131c29794949cd70cfc6ea860d0a5e526c9a08fe9098e52523f8c2851cd51eb626f91b8887710ec259839f0a5e526c2a9c51b0a8f14cc3ec82ef0aa510ee5fd839f1f723eec29687112936131c36e820707d6191c3078eb30a8e1fc43d6852f069a10ec83f863312093eee3768fb9a936131c75c4faba23602da7ced4b30e212dd6a598b7497f70e7c5fd890e9d4716f42d883de873f3e741cf949b169214b4a59937e87571a341d54b758a5a1c421cfcf9d16922dd442d83eb0892115c5a482692936081c296871527a20e84751839f09964f6c1478e6c96a74a7c5a94f9d88563e743ec878d293645244d14fa78a261a027ced49b29fe284a5a4cb4912162d24a4d890f0a323e74196852f098e0b8c7cfc34d11b13e764838b499f0a526c21584350862277450c8a0728661e145a48fd514264b842aa8a1a9693130427e8b489f23428437c4f85885627ea7a4c50114093cde27e89fc9e3302f45874eff9aea039c6734eed865a276a771c67d120d3a860bc93a497a70bdc595938492d72f4c488496992d210a4211896a92d325cc217896883af0f7c1ec8587075d01e603c8ea103ae15341d74ecb8452089c02488c69d9302f405f8b1a96570bbc16f8b2a9d8b04d4099802496e70bdc74d4b2b85d22caa599cb73166619e45974ab185be2ac2760c92f129e0e2c4ba4ebf89be47b2756c4c70a3614cc3ec878d2606256446789608c2b096c16846038c2a180c0d049778a0213f44bb43dd9a7a4d9c1ee4ab5a9924c0c55a4ea180f248bc1ed44638cf2118a5bac435085610c45ba467f822a19fa74fd36723e211da1d5c3ab215539ae22786729cd3006c22892249c17184c34a4dd58c1a3fea6c5c2611889348617084c311b12d8e215843116c5344648b890d084a243a119c6a10465333621489269907159c6344c578cf2312e16f92609893062c48e4bfb884624325e4cc3903e6095419e8bfb0c1a1bcc5e48c491ff6473c8038c229893244c4c789d129324db25fdcbfb122530e60f982550e12244c512870717f710d45134be38aa234825e7c8c5185e158c12340f397d602f407947dd807a54b2202d21b0f9d09564898255032627fa1b6c5630cc109560f987dd04aa0db428692630c161c1448985410a7e13a49488405299e0f4486b940686db1f7448981f304aa498c1b680b30e0a34425d9c25b174b07445e74b9f85fa486a12aca2704aa27fa5c3c3a1099e0f621b7c67d0da909561b78c3882ef05dc12a871c857f131c15f4b49a112304a57ec4c71a992bce059836d1a212bbe13082d0835b10a450a41ab835606b431a4a478cfa045487c48b78d422d223fac6a116b91f0e5c389d08f131a8455b475d8162435a39dc67b0cf22cf2333d00524b118d6003854a8bdb1a8457945e38b8e0b9c36a404f874a013a1b6ca0b013a26f20f9c1f314510dae294818d06962b0c2838331174a2ecc1b585ed0bc61e0c7e78fc90e764a9c7ee85a30cce0db20f9c1f315de244c0c9834d0c6a4e843c18fcf17c518d60c9875d0f063f3c31a475d8326425a31acafd148d0db631a87f50f8507ce4898aef173e22dc5fd819303e618941988a150a4a3fe417589a683e70d7c1988193142a269c04182eb1f86)))) (q (q (ReplayFast.packedGroup 6 0x131c00340c58d32108c41b40078b461ed43b5835902ea25741f180c50c561df4334839506660c240cf8007060a152c223839308c90e5642b8395137525764dc895d142542e62118a1aa16f14741ae81fb286e42da52dd29f14b542de27f88e6a16301e48588c55098e13fc28d93030a661f447ea908d25c226cc90f89b0a16331541ae81fb098e42c43e78423286e262a858c4ff182542aea1b92789e974c2c5e7c0fb01fa00ec05a495983f64184417895904122f3a1a7c34f25ad01e67a580791893062c4c44195832a3122750cea1004942560c58980a1171c1c19e86f30c1a08a48038224a1130dcc1944f4b80f231560c58b6a8d2b1a544074b3b8bd648aa55ac4c318a90b6e16d881893970c5c4704977921a10ac50348f18852283a41dc629098e132c75a407980f2272c03c8a070716262203cc0790846273203cc07912ee108c50d84c7084613fc28d85330fa23f543e78fc9253e4b8441d8985243e260a41dd3250d32523c092883793da20b44ee469d813a25fa34acfc9249e262a2fcc335130510be65e8da3028a37ea03cc4310846243c4bb8423085e1c1c19e80790a22132c81985f9106e0eec2e586630c4a20ec25681250c6e262a03cc97709fe108c21787070d2a0cf426389cd06ae4c9483f86990c4a198c33085cb0bba17e42ae80e1089e3d2c1ea869d00f20d6c6179293019a03e203cc4c7156a01e417c88688d3b0a149aa46958e0e0cf46198c270de6183426384e50cc21994312849d0b96173483f86450d2a0d1413f9374885f10bc21184ff12ee2c844788a8501d6131c28d835726421cfc06380c316b24c94299907f024a049c34c869d0d361f44316882d0f6a2cec1ca8b83099639f283ec0b321a93e763138a508f2707843c9404d8b1e01325d3c13f1f3912d625a8ba688cb1314232489f8972227a445c18b111541b60cb94329bab06349bd4bc986863752559c023179101960328ab29fdb46c40fd835d105e0cec7f641dd8636077281dcc6924a52ed60c58bb4977b06345de47ef867e1fba7f5c0a701fd3e8e2808fa29d830bbc0648bd896d7108c4c546358c6a3bb24bbc977032e3b045b58fbb92ee0d34a428fbb0a363bb27ddc33114213e8e1988eed898e422a760c977032e2dac50389770852283c1a68519139618cc43a82ef1fc226dc7fc949d29663bb25b5c977032e25dc27f8ae7898e154a53ac42f084628624bbc9f9084627ea4b4ca03085227ea31ac32f15cd0e562328395072618d24aec33305d219f408a84650d9e1b5413b817125a200e41c9859d0fd9256e28c8a50928f0d249d0439f834e03ea155c9730c52251a079c62916d5008e011839f01e649ba131c1fb04c503ce01189690e0e0e7c0fd833b01e6232c30780ad044a0aac8d8921f197241f2155d49b00460e7c4b480f303f6183c634835d23620be45f9925281e7008c1cf80f3293614b4443895b12ba19bc1ae8dbf05564e6c0e790d71f75257683291b092b703cc0118969073e221c1ae81fb0676526c4ad897727ce451c98d83510ac6418411281b10cb201bc8bc8ab314e9256e38390e70c4a520c263907f12b60d4c211895c92d3008c1cf80f30a5a3b049f3903b12d13b061cf81fb01e614b4386944312d125de011906d073d221e0708887105d25864ba867f12a12506482838b121d247e7f58644873f008c84a839f186603cca4d891f243e131c84489610a024c94a5c86a10716257248fc023212a0e7c61980f32936146c4bb84c70a661f447ea891f12820e2c4ba92e112a125de2808ec09283253c9708940923f247c970892e92c324bc0758960873f3e8c0119095067650ac1be8317215625dc306839f045125de07980231f4650ac1ad949b12ed42ae7d19095004650ac18b833b28823e8c0798f658c46254c7b24fa381e6008c84a870729363e8c90f8977898e25dc28d85330f9e3f248449325249e1a844ae4fa381e642540118707293616aa795c3ff1f4516ae31185aa90d321a47954079a2be4b6495981d5001201cc03c509983de3b8284bc041075d425626380f3293614bc28d853320ee1f3c7e78fc9108642527e5cfcb1f9a022a84ac973129a423c4964be58c522f92844c91d01d6250a83ec0f329364f442d5c96b023e16aa83dcfeb0c7d41de4a68429128d16ae4a98dae805b16ac0164e6583f6074473288c4a0df16d41ed46ed874a0f6a1cfc60d0de6401c7e240f381e60e7a355c6a90d561bb27ebcfd7095941761c385ce918f231c111504b9ab235ac0f18d609fd707fc9ae4c7d86b630ba53ac3db07be132c53a484d9fd635d2131c1cf04c60a6c19440f3804603cc0fd833b293614b4426904b2052089482e921f282a4d9ca018c7ca0bb213401180f30a5a412c0fd833b044a0d74a4d91b120da2fcc1a84c7d975231f4a03503ba09640a40fd835d27f602b419d82250e1a403454781be909b008c079835d03f60cec296903b109a46c490f905d20ca36fc85d81dd1f762f3c9fd86090cae08949b39402a0cb439c5d482ad20c94176426802301e6487c81d949b0a5a1c3436b905d1b7e436c7dd484d804603cc81d835d03f60ceca4d852d236241bc83683512636451c4269060a0df46c481d835d03f60cec38686d720ba36fc17c8351271141b617c91b08ddf1bbc3009224a0cb0d740fd8c4520ca18e4386506586ba) (ReplayFast.packedGroup 6 0xeb6204840b075a0f9c0124b77865208e41684b6b8c223e9a5a8d16f05a12cd61c58b388ea31d44842813095ff1a7c92093b495ef0c5418e825f17892bc66288368958b1e0c7e4924f142d2ad61c58afe951f285c171836586ca423a53dca7b14191bf60d48eda846726a44e989f30c5208cc37e4a7b9456109450b4a75a60241ca532c7a525491dfe290869f256240b4923450387c618cc281869f08821dfc381448b89161082531c50d0e1214fa52dc35711f5234e28388d293d7023406e44638882118a47dc8fb24f526764ce880e8ecb07dc2948764933b147c97647658c66032474e423390461d94410877304651d7644381fb06ba0cec4ac8c7d0eba4fec6358639190525ee284847a8abb1a0c2ae4977a84e4e824b6d1f3254d257612d829892431c2492a474f9d0e3fd475b86bf1d75113e25484ad089e40243a748e78686239a309c3430c26161437c48f185fa1fc417d48e7a7ea3e4246fc1fb06be362a3bad13f07c1076e0ed90e6869f0b6c3ba834e919f04bc0968a64919b171c4d04547898e151a353c4bd0a360d4c35384b109aa22ca442c5110d164d4a3e2c13b221d12c6612812f0961124625e84908f87131c1c243938f860e4c6248b0713111f0e003839314151e2e02194da86cb3f44197834906c91e16097812d14c50dde18783768f030bcc70a46e7825e04b449042bf8a5a0afa334c9e1022a287226dc2010fe1096612c87c487270e4c0cb84ff000e136c0cb8669032e45244d344598dae3fa43f784e508b119a627f878b0f0219a22adc42913b9136e25e869f166912c635392a287270e4c53a44918d3e25b21c9cc550725071615481c529c110c604380f887270e4c27f8007086213fc21184bd072a4c0c4c2866f280a260c4bd899488fb1ac473a442388462852218c9ff130e0e561ac8bb4872713fc00384c70a3614cc3e78fc907262c1c9da89808727146c29987cf1f921f0a1c7c69f26490d1e1aa8bb485b30cc41a6851b0d7a233c23e87851f923f5424894c480f322141a3400780f2001c4bb40798dce14b41c980070ab61c4c4c484b100f22f4c37d949d072901e625886e7072614b43898079000e156c26d88cd08621e0c3e7838f293a27e437d82d8886301e4373852d000e156c26d83930e2612c4466835f06b2146c7e78183017210c41008bce919b0d7c0fd843089631b9c29680070ab63eea1c7c51d071d0e56263930313d50e4e1c986470a5a01e400386e70ab608bc4c488cd072a0a143c189f9114e26da1cac989290a237a1c9c52d00f2001c373855b07260e544664393a90a146c29680070dce156c1c786e700f214b43888c0709b60c247f484b107251b9e373800711e2281a373c6e7000e312244bc8970fa105fe1ac817f26412336003898901d627aa373ce890e0e01e4323800712ba52144ce88e7119a1b9c0758b508dcf0d6411784c701d63f8444586e7264123360758af08dcf233420d86e6933b22ac53248e783f6521428d835d286e239a4aec9890e0e52144ae8647045e237e1ac84c71fc24c8420d88de92bb146c4ae88e691bf2ddc53d88df15ee1404373888a92bb41544c44893834e2f2242bc51b069a3bb241bc8a520911fc61af90ca8863301c8bd8308800f001c2118431121d1eee31c8fb88cd3131c609460d819e034401242638412098a142c285243915ae1988994896314743e787d91f9e1e3484889e913ee1eec175899c85b30d2c0e988a71361001e003947905b214b42fa439385f6215a16cc00705b212c416c8393000e51e426380eb13d20bbc2b542d98cd20e4c03c852d000e51e43f888570e222f2430680a71126451ca5982d9075e20da449c00728f20e4c3f884ff0a360e3c3e787d91f921e3452d906d130d215e16c8e9a8fe301e40039479072619a43f88bc9014e183428e84ff10ae451ca5983af106e0e3c3e78c1505de27a241bc8371d25215e03c8c230c1a2cac7499367106f0fc474547f180f214b43888e9b106e1fc43e748378a3a13fc1c747f183f63f3c7e4943727ee226c0aa8151047e3ae45628cce8cd30e4c00382fa8ad7147427f805f0a661f643c689e915960cbc4d9439387262daa258c4b109a70bbc4c344b1a8f2131c28d84ff0a661f643c68987069a0da4223c32f12fd0e4e03c800707261474a3c84ff11260e3a1c9c393000e51e426380790a3a13fc29987cf050b0bf47e48fcf06be50dc9fb8c291136080c0928699046e074414284d30aba1a0426f84dd1d7e523425843958dae0d7c0fd83431792003c05380a101a200947048d26872701e4003947907260d7c263852d0e22147427f85330f9e3f3c7e494371136080c11c86610cc6173431043938a5a1c446038c091fd20c2617e8e9b060f0bc439b419fa60629a2094c18b0a3a2ad2003c00714e903164fa842913d9009e9b88a8f0bba184c07083072636069c0688bc4800f42c403c80070316009a003c0792162001c013d4051329001e28e90b109fe0e3c03c851d06ba1f3c7e78fc9286e424444d8c29063a0c3c10182390d32001c4fb8707239e0be433186610b961fc42ae400780f20d743e794371f923f3c44d820304020c3c0fa90b701be487417981d1039e1f3c7e793f7024e04a40928fc918523f74997851d21221f4c392873d0fa21e0432384ff090642e4383856b023e349c0128027018a)) (q (ReplayFast.packedGroup 6 0x10a41aa851d0de513fe450819512d2229c26384fe91cf13f451044ff9432239c0648a0f09fe3182473ca19211e03247e78c610f0613f44a38a2110b62702453c007032a131c21488a717a6284a453c4fd17c9082e4c589950a32082a450c99310af10a44c54845924a33344964547865e2ef2202c4fd139d09fe37b8392832b27142a38195212a0e4c37b898110ae275c1ad825b05e6101444541958a8e42540ca852d130209fc38688ff10ad09fe2638393114e216c30b8ff7108a52dc13f83170512228442b48a7914e215c12d82f31109229e263885706b6096c17988a18a3a273c2028ae890af03ac4e341958726272c4c0819510ae222c3e7801f032a215c263850100be250c2158b0a90af1bdc473480791420b1a2a3cb210726272429695130a8e14b4a8988071392094c30593f5135e273c1978856900f14b440395131392151e2a3851d06963e8c4eb454794b2256c2808546900f0e4c2969513114e216c7fb8675100e260428e89cf09fa151a403c4c7162a2c4454d851b15d20bc42e38806914f14b440889c9098e294453d851d15d21f643c688a7135d294652b842914a12c8649d89049063104441848e791ce253a58dc217042a1022586c9d5085227324e5c9cb20ed2c0e2ac93c095eb1d2c854946a958b0b7494340f38c6603ca45bc69f116d210e9278842957f19d49e84ab58d3e289a547c2df2539210e4218a189507277421489e4871f12ec1c74a7b964e10a458d4a6b944210a450948758d623a1c3fac69f0fe9065e0cb8a6b09fa26ec43a8a1294d7065c1a48eed1fc20cbc31989b894bf183ca7e925d0cca07fc89c4a3d8852286a107c32f041d07f60fe9134939710d42158b2090af13f442b493b88562732473c42b164522f621589dc916314044f3489392de21d449d48378856284a408c3410d162c0c37d47d7a55e50943e747a58a323e8a379cfa314351b46055860f117a21e2249c67b0d9e1ffc40087a51faa124a32ec35524ed144695d8aa50cb9084619a821088b701b48348198869f36a46c7815319250b5603a8138850b002c994416d8112021c012400f82da003c22d816d001e1f5c3898253868602ac30b8ffb24ba08ce0fe802781fe03ec04380dc801f094c0b683430dae0b5400781fb27ce0d74013400f801e0b540b68285046628aa16ac991001e544c609400f84a605b4007921f05a9003e36b800f1fd2034442542d5aa260d3c4c842538a221b4453d89e30e0e05b43798c33283e047c16a816d186650c44f986a104a63772368c16d0a220d6c53d870728551a260f18f0a8a2305b434486d10a22297a368c7132a260c22344ca012a22278c4e9834d158a074a288c00f01a2224c42588de88b7185c05582271fee46141bf80fe85af15348069348854f144447342858e0e0df4129c9cb211505b64df82a704a60d040b691bd0cea182c9fa86f7050a28f45b4832f054e05b437b82852a220b5c535845b13210b5e153816d0dee0a1451e951105ad0a16153816d0dee28040b682a70dee5444344832f10220bbc4c8834d054e05b41b487830dee0a144e94689865e0bbc5da40a9815203fa22dc253054e0d040b691bd0d061a243058563176e197c7d385b526ca2ffa1a7c9d30716285a0b6c9bf04a60a9c41b8c210e0e23fca278991141a27cc50f86a102da49541a789d30c6631720b6c4c511fe27cc350812b05be0d6429493f702da1d0c3a4873d0ee61c940b782a9142e26a445881e908b61b4241bc83714011de61ac869f16510b5e1178875065e1de416b8a82906f2044a89825306821b5c4e98abf106e39dc5f988f1040208dc5e74811958a0cbc17788109493033c98543678d723b7a129c25314920d9c57a8aeb10fa2e42129cab5054e2a3c19e870713c60d4c199923d0d42274c0fb825313212ad61b389f2951f0d9c52fd513147a3fba3bccb0d17ba2d5a1b3c2a718b628044df95130ef20bf455f832f069a2bc44c8409981320d9c5e34837a7162ffc4c84779aa261de21d6c7b307591de650089d30ef22cd452f4779951e2ad21b3cc3108110a9e1b38a2a84a7094c0ba8779054d1cae2d8904881ef444485480f68dfb171c1738c148d9b0b9c0d485c718290d9e37e8367067a1cac06f8c4921a2495490f82d3106e26a42e389f30d421b345f18e5322ea45cc641cf5b18a3192c7b04be387d618448f0904922e21e6c2d98f611e1e3cfc31391d88d9b27cc3508f5317c6394c33a86cd0a5250fa5f1c27118a23d3a41bc87d141a26a44f985eb0b8e1a845f1883705423d6a5f1cf4d1ea622945f186ae989331241194c5598aa058c0a68cb098ab33b40a58e3298930d9c90f86fc908f0bcc12d94a50b9e1e6c2d888468dfb1cac37e887c98131ecc07d46fd8e560d9c62489e30a260cf495a89a92042383c62886fc85ab0b546044c498e56312443e436f898a0dba624c72b135228342f585c7189231463138c5d1505312660684251505308e2e38db0956b2ad45244c159e422a94767472b937e26443958c1381d627ca604c2e916591cae1b3921f06ce278c19e872b0a224ad45be89a88e57047ca188da286cf0d9c500430186021caa1a7c9f313a626a4095834e86cf0d9c5154bd38d164f425e4c20320310d9e9c58a17069a402c413878d05de0d9a5dac991168e2892547c9d3151e26424bbc34d12ed) (q (ReplayFast.packedGroup 6 0x30744e8455386be29222a3cfcf1f924cbc7ee841b142514662de918885570aac31986271299136e23e891289ab22f448344bd897a246225dc1a91da911661f794790045111e47685da87df008c134801f08b25014223921f07de136c435813b097613548e1839309ff025c4e344db87de154a26ac51913291166134801f00460ce486882d3243e0fbca708993130a131c94f88210e4a171c35086d2888f526c0114423900653721f7c18b00450e261c489ba841f251c3b0820e875702f47f1438989fa3cdc2a38910857f0d543eb428d87121f3a135c533086a239a12cc501138508ce34e9471148508b62118900845701b49eb41f582f6136a0cfc28d0459017e7868ce303d23d42011c39300be0cfc13482bf03f614b40cf925d0c1e2acc011822b1ff63f14634823304b21c440fa4259a28e07ec1ae93e70cde4dc41a8828904f21ac43fc84f30ce6158a119c1fb0c1e3f1419f91bd10b61164144828f09a21f120fac4d5180e1fc20ced07f11664c84135873e80bf0e4c263819d046607d435e80eb04d20afc4f4835f136a09a402f82be846706740758259033a2c1c0fa819f04d20afc29683ab088e20441f7823309963ae2223c4fd05de14744dd832f1ff2284c20d8bd8875703ac1ac851d264241fc77680b90c4a51d41978bb70c1626cc12481d11f4d0e3e1af81cf0c2909660fa852d04b220445024259833a0d640fa819f04d20afc5028f370c161cfc83f88b3024a189434c8bb713d22ecc7d3419d833a07d435e8986833b07d412c852d102229e41d5819c84b324944c3819d869a146c2238eec80bf140428e85330f9e3f24614869b0fa23f5402f833729ba0e6433b85e5033907d6263921f04d20afc1ae838f09fe147428085330f9e3f246148fdd0fa23f5402f869b13da26cc3158337106a19dc0cecfc91f9e05d41ac943727ee3f7461481f5024e168c0ce82590eed13fe90f838f0a0222ac4c2438fa43e0e3c0cf86f701d627da1c7c19f0dee0eac263930309fd067e1c9819f1d11013e04b816d01f203440278024833f14b44e2819f04d20afc1c780970bea04ec8e189c6812f080406783e70146025a4e3c16d01fa03fc06887b28beb14b42fa819f898e067a4e2d21f0e2509b674388131d69067e2968713243e067c28e826d09fa29aa136c53304da10a498189f4833f146c492819f15d209b4214930314d9067e492819e92b715342a78b6a92873efc31d4935a7a20a2c9ee492da1764efa1c7ce890a5a0e3c1f7921f125a0e3c29685f597a61c321c7c52d071e17d2496c4d518710e3e90f838e889b1134a44489387420f5a431d0592311210e7aa909919cd1eee01f8a348de7339ca048f548d4f022c6db939e8d1b36cc0ae8cce84fb1a3413e805a86db1eec20886e506d91356241847c897b10ac50d43ef90221c421c7c4c70a363c64297853304da10a448b43579fae12a2136c7cf1f922d4c27e86f28467218c11989fe838b07ec19f826c803f007c0ca82bf28f2487c0c5898506ae49ec34f812f05be20843b981c4868f319c65642bf803e0afc583921f0d4e261215fc2bf003e06541c7884306920fbc1a389351f9e1e0c8a48c4687df0e3c4498842871f12f41c98341237a1a2c1c78349125a04b41a384d507dd24b61c78349124a1f5a1c7c38f114f0d5449a8747104a4ed21c7ca7309fa0e3a15fc01f032a0afc4218893068e140451e8a2e91270eac95787d90f1a41ac4ca48439e920d1c4c342bf803e120c2968713057d007e00f884310d7062c4c74843803e06544c7838b14291e965798912857f1bec15f46f3915627b20cbc38b1431007e379818b032a065c37980070f4a1bdc26383550a3a215c28093210a66017c06487cf003e27b23d2c1950f4a131c28083550a3a4c8429980c90f9e3f2400f805f1fbe2d623d2c4c71086032450d800717a6147426087a4908714741aa81830e8e209442148578716286a3d2c5330f9e3f2442146f3832e154e45084c7000e1bdc4ca921f000e146428d8985157e312a28cc51b131a315c4c244ffa43e29ba211c42b1315082e31986291509065e1058423032d08ce16c8a28832f082c0cb8a0a8417001c0cbc197041613fc0ca82330a3206441aa851d14520cc4435908f1429146629682551022094c0c884c10a320e2c379423393fe065ea3c8233041613fc0ca852d032e1c443d285529063032405e89748f4b0cfc52f8ab28aa7154c28e85011d82286a260c4fd0716284a0cbc52d102214742608253032d154e26385198a3a318429980c90fb21e344a389b88983008c28e8ae709fa224c5de842b065e2bea119c20b032a08cc0ca84c70a3108ce1aa852d1022154c27e84c10465154e1c58b648a333d241aa8233a64203244fd420b89fe06544c7852d2a26082c11943ab8a022652105c50f0892261c2a9820b09660eac9e883a10d0a4bec418420b8692082a119c553130e146419f8ab324ba02ac1194519898e215c1a4851915161e9453f45198692229c2998519266a2a1a453c7d10fb23f543c6881b128e29322a9c52d2a26229c30593f5098e154c492c4fd1319229e30593f514e613f41ab88a728f23f82453c63314e1218e2808a2890af140427e8a8a89ff13fc4b48191132625a40c8885689ff13fc51384ff03591bce2608b8089ff065445084ff12d21bcc4318a2e8de7) (ReplayFast.packedGroup 6 0x103406587690322270451381951355064629681ad085242b44dc84cb0975032e1ac86d706be3f3c7e494370dfe226c18e832304061a640e8805b0346032a0b8c393003e1bdc58388a0803f05c40898393000e064400f832d05c2065c2aa898e832f0d3417e8af0803f007c1c941918a5a1c4c1844171947a30744b44113800e01f41c98a5f02e21bdc089898d12fe264c08a867d0e5225f2089c171000e01f41c9833d0226047c2898a5f256a064402784fd13762df44d2404f9a4e0d641c98007033a073c3d9804e832326f4334945b134d05c608f86d702e22494116898682e3146c1748171065a41b40cb85470f0505c61ac800713fa3cdc53c8191033a2f446d2830d063a2312089cb07164101f603e85010a360e1203ec07d0979026e19d8e6523610206296942280fb01f400394051e3201f413f865a80fb01f41c9809b010230742aa825481033e14040409b9e320206297822d121501f628d808100fa2234511407d8102026c559947d0a3614cc3e987250e7a1f443da875f07260fac391807d1231026e040809b0922288a04dd47d0a3614cc3e9873d0e46246408a846703550206040822d09fa20dc2974081841e146c1c9809b1e6e14bc37b826b0fa21f4c3af87b50e7a1c94040409b841e146c1c985330fa21f4c3af87b50e7a1c9412982630dee02061c983eb04ae2acc03ec11508ce0ba41b7867d148e119408981710d9e16742b9844300fa0204a54909b10a2265c3c88799060a0ccc38b85e10135098e28d85330fa61cf453c8467133d094e1c9890b0dee245c3e987250d79083e60e820e845b0cb417086d2841f0e4c10786f7045a239c21a852e845b0e4c37b811f0a3614cc3e887b5045a120c29684d104a6095e21a8a2084a704546d4422d92223b8c9ca420f8a2e27f20d5c9a5096a26b20cbc359000e13f42618867051a23620cad3dd27a2044453f4191800e0d7c28d802310ce2e7c3e7418f83f60d7c617856303f60d7c617901703a2098c2b3822482ef2c543138b0e818f02f450d40998a663d2400fc55513fd001e0038981000e007c4c180bd000e007c4c1851b000e02644c3832d05c23fe4061c63313150266003818f1141001e0038099112e065204cc007072602644eb80c313a215540038b0c818728f45864099880a0d640ca851d13ae273c4e682bf0852272413f89d4800f0e2c003801f16122772003c007003e0e2c0cb8a1b07260e2c28e81750dee182c12989dd10e627ec4dc832d05c206447fc81770e3a031c06186310c5a095c0d58099041d065e11688a7071619040cb883b142908b61c584c1032e08b450942bf865a3482116c4c317c9063e13f8994800f001c11640bd8a02146c3e14007831e24ec0c78007057e02f40f942bf857e14041ca42bf800e215a0c7c905003e001c15f40bd81b2063c05e84cb15f90afe1c58975112e2542003c18f0bee0afc1c48ab3000d0e2613f84830b450afe0c785f7057e0e24003c3ab0e0e1bdc00387a4875709542aa800687130d541d5871e857f2acc1d582bf1565063e0c7838908b210ac41b81950cfe2c8a22cc389031e51f44b94389920a0e2c4b7818f071611644b0418f8bee0e4c4a087d70dee063c2028634831f14745f58fcf0f9e131c0c78ae907111f5e1ac8ab3075610143eb463586b214742158635161d17de2fb88448e3f14bc3eb45f78e3e27542fb80db139a1c7e52c85f717d61d1c41293af14a610ac05e8b11098e036438f84cb1a9929662fb8beb0e8e20941aa927a94a717dc4b9c4c7031d17de83b838b12e618a42fb42bf8a5e0afa494ca531251030649780c114b120c67358830949f293c5454b218a2e2632588c4fd17052a1e5438a2e96172c2c51446bd92221af44814b0b912e263a584c89713152a1e4c98897912e222a060c0c1017a2a1a57dc2f906f92bce208840a95cf1a7ca4c48319062253a529cb4914a52afe0338138951725145fd892294ff19d49684129930e27a409489fc94f70c34a6c48db91b625fa53cc11513f929ce4e189e7035226b2535c61723cd297e055861706863fea51eca3d14ae008c583898294af062c1f7c52d2a260fbc4c14a3d892228f2528c2e915fd29360c58994947b28f4526827f160e265228bc51710ce13f433e91912729293651e8a43960e30744c345a38b46272251ec18b072651e437b89949023019c07e420b8416204452b41918a3a0d2c0c84a358b8e1e2634f878883230b8c0c8921294171774a2f48798c1e21e44b180ab23d1272e1d894a2828312dc0a043ad8a1e0eb21a7cbf7069d0dbe174836e938f0d7c9754847a9c226a2372c339108d118e28284628963148425841b9a62606e2303c6070dc9271629092b892c71b44a2c41c5814e071246fc17911bd23260c588c8929b0654584401f84d2007a0fec0a503f91bbe36b86ee8d570adc355494789ba258a483c1791cd1007636c801c83bb0c4c0ee48db835225f245ed111215203fa44cc7750b9e0f820c7c18f28c120d6187923a9023082c7ce47f1a8c63d123e2cf691eee11846eb47778c4e2772139c9df1132491a128c33303520b9c96882730222094496f44459f9e31ca089c67d088a044c87c47618b161a42369c51b1f3d1af633e85e2896b2f3425a469da2e20b4233bc24b03a223b22facfcf1f92236a2d1c5a3032917967ed8a148b47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13260c484c91382265c8a487831f922dbc4dc44c983122c1c4de82ef0696119c29e871309921c144dd8ff3138514f629e89bb0a0626d40c4834b08ce0bbc38d9475168e0da45f389bc8e37119c38287128a7b140c4da81890696119c38d852b05de3fcc29e89c28e37140c4da89bd03121de2389c503136a06241a5871b0e2626f238dc4670a5648c488589bb266a270a389c503177226d2281c71308ce1c2c918871b0a051c4e233870b0e261c5e26785408e2726f438989ba8a07119c3858503138614a438b471d91fe188a281c9af13761bdc4db852908ce0d540ba89b92216140c29589bc8e37119c294870b24621c6c38b89c28e372484233471793761b7433c925f136623fc4d8811f0c464b12389c44108ce1c2c26284b1136623fc4d8867d113e29444e19405135d1bfe116881703151b4e3268e068ca306a40c543978ca20e5a35ec69523551a6e94b84e90d251a562a693cc8d1b1e9c3468bf919491a360ae8b971b1d0d1e346834702d20584648468d995238c40af8d928ccf414c4a14545936e17a4508447f93822cec507429b81c217749a240e3825a04bc53640d582f20c441ae80d50c1a03442a2800506ea010c023811b02722f5469b82f30572199c2e884e526190356188835d06ea03842ee832306220354443882f044a0194803829b00da01bc071828702372e545f940e3905e02b407085dd06460c44112817909e64d9c08d866708fe17445ea40d582f6035407085dd0622533c3468c350d0e038c07085dd268a24e2346d52517e5199e85a932d0ccd1a1e385923c8cff001414d866986460c4407085dd044a4ce2333d0b51a7a45145cd465d86420824148451b8e36452c28d465b9d0635bc0be8e288c6b3734740815719bd18ce7438ce5029638aa318cc551d2918be25f87968c5b106421c45f7867e0ca447b8d97014e17da315cd2d07e63e222fbc30d272117be74386bb1d85178675884871d4d04c64048a03144228644c98a2706b2149c096869f138a1f043de88ff0e9220844fa813108361c0a003c0072861003e003800e8b47001c58e455b800e24f22aac00710fd152e00393268a8f001c59f4533800e513a297c00715f1034e00380d28a5b001c99e451d800e257a21cc0070871146e0038966887f001c21f443d800e10f228bc0071659144e0038b4e8a03001c5a544fd800e2d8226ac0071449131e00389908987001c57544c1800e255225ec007168912d60038aac8923001c54a448b800e2b8a233c007137d11960038a0c88b3001c50f4443800e245221bc00715ad10d600389a88857001c5644429800e10da210c007142d10760038b56880b001c4bc43ff800e2ce21f7cde11b82078c6dc43ab85fa1cdc2e88c851b490e6603a806707b50e567b981e31e250e4e61b81ef17390e161ef838507b50e363468e9a8713280c0c48992870b133c9034333999e2bb475c432d885a281a18fca0503122652184c5dd0c1203840c74305801600240e280dc85b31d0c3de8c7e857f3ea44098fae851b1334973427f8ac609d6476824a84d720943a388230e4e149c06486330cba272c21042638b06469a12cc6d90db6068212bc00713e5094e0038a2c845b001c515420f81b243520d6c00713a506ae7478cbf02a637f20d1c0071401067621289b882ff141c291817507c6493c40f8823104a1df4393874702fd065e03891cc832b1d4c18f8e868323142c52a418b800e278a0bfc5210cba18cc064848a82ef0d2c90b417187424a5c37584768283050452e867914c1050633d9026825339f43628e7e824f049c79583ff1efa1b0c7da41278cea1e3c1ff8fa50d923dfa089c505084503ce73f86bf1d0d032e0658adb0cf62aaa065c6790cfa2aba063cd6301d239da062c66718510266003894b12564de44b840818d3e0d649614079800e4f8a00fc5210281001e003801f00f2295c003818b013202041c9852d11a24b8433d8491130a2054435876d114202f41c684ff026609444234099800e062c1f78007212a001c0c5869525c10206a4d800680fb03cc0bb401f800e293400f827f00f351e4003402391ea1ffc4008fc90ed609d437f401f800e062c45040078046007c4c1801f000e026403c8393147a277404089e71162218403e89d9017a26c419b835902ea146c263888b1fc221bc459873f26420e643e7862f0c561a6c093841d0bde152c3bd87ae817b02ac465407d803e020403e4099803e2a0a040c01f00f20e4c0038a5f136202044f286f713b20bbc19789dd15961e0c2fa89828103007c2ad407d91620b644f34079803e1352027c5dd0195007e263804f003e01f4063839300f21bdc45040798102001c1c98a5f12fe261c19980788103020427e839313d227bc1a6906d0f0627b47e4900b13ea28f42aa89f08103146c29987d90f1a41b445589e8809f007c02780eb017a27da027c393003e013c37b80eb0189013e28e801f07262cac5218081009e1e0c3e7906d013204a2027cfcf0bea23244f6401f803e013c06340cb815640a2063c0bd1329013e03e801f160e001c1c98b0b009e031c2148a8710f2032c62382590bea1da40ca40cb803e05fc063404f803e01f4583851b16160d641c9811f28fa14cc3e78fc9009e258c063900b150d007e1c9801f0dee22840b8811300fa0e4c00f833d0d0e1bdc0038a5f0a36) (ReplayFast.packedGroup 6 0x487c0c584352856119c0d4867b066a0b4c23293510be24234374880f06063f3c7e487010c4a144426380b904a2061207bc0bd243e10d437f926f08cd02f636e92d5045a10ac05e81250ca204d41b986dd05a6487c1af84350316131c33d80f701aa033c128846703f60c244718c690651094609684d5031619ec09286dd08e64cbc00387410ed63f54128909d204617741d6935088e719ec0a1814f25a21da43b5876d1f92200440a8fdd0daa42743128a0a81ef487c0c5843510fa119c07b81a91aba35140a1814f1a6a11cc6ad4135824a1944215921f017224f421a818b098e05f4210887d08ce03dc0d4889d0836399a003c11f0c46001c6d740bd817a02e421582d3243e10d40c5849309aa108409a8651098621f64259064898710ac05c893d055a0dcc90f835f08ce03dc0d48be117be2ddc20d8e16826b0d7c15c8135026609145d4820118122f3a05ec42b05a6487c2618651086a062c263867b092631cc26a87410ed63f5492c909d204611642ee9351017a0eb412884668ca310ac90f92c901a224f2261c2d3243e11160c584c709260cd433d8c7309aa1d0409a81331faa408c92c86e326a211642ee83ac8857487c1af842b138e073c1be90d123620c34195830f067a0b2c91d81250172119c32884450316131c639867b0e821d1c7ea882520464964371929b26a211642ee84d502660eb2222c70b10fa11144c184c313b911161098817101e11144be487d93ca264c63987410e8e3f5441292592536288488c8a268ca3094c4f3870b0ca228ba366ca39102e2912328c6510c4e130c52082e71e49194658086cd15a9130e1268fda88570df41af921f21a20c3419e833b05920b2c0e8824101ee10ac04b8895086a194443e88d3097a130c4f285e91d02397463d86a491a70b9472f81a908cd21f643e94ef0315194607b865701fa03ec01d8ec500061a94328887c912b1c2c28580fd201e403470786670d220f44093442ba43e0d7c868830d0592090419d80f7067a0cac312849108561c2c46988951c1e14ba44ac62521a20c34195833d06760d7c164824108561c2c469921f01ee2254a77846691a7234c4a5895515322b324aac5e90bce2a4a4a5ca0f152e17c457248d39296283c57288d3147d252e4be8fdd103e3f544d6916d134110ae21584348a5f3c8c76c81ed1e9910ae868833b067a10ac248852f129510ae868833d067612441af830d059209043238657085610d44a5c2f11e4510ae21580fd05e2037c7908d631e3e15541e58f1c92871a9472e494186be49fa248c6550c3d10ae24584910be210aa44ec35f06e60ab415d889d17de2dda288c5111df2106c6af493d86be2d42495c3f312563bd249dc03307e603b449cc39b12573b9c21f49258b664bca48ac1570296368247acca3028632da473cd1719fe052468048d9813a27e2468ca7913b1232e64a8da302ca372216dc2db13e923263258e829167254c6fa48b18c46047c4b589531bb522ae4558e3b1eda054467948ab915638bc0a98ce8915705540b48caa803b1bd4819801d1c1518460478024813b027423345ff8c2217fa453c64700f11f0e007825286930d243e147458e8a2b4a450c6270c522a723a2c745147d17662ec840a9137014c40ec419103a18b244bc33113591ebe3d78a0e911b171c1c4488b87124ccc43fc4250fa31f444c4487b831227ea0c0c753030121be75a8cc902a6381a435cc8510be21ac658814f19e921ae0a581651c2607840f78e1d1c86161c3cd48679c0e3ad40aa8e9490c30fbc42fc20b031201f21f7c3ef02ce053472343ef9eea053c7194105809604148e1949e872b11ec8e988d4854b137c8f141e783ce0a940ad8159072a3b92152c3ef02ce0a92423c2fd108d215e51b8a9b07162aea428c2ef1561211e18387a6908b185443d483b867e257241bc29904b60bea3dfc3490f7d20be42f8f70905312142438e4e8757047c1d547d99c0a331c0a28daa8faf381c0a28dac8fa71ac43c48e868fa306244fc47cf919e04ac53e429185f60a423e1c34b14610d3e5fb834e8f8305a4700434f869e1f040a2815f1c011f06661814919491efe2828e8c8f6b457ca7583de8f5f18a43138b1689c313848dd47a589c23baa161c2c325791c361fa83f11a4510565018799144d067620a819d0312280c47f89f5025608b4513852b2232298c16d44158312280c0c38917033a1c34384921f13ea28bc51385292232497c5104301944219e451742db944228bc2628300833b061c48b8189141e10543868a03025a120c3848a2f06b21a7c94d88fb104220940ce87730e8e31cc90f89ab017227d409d86b105b603f45f692c703b6275220ac18914060ce447f923d143227d420a89d48f332ee44c9479793ca0454510478f869a25b23bec2e909251dee38488fe8ebf143459b470d801e1c323a4c70d15b91cfe7ae864f1ea91cde2a090ff0a751ca635c8f5e8e471a7c5aa471f95ba2bea38dc04701fd1c4e292925e89631a7c4e287bf20050c0616f83008883110425844938a421a7c25f84928a7b19e4282882888cf06744bf43018d420d4c33c8a8f245a0c043ff419d88ce067426684cf137a26ec264c12d25361efc4e2419d899226d4281852906b206744de812d097e4a6c41088250f7a1d1c63f8185083226e20cec467138214ac94c819d136d)) (q (ReplayFast.packedGroup 6 0x34488c92ff07520e8405a4511a232013c1ae8475061e0dd4100813b05f2470c0b644bb8ea617b223ad11908ea0d74027813b0a22470c25d45118a2203fc07d80cf02d9144688c804f027614441ae847529ae4f0c07a84cf069d144602791190a2204ec8e184fe8a2313fc88c804f027611d41ae84bba5060c347fe44758a12108c385835d25b6013c23a8097097600f484f8025022e041c34d87670a22133c23b45118d2a43bc9a444bb899e11d407e80d101fe1ecc083811706ba1424211870b25b61a6c879876708ed11d625d835d25b6108c3858509009e03ec88c80ff10c61ac401e860d022e041c26782f90a2211d41e981268a2311dc9f983d68a071a7c2f644bb86ba013c02194d7016a033c9e144b591f2119a249c493029605146d344939bfe055c6ca4473825a04bc53344458f9e233c5a64423809e0eb61ae871e86df191c3588ae708ce3d6c59d854486231ac4184cae71d0d0b9e33d82b18cfa288a139cd9d0296327a0fcc14b193502f62a8950480b7398c76b404f86ba07e402d8805236209cc02792db017a487c45e82b106020b9c33d8a2e86032c0c8a042e788ce306c4d542b1917a201488c862301ed031651f8ad9018a2b9213bc67b0cfa2e3a07bc46713560c0460d405b83f202f41ae82bb00b60cec41990171752204c80680d50d55016e233921f03f222f402782e70622142c02d870b04ee1f842a088090a2a03dc4be405b817a0ac415d82d303f209cc90f835d0856035402d8247061e0c241bd4311809e0b9c33d82d303f209cc05e8699243e0c445078507084612cc18485408623013c173867b05a607e405e86990e16150425984230a0e09dc4d042e7809e487c0fc8273117a02f415e835d25b626b40d48a2f0e160c447368e19023e050c6dd4277a43e07e445e80bd05761c2c13b4273a43e0d740fc92db009e09cc17391b1135a29cc37e42e784e60d740fc92db135a09cc169804f06ba07e496d80bd0d32171c28889950a5630a4410872506de1a4c5114273809e19ec32381f906ba4b6c05e921f04e6142c17382bb056210ac06a805b088a0eb42d88b0306550eb632383ac888b0d740fc80bd009e19ec13982e70576191c28582b10856035402d81b105a61a6490f852b22324a6425984671006111202dc35d0b6e204c806900f101209641b9805a885709145e4824885cf0d741ba830f0c8e02f41738813048e07441d6d1410d5a15442e7832b9ea20c0e3268f5e85cf0a340fc42738c8e02f41ae82e7067607ec8d889410576212c1238273201a1aaa173c04f0cf602f434c830305ce255484e880f1f920caa181c0bd0d32013c181832b9852400c36643038cf60cd440f88211faa1c948b6821324ce2a4a139c35d048e31f48cc404fa43e0d740fc92db13ce487c4cd921f130609cc4f285c7009e46c423385e90eee3032027d21f04e6279405e869903f2260c61482d3060614ac349804e84e707e41ae92db017a1a6490f86870656279c4c18273062311cc0fc4277875a15041ea8e7283f3487c0c584c7243e0c4424986d10f860cd421580bd0d3230a440f88210ed63f5439292590a0610d422c81a90cf609dc37186cf0222177425981f8892711943e18b7f101e3f2405e86991852131a188c49306221f0a249c7c3243e10d437f84668857487c157c2e905e212d205ec2af001e02f412942af86ba4b6c05e82af145e0d7496d80bd243e20cc38588bd14e62f0c514869f1dbd0abe05e835d25b626b41ae92db017a10ac90f82af117a0b4c249851084a309445a14493899a4464511846713ce131425d42af88560d7496d80bd09260b4c42582af0a2326541288a28855f13346fc84e3055e3afa26acf4d0c963d3a261c9e5147e06a4525449381a2204432844738e161c5a235c50d001d0eb63798aa516bd0c4636e9434826b05ec06a8bce817b10ac169921f017a04d438583090622013c1d6897d0bf2489c4c6404f903e20847ea8725088a119c235867b285e496484e804f141111ae4cd89df0b8e131433c86d4888b084c9be89de875b0d6480589dd1426268c19a92268623487c21582d3017a04d43859119060602f488c921f08560b4c09a870b06120dcc1af867b0622263c4d385c7102e119c0fd894110960eb436a84b30e5a13ac2f28c6b118a209405c939b0e8e053c63943ad931e1ffc7e485e4862312fc1d6831112f90eb633d85c7102e178c233880103f63f5484e85dd2142505434f8fb4861327944c9830922320c44513430993ca19ec36e811f0c4628843cb84c5113e379c51385371bf104d605e842b05a6487c1af926f06f6119c1958135117a0c244f2899b0606489c91889de86131b7433d83092462047c3118df51df606a42e84309861225f44d38311825a124a184c1a9102e2ad477e430393ca266c4c189e104a30d646114135817a49bc23386dd243e150412889830606276c3f084e702690c0e1ac88fb17862782128d21f085602f493788bd0a820d7c1bd83130622119c12888db0a522f0c07b425189c21b7433d8efb0c4611ac918851508ce03dc46d8e99131d04d61b684cf0c46314a07bc67b09661b74169835925861a7c4d381a91df6133c31140bd88560b4c90f835f017a10d40c580f72856119c0d4837b061e04d44b18e6d098e11cc70c82b9283a111209ac35f06f60c3c21085251282) (q (ReplayFast.packedGroup 6 0x237c053801d1096003c1a181c503f60414535846b0dae23dc47e82430302241c09d82fb05220a2414a418186c2237c34b80cf03f60414535800f24c60d0c2a785570c02235411291bf030204ec2e785e4814f007434b836101a2212c06781fb020a29ac007846b06861b5c08f830511fa009400894c109f20fa42ea88d50302089200ec69706c20344425800f068607140fd846b09ce14ac29a90330dea03fc05381a7043e237c00e8c45047a04ec0878c170d422f5c3e946a18d42321200ec343062a097400e4697899e003a1b0c00f099e0d82217c20b025a21921b0c10506c21a5c0cc800f24c611bc1428a6b25b60474445842e86c30d8434bc0a101fd0d861a2846f050a0414535800f24c611ac0cc80dd22b601c41b086970dfa0d6c384836307b6171440482d305f204c43508db1159e1094563469786c204141ed86e90d06003c931846b0c260c640828a6b0dae173c266855708aa0fa427c85350d42268c4d084250d2d1ba6007846b020a0f6c30992632602173a1b0c46b020a0f6c3098319062a29ac007926306860fdc37c86f50a6a0d8407f86ef043e1ba4a60829905f91ba68b882cc88df006c00a80dc88d32cac3d342898512144c3d3418189de0fa4087828f24010416082846908de1ba2082c1810dfa041407e46fd801e1c241be4105820a1ba607f846b068602ac57041058dd20c1437493f5001e060442d868b24c60d0c36b80ff0bba0384050811904322e9ca618849020a23dca34860d0a26190443081aa8dd3003c0c0926301fe02ac88c8ba7060e539c44581aa872b029c1ca4181830203fa1cad0610509060623586e91fee0d0c57080a708d2003c1fb80fd054a0e540c0860d11be045c17b418181fa1ba41a184691fee029c235800f054a0e5442486f91bf2086410f80a10bba03841fb80dd00e2003c931864102220b4c3e38c4506c20adc435886f00fa21940c0820a88d311ac1a186f90bba038437a8ff7001e14d407f80a115c211a437746e988d60d0c374846f25122b8407f46e988d60d0c07f80ab15c21a2c17e86e3801e1c242a046db91421d1236ac5c705e23e02350c6a116bd1b3e67086cd83c23c2a350ccb910d11a5e007926308291a160a3815502a23262336cadf0f322b02328ce810c9e39fa2fcc2f1190917de31a864b0be33a0c67081571b9d17b688c84148bcb12841ed45e38c9a3c9224bc00f092d151e235850d092d09be8c691890489000621485a30f52000413740078a8e001a2bfcddb1d2e055c677455b8e16108a296c657239a0f7a292c69f122514768e692b72081146e5d68466880b10147434517901a089a289c2f110a1135e03a91cc892f110c24b86dd114e026224bc44301a6487c88e4495892e135c24a4511898a4b0a280c5210d3e12fc96140818a46020227ec64d1d05008e17484bf0d3e148401144c188323aaa25ec2f1244d12ee307866489531a7c12a42338466240223ac12d02562ada220c5210d3e0bbc3c74329857201cc1949152883b0624480432986522a0489d93e486532a0415c8073039641e420e8e5b09d613b429593c72646413c82691df05f20bec007801b0a9a0d7419c93710652486411b946d28ca0e845e7441d857201cc085813687530ceca0a91e10b060ea2202c0f119c90ffe453844286df096c1ad880685bb0b7421a430d81fe03f4050915a84fb1a1413e42e186721e0216dc70511ad09de13b89e485af212c2fb423b8d42095a09ac0d308850266263822d026a1f0c11d9525013214a416b851d0982156c44042d7a80a026437b82d717221a844a6937907fd0b5e289842708390266a0280d30ab6026211dc4fd0f8610140c380d3047504d609a800f140a062407584fc84772e4425e413585ae04d4280851b0a3a034c28b82e116e504d609a823b0a360b5c280851d0a5a034c28b81d30f063f3c6ea841c85af146c075423b801e1c4409ac22d0e0e094a07bc31d27a503ce133835d25b6108c0798623038a1c2c07f804f011203ec45e82f9023e18341ba830d061e03dc152810f027614ac72d82471c1e403c804812681ef0be431184cd026a03dc4f241358c3e0dba079c0ff038a099c211870b06ba4b6c02780f30966187c26683d106de283c460819d15122a342208a6c81e70ce49f381c506ba4b6c211870b0c3e03fc133804f01f604d415280cf01a205b4044825d01e613ac29588f70d6204ec11b823b021e0a1c16d83c7079a0b5a16dc61f08e903ce12e82a50c3e14ec27188f7046e08ec07982db021e12a4143847586de14941e984750fe23c1454b44758d6214440ce88f909763a1a16dd04d0276129c7f893ad243251b2079c61f078e0f3423a8125209a0f0416d86490a06056c07945039b96193c6e6447584ba043c143847485af149464186490d2e140c16b805a8a4b283c2b088c1033a144654484b9151911d630f8475141e1584460819d098a2a2223ac6490d2e016c23382d791f208340a78e26838b46c40fd84230e160d7496d804f05ae0be40e28fed0db615fc63441c586ba013c0fd84230e160b5c8d8826725b60be49b881c51fda047430680ab0ff24e9c9e591a7023640ea1d4c79b0361099e23a91b103f60cec1ae92db009e14242678693054a13ac2768329075211e41338b5a87530e9c1d487c70cda11ea23ac4cf08ea080428880fd01fe) (ReplayFast.packedGroup 6 0x34c2ce85c90d72016c32791c6833702ec76983cb03363342069c0bb1da60f2c66887f11dae21dc6058aa303e23b3c069819b9ab2039c23c40d3a2f2457c83383791cc608b4331865f06e61bc438840bb80563b443f883b107b602ec001843501a604860328d1281a71fc476b83f301a6419c7318edb0203105c00040d38fe23b5c77a87910c86167c766874b00c6034c49580df01de465c09a822f289a0be2069c7f10b8e3b5a05dc4cb090600ac3f883b107b63b5c2cf8ed1086e356402e829f22ba1e743d18d130eb600ec2388ecd0176037c0ed8e630aa902ee0cd8443011643b407480d300ce04841578e0d1b6a3b3c01b810105f21c6414e80bb0399076e01587f107620f6c2418ed11dae10dc6ac805d22ba344c14f879f0f56106443b8c0b01be003c2aa84390c8e193c1f587151dc23b6424887f30442076c83d44719dae01a480a80df0aaa191c02d87150ff6013c662443789061fc476b859f00ca344c77a915d0f22018c8538ecd0766419c20b8eda80570f44668802b0f6e3b3a015c3d119a20f0c76980590fe23b5c2cf84710906132c1dc87a30eb61cd43eb880119a201643f890671d9a2a8c21b913d053a0be424b848b0cf23b741458db50056055c0698084900333446ac80e70886155407c864f25d23b623ebc3d119a20f0c76980590fe23b5c2cf848307721e7c3d584cb1cc63b6c11684170cbe10f497480ed1a2511c61e88cd109a211c43eb8db48fff052c72e436786ce3b723f8c79907aa33423ebc1571cb91f1e2f484668f6f058c72e47a78f4e02123ccc7b71a2603b41e48ed3079e3b441f987990f8e42bc2e78edb0b32105c86187cfa17a10e23e3c7b71a260f3c76887990ada160c49d8ed90c96403476d47b78f6e39723e1c7ab010610f23dbc7b7099e052c0ab8e0d226636d23dbc07b1cba03c43c084428f330f2476983cf1da21e643d3c0f11cb91e66323854b0f323b642d288548f33191c2a58ed90ca63b6c20b843d217a430a3c7c2b504f51e0672e8cd101fa03fc0ab814b1b6a21247064715801e1c54770463198aa18c466481511c0d0b6620d841705b231ca118ce1b1c5208c469c477790a61ddc7b6848d1ef11dde243882e8edb1db4724814b19ed1db67438165029e32d2082c91908ce243452d89048097041402583e08ed70034a678b18819b4d1c066840a8ed330f48e281190edd1d9e26682da861b4acc186475f9f8617fa3aed15f245e4acc1ed4337866e119a3a9cb79084106962db81a48e8b0f1c7084743940e28645618a1a8e5b284c7f98a1a8c0325f4481818d133d08367ab820d1a3917962e389028bc3178470145218a421a7c3c744b78c02179200cc4b70031178e2f18f20872b0e546df426fa0b209ba1b7c2f306dd1c7e48a88f48e2f04c4437462d81ce18b22a5c02f0a95098e32982628e0f16d490a4681a216003a2a3c5470d011c0693e800e8dff22d424b465d8626197237dc75f092d1be6490800e8deb151ca6346ef809e1d72374c35f12b10dae41f836a8d43096447940c19062030234bc28508de0472346cf230c9e3c82345cc3904aa4b740f9407980f2110a126c24d1fb91a16221854302690e0e12b84c7031608ec1c1461391de121c2428e2a8c0320a4721848d1f4906560ca8bb08bdb388447784891e7d179671e8f9309123e6a231c07d03260aaa17fcf431cfe059c79040198032118c33c850505fe1edc93844fd88ca109c21044d58cbe0d1c48b447981fa110a1a3c34709a911ae8718df8883b33743268ce0868f19343278f56868735ac0738cdc862b170403b852b20810a9e4248ba68523437420e890a820b0414342868c830305bc48a8cfa82df1f5c6644131826205940a78cb08263391c0a58cf4803b0d1c007801d24c60d0c36b816f030204c40fd82a70bba038447882910dd60c545ad83d311161f3218ac69702dd0a46148816e8263003c0b784cf001e498c320818102de0d1c098801d08d60a94445828907a611e45ad91630d160a561838e768303003c0b787090dfa4b6c37d85d482df0074235800f068605bc38483f714c61bf496d880906fe139c18a831706b6088c09d8087034e343c087416f868e003c931846b06861b5c14a853b09da06040b781fb11e2222c098800f24c611ac14486130b9e1e6c2d889c70a2639da0b7c181001e0a54235853b0a560d1c00e807b24c6222c741842f02dd06060079263003a0d1c8069097052a383c007846b0a7614ac0c0429586860d1c00786d724c6007409884cd010e0f54425888b0512204c3208e8703f623c414a43618a263fa418342959cfe1b0473b428989fa39fa098c00f24c60a541b0828908d6003c1b187090dfa4b6c09885d586b60be21b0c00f24c611ac29d85410a560d82234c1a7118d0d863848414868f007400790d907a229aa182c09501f50a56007926305221c242f6800e85231c5c0074289899a105210fc38725f10606007926314d615043848415030225f44d38c85160d06062e3888b1cfd05be03e8865041650ec3a1873d097e0bbc0b741698b8e3e82082c347190205240a98c96819f3ab40b481511c45007600e846b020a0f84309800f24c6033c2d985ce819f04141ec801d803a03f2053c5c120dd00767f580a706c20344067800f038a009446f801d05ee11a4266813a803b0d8406880cf004a)))) (q (q (ReplayFast.packedGroup 6 0x263a158c4c501350aa63e885eb08cd0a9e41b82fc84fb0e2450c846713260d944ea425787ea3e3a129c7bf130108ee1d084cf226d08d67208e47090a3952116c3c1231a0b22109c627072d08464c68a37147639c452041f98562279a0e9c8d1023e2ccc6ed41ad87c246045d341a98d623a1c5e58788834711fc23385eb0a89062e3ec818b02ae050c657418b83f236620c2c32f08cd04d608a8982813726340c489fc813303d4153407983120cc4447898c801f137426f90df094d001e0039513000e003c0c5849726fd003e0039513000e068c1a681d30f06131c2fa8420800f001c12b82dd098e001c21e800704ae003c0d68529246a20843b9823b103210d2007c00f00f2203c7e4800704ae48dc210400f800e0264129800f07fd01e603c846723620b4c003825704760d4c263843d251e14a441088250ee61d1c15481850386220a03cc6dd06ba01e411682130e92062a03cc4c700f2001c1c14079800e095c16f812b00f21ad41ae833927ce08ec846937d251e119422c8821104a143c3b98747055231cc0e180b9048a092419183250c7209f427f83a1089901e6003825701d6131a003c435000e003ca92800718b6003c221822d0b8e125c0c584c7275e06b473f83a908ce2a941ce400784a6001c04d81ad009e01e204dc09b01be150c09a818b04a6001c116867b1d0a4fcc9c184348137026c108846704a6001c0d4421184a6001c116821108ca10942104211813610d41298007045a0cd425e8459088602ac117843683ef0f9c01341a983ee08b412985e9098e0d5429982110ec608d4210409ba43e062a003c0070136119c90f84568137001c02781ad243e062c368935120461d4c4074007898e110c342818b000e150c21a8083013606b41c5842081370cec1ad8375273607ec85586e905760ab49a88c6d1732026a003c6dd0762119c342818b088610d40d48053081a150c00344578316081c21a88bd073910f612b812b098d10de07d8027012a424a214c45b01f9103e1ae81fb0676439c9fd80d51b7e3fec111835124e50ed6185916a8767105c20c8d78876313f4221439d8352014a073c0e719c90de61af81fb213d0d9e28b8408831f0cfc8a3818e859f1df44ec42af855e0b3c244848d1af90b3e3fb8d3a855f35fc6c284871a85031606289e483b73a1c5df86c30d823ac20c6ca03031a264a0e4c08d0edd06962ae86fa8243262c0c689fa815f08040fd80ae81e319c435640d3994a1234660405380ae334401480531da9021680883b8805700ac1db405780523b54069808500ae0f4c76b80291daa1b1435f8edd22a23b7a042c0291daa0214767405780523b5402b83cd1dae1b1476e86bf1dbe1b2c76784a51c1a053c72e40579da2015c0148ed51da60f5c0d280f11db6105c1d9879d2062048476e86bb281e3b7c770872b1db10486769802907ae069402b80f11db6105c1d9879f0f563974768858503923b3c09086470c9641cc7708ed90ab2155c375861921e21a3c1f589350872037c0f94121885210f41f981210fc5072601481671da903c6769802907ae069476880571daa478476c80f11dba1b2435d940f1d9e3b7c3c891a3214e433476640f1805203c41eb41a580523b542d485a50b5a3b7c76d8ecd23463b3c3648edd01e345d477040ef80ba10643e783b481a736d40ad8e5c810b059c72e4057805212fc76a405382ca3972015d0bd087900a63f88ed700a6171c0778cd10056133c3f88ed700a6193c76c805707b64ba468980291dc23b4c2cf8e5d01e2016c32388a31ab209c476f8d8d0eaa3b3202bc0ef19a200ac3f880531cba016c26683c3029638341cc91cc80a703bc668802b099a1fc476b80571ab2039c02985551da60f0c7688573005e463466887f11dae3b3455185a10fd9015e02b80851da5015e3f88ed701de015c551906701a64cc482d8edb19a2016420b83b70f861e7a042c0ef0fe2015c551802b099a463202bc0ef19a200ac26680571d9a0214769918f0ffe3832042c1a51a26015c76680ef19a200ac26787f11dae0ec402c83db25d23b642b791250109069602b8ecd01de33443f88ed701da24ac76883c31da647e4042d0671db5015e0778cd10fe23b5c2d080570392344c0768029207e02147688731059e0f0c3d587eb1da610fc2e491f907ea15c43aa8edb1db23b7476f85d3034907260778cd100ae1fc476b85a103923b4c1e18ed10ae600bc2e487eb059e1e9a0e4c0ef0fe2334476b85a10056133c1d883db25d23b642b785c90fca190c207822f0f020362077c02b099a1fc476b83d10796000c7688ed30b3e03bc0e4903f02410726077802b099a000c1e58ed307a23b443f88ed70c8e016c3278ee11db201948338d131d9a3bd40e487d506cd03be3f88ed70056133400183d11da2019468980ef0337171c49540ef80ca344c0778e5c81a700ac26687f11dae034c1e883cb00063b44769819b0e9601948338d131cc63b6c1f9810083371fc476b80d307963b4c2cf83d11da200ac26680031d9e01946898033207e152402d86c7238d034e76787b719a102ee20b85a2805700ac76880bb1da60f2c668802f0fe23b5c2b980d30fce40c41ce8457079633443ff8e0d09421342069c19b01a602ec76987f11dae00ac768857303b63b7c24f81971cc6166c76d41db8fe23b5c0158ed10ae6) (ReplayFast.packedGroup 6 0x133c2668037082a1c2413b862307a2021c0cd839105f20334507811f0f2e0fc46ef40cd809e0d6c285840923ce1ddc7df902f0f661c5406684f709ea0984844439181be3dac1c883f11dd2283c8f388bc806f133c08f803705fa0c1c1ff8e76806f00dc07f80fd011a13340a2813b009e066201bc03703361334267850308be17dc707857e88bf1e5c22f86358c4609dc64f457f992a33743278796828b05146c881571bf505160a2814b1b45117e384841487230fc43df415d999615fc0ac8c9e806f133c08f86470336037c01b8c950a9637141e183cf1b8e372c1c880530c6a0e1201bc6470336037c0ae8665079e00dc2a581571cf100de06f8cd707e215e401b893882bb1b140ae8cbd05fa0ffa0aec6c502ae057422f4635a51230c20cdc19b0c6a140e267811e8337066c38482fd060e3c8a0cdc4cf07aa0f440cd83d107aa0f2c26780df1e9a3cec6b685550c8e140c39f419b8c4603d47ac80cb01be3cbc7a6819b1a35140e2818f590c461b0c17e830725a5140e08f85030d86007417e83ab215214ba281c2771e5e3d3479d85031ada34548094149829236ac6cc814f099e378a0a4c4cf0292056c0a18e44829338140a48eb2900f37dc0a18e58900b37cc0a18e5690070cc451442f78276470c17b47e58fca27c2400c35f08551ffe17e861505f51fde362854086d30d340c283688fe3142c8228fcd020600923f6ce7d029a056471191a11b91048e28681228fd70c7c33c809a8fcf1b0482945e78fa20e242f3831e8fcb04bc095898e8fc704bc09689848efb133c2a0449b89f2126c0858abe859f0c7c16781890efa260a3cfc91d128a253c3cf89488fc3055c0a18cb2860b2b4418292f0872b0e5423447d98c9a3cc2365c98d03122dc229cc6c306e62dd430f44078a161024203865909d214e2253c52b0a760a941eb86cb1fe2129a3ebcfc10f050486090890e831b063480d47d58a0a1b823e7c2a3122d111e0d08563088d0d5e29583568f8719c473c83f11d011f0678481e119bd1efe21f87bd9dce415a25ac22709691ede538842d14ed1e9e2c3846a8f4b242c48c879f12211c8669587210a1a14e23cfc34b26690e1e1c393e48f3b14ac39b451b906a4342061c0c313010726113851a800f0724003446588ca001a3c7d035000d08ee11d80068887110c00347458e8a001a3b4c769000d1d9e3b380068f072ebc0034781a392001a3bdc8dd000d0c5618a8006851b0a34003455b8ab6001a3bbd1c5000d1dce4bd80068edf4a2c00341c5838a001a16dc2db000d03ce079800684cf099c003476d9012001a34dc69b000d1a1e34380068ec744dc003446b88d6001a3afcbc3000d13862708006854b0a9400347558f4a001a39bc737000d1d4e3bd8006870b0e1400341918322001a3a4ca63000d1d1e41c80068e6b20cc00347319082001a395d299000d1c9e6fc80068e372f6c003471996b6001a38ac7e1000d1c46472800687ef0fdc003470ba5b6001a384cc35000d1c1693180068e0748c400346efa212001a374c805000d1b4688c80068d97438c00346938d26001a364c76f000d14ae29580068a6b14d400344cf899e001a266c4cd000d142628480068d8f1c1400346c58e16001a361c709000d15062a080068a7f14fc003453b8a76001a29cc539000d14de29b80068a1b1434003450b8a16001a360c8a5003a1fca35ac5dd01c239cc379803f24e6096c02646899cf63a1c2428e7c832f0f2c0cb80fc8d0b0c1c17e85e28bb3001c2dd850b006217640d04483800e3b142414431849202ac823843106be454a338c0df1cba39e465e87931cdd18e620b85a5076d184e29783291e1118462fa8f4e8c17105c7a745f58c9a1a222f6ccd919a617ae03185ad0399175e003850b0b5e230c7df863e8b93001c28585af0ccd168600385091d3d167645f80068b37040c3c780430c211616179896a8ae7001c0218103157e446405b448f891e0aaa2b8cdc91ba612146e3455d84aa1ac434f8f288a93095409d86b10eed151634f86e71c6d150e5c38006835706ac0a88ef28a672fa46024529a31a0f6a291c64d1ec5145e19c82988a1f44a41dc44fd8bae091a26fc5a7082e018c1db41df80a630ac0ef81eb19a513663a5940b28d513461f084cb987a2a8a263c41708323c948338d62897b1994a5a94872149129678081e119ad12669178498892f03fc9748496893f010438d4499a07a4acc1ef44978cc620f41ed449580ca088a248c12f025a29bc00c8a68866b12fc70041659bf6059471140239466290419a867b004505460a8816517e1054603d81ab02a21f02247c18704150b1687382c517510ede3e783b6839302540e4448b8b1a425a244c3590a461c0c41088230f7a1c9c247849509b21262241c451175d11fe67e84d4831b063448b4479a2461d7a238c5ff0de911961ea854088b306147fc409d813a281a22bc6ef18ed11367ec86591745110e38287010c1613848e283cf0cc910f60cb892523110c8e07e92e9064510de07f92e907c110d61e99481212d10863b68e8687df0fbc433440d8c2617b21ffc3ff02c6056464a43ff99aa055c6e143b18a4a3ca21cbcd811aa2053c69f438b9d5238fc0a78f948707307c7c3436585d227621aaccbd194e050c64a435386b236c2191c663032e0f6a16fc41b082e352a16ec9ff0312)) (q (ReplayFast.packedGroup 6 0x1c8e029940d19a910f621e83de875f0fdc06a8c3a83ff07fc8eb92890d2909ce06a87e104e50e161d783848943128409d471f8efa08720b2c8131d0d054e0b2814b02a639f2291c5231ea9180603180611c350e7630087d28427119c8548903073a25444ab85e90b8e084a38ec55f28891c562a893ee8c53188c4a98f5088e74914313862913990dae34f8864868b11cc8ea420f868a1ba41b5898b0e2a10941a2836b041d1c565838a148dd3262c0c3890e884b142c3b643458e3a284c21283450e2a12cc1b589fb14361ba4211867905a6273457f84cd142910961a2871d06c60bbc1a693330e590d161b5850d0eda14341b5853f0a2a1c5425984250dd223841fb82d3068a0d6c33a87232585109638e8705266610945388b650ef22d9a38ec36b0ef91c562a0836b86d61b14999436b8d8e0dac38e871f0e2a2e2238fc36b0662110450a871d8e3a1b1c50d471d86d60d3499a86d114251c56220833114351c260c389108e07131450e46df8e560b9a35dc52505563d821bbc31706ed1a461ea872a8d0f419c07e45af803a45f470786570b5e069406687008b23535c88d914f026d0b9617282eb0fda2cc425c8b2e89ff222c0ca43af8296050c6504385996a055c6cf4047899a0b541e7804685ab133c9744047808e0b542c883a3070a212407e4385827620ec191c0b529ae41a216bc3db01fe0b5609d825b243e003426783af016e0b5416b8535085213fc0bc810b08010b5e33288430e7e19b216ac313064501d626780ff001a01d4343838480eb082409d825b001a01d416a90f700361a1c05a801d042a0b5c15a947f28ca4102343c0ab03790c8e4388298843b1b143af8665064603fa0e0c4cd019a003410e81c08cfb3ddc0a78e348bfb106c6bb4577980226522b4cd091d2224ac745453d8916418c974828501f10d96266918c8197032c2e88dd0818303045278b7b0a7a26320e9c36503a5153e9a590632355119618a904100ea0b4213dc27b023d1116208844685db1f6c22082ed0c01089e11391e91a7908c61188e8688671b143314427940a27e45bf89d886d71b144fd420f93160b9c487820f024221cc50389fb084e0dac50d44278e0a1d9c212c185088228520d2c1a50f1d083e107890f06b2061c2128b051429109638184cd1426286c07584c50cf227b438e8fac841f243c173850d07220cf4343820e87d31434393432d8d861502173c2e7121a0cb450742e785ce2864219890e85cf10942138916846b1f8c3f242318ad237ea071c0e316ba04ac54640498206012401241158f2e1f1c4f381151445064e0c9899e844b142408b8c2c84473b2449441ffa3ae1fcc98083f6830307cc77f845e810300b419d81c501fa03ec01d80a1010208242c49411042a119490f83cd0d8a45c470785cf07aa021c85182a50b3a23dc09d837105ce0fba040c02d01fa03ec05583d3014200ec0e2801d0676088c0c084650d8a07fc1ea808702da08948d6831d010204442b9823127e61c6408f423181fa0f34152878307a6487c8e182a105ce08d41f4823113a10fa62228c41029e22a450a4235892208d2173c2a50f0615da040c3d5054a0f4c3c0808127e2145a040c3d507a60a943c082d3079a4fcc17c848301aa3d7c432820b097e02020ffc5830d8a15fa0c0c33b0dd20dd45d185830afd035617389df0cf2279a04accb102ae366a016c095011a035406e807101b203d48ad8199050a00b490f81ff0302475c3fb86c5099a133c34b86b107d10e1e0a18c9c830307fc06a80d9012a0a14046819922b603d406e8071005a487c055846f18d206043fb86c5070e133c8cd8697099a0fa638f83088303487c70785cf054206042a8854f0b0e0fa428183d883ff035406c8095050a02340cc915b01ea0374038802d243e02ac23785590a9a155c2d885af07d207fc63483870302140c82e85d595ce1082281c4cf0a6a14dc26693ff02364eea0c0c387243e15043be875f079e4ffc0c581810f5e10bc32583f10fea38e21c3c6c50cc107fe05585cb0d8100b6055833b1a7a07fc0168fbd0d821ba436285d506f500b60ff85b10a9a156419d8223003a081c18e83171dde0b4439a8691019a0e1c281802d1ec215de2068864805b1e243fa8c3b0c9615dc7148ce11e1600b402945039eb61e24114d4930d7630ea0ffc0ab03fe0c5c77787350b9e03348b041ff83fe007419d8fbd0bba160c070861903421ba463e82f883ff0cec0ff8fbd0bfa475a111c5af123d035604a833b038a0d7406a81fb27f6088c8f09414844707ec1ae93e723c240ea04ac33b012a07140fd8dbf04463fb469e4095867603640138c4d01fe025404982290a0615fc1ea87f68aff1b042e7450387a6064222fc13b0dce14941558e548367415c81581b287231bdc61380b286a7061c4c742e985fa0c1c65f42518d3e0b720fccad5157628e45bd8ace8337123416e40cd899e13340cd803707aa03340fc870905fa0c1c34641f98c4607e43278f5083f3032c0fc814105ca171c33e867b06a62e2a0fcc0cb0b8e0bc40a0825106a61cea066c03707a20f540cd84cd099e033433286c70d8a188c17e830705d23c9c59980cb03f22d0459e86df177507e633c81f885d30c1c17e862305d2045433e811f1bb50ba631182e90cf607e2174c0df1ed615e41f8843f1dce0e02066c9e505d2) (q (ReplayFast.packedGroup 6 0x144c7908f1b1e3a358c34684190001035e03c817101ad0de678184171e15035e01f827507ae035c26c8079099e0ed41bc82fb06be096c1c7808b0f76162c34786eb0d690e3e01f827507ae133406b837905f6092426c839923320e3a1bcc0d700f200fc13a83d7099a1d2ca438db706f2144c2ae44d985fa136206bc03f04ea0f5c266807904aa035c27a803f04ea0f5c03c806905fa13346db800305221a9227ac069090236dc27a82971056162c5e28af728e513d68d182fb0572067e148823081af01e480a800b08b901e601f827507ae133403c813b010e001404b816d0112037c26783eb033e0d742ad86b10b660be447e85c10f5a10243bb810f00ca13d4143827b0006035c11c83470bd7038c3fa8e2a81af0ef406b904b20ae1e543d5843908323ce43278f3a8b8300fc13a83d700f2133435881c50ab61be409d808901be0fac96786952746414c12480650b8238341de85f51c491706071805b080e171c79c8d1918c63d4a2d9c1c50ab61be49f380cd15ea1a549d1419f807e09d41eb84cd00f204ec17d8513033e1ac445b8e871c6e1e1416e419f80f200fc13a83d70a260bec266813b033e39dc274c88d1e41067e26684cf10f20db43638185033e26345a38a1c833f1ac42cb87e315ce38da03cc087000a025c0b68089007e09d41eb84cd099e0d7c0278261033e013420491e7019a019490c895b04fe083c32f86250786125417584e90b2e30fc18f869f00f1165e16e834d1fe628a2274c09b187d12561f3809b131a2c1c5b643e793fe13244c343c3866e51d4502427f882a194444693331e7210646b5419f809e0a7401f8275045e0fac0cf827f00a6035c82b87910c860f0c79c85eb1e0d0f0e44690a484ff09d406f83eb0c8e0ef4029419f809e0d7c0438005012e05b406f803f04ea0f5c26684cf07d607441e1806500060f9c323827f0b2e104422186230f5a1ddc32f84f50472067c64386a50f7e17e478d43e7878601940e8850b0cce013c1af803f04ea0f5c266824b11da0f9c4ad85ff01990f9e387852308290f0e0e8804f0a16102436484110bfe13a4387853e877f0bc42f1427587a60efc18583c304924f842da835f04e90f0e03286c909d21a421dfc583205e1a42185c5630b910a0e0fd901704920c2c24a4171800e3f4a056c24906be091c18e82010ee22e9201fc03f07860f1c1df403f815a0a0c1f3803f02e20a348c644078fb23cb21f3c5b3078a475c2044283815a0a0c1e283c9080d0a0e0568283074613bc2e083e689df142c0d083e515e50f9e1f38283078e00fc05680ff03010a0e056803f0812529c0b8caa30d920f2c3aa40ad807e0fac14181710c8e02b403583c707964dbc03280df0e560a340018315077b1efc06bcf2d03c63c02056c283007e035c056411392ca281433c869f022502b60b88283015a0f841d184030cbe158c8af84d082e313bc14180ad007e05c406b8283007e02b427783bd02e30f2c1e3850b0a821cac1468755054a0c5481791ab214a3c1434a82dd02e217ee25c809a89df0a0c05683e709de01ac1e383cb26de1b8c395828d0d7a40ba277c283007e035c1df43e788661b142dc836d16c50efe141803f077b1cac18a8aa286cf142c1b34283878a16cc285828306cf06847df85fb0b9d0a0e1e483c5042b160c14140ad815a08542d9860307920a0a10ac0ab042a01ac9b74283a05e1caa10ac0ad007e0f8406bc4cd042902b61e3803f078a142c05680a507860e8c1fd80d7042b4634551418185222f2a06bc52b27ca0ef412c8ea0807f142c104803f074a30f406b83fb014a060429583bd1d41060601f8c3d01ae0854201878106ce005c9b3828319d60e941d183c3078e0c9c10481810e5a135c1a74181814a02ac7fb85b90b7a0efc851865f11ee1bbc0d88bfd06e203740c040d7807e30f41d181fd07760efc06b41fd8a16068430194f681af00fc3c08367074a0f0c1e383272082473485180d6836f1c3c37940d78e3630f400b8ceb26ce09e41d28b1f0c1e035c0fe80ff01b206c40da40d79fee009406b835b0ddd035e09d82a5021d00fe3c08367036e15341dd83bf23f618fc2ee811902e61b2427783e701ae0f8401f808b243205b4a05825d021e086c58f40d78a9a0eec1df863f023247ec2e085bd0b721cec1e580d720721cbc1fb843327a91cbe07f81b5852252d206bc1190d920f9c27785dd02e641c430b80d705fa0bec0da8b1f056a46d401240d7a51206c40f980d70f7233f43e782ab0d3e217231fd1fb08121ddc3d680450e5e0f9c0df81bd004a09e4475810f04370ad409d41b78e761e041b382090a1606842c78409205e1ddc10d84f70a760f2c2669041231206dc8c6863f16362ea4478463f8b1e18fc20441b78a161e041b3873b0342163c204902f0a7613348c490410796457c0db863f81fa533a0dbc58f08121cec05581b705fa19fc3dc863f068e1f3a39dc50b0e751e0628585b3078a16240d0873b87ca3efc08c86c886cf1cec3c0873501560d9c80283c70ec51cd63aa876886cf1e0439d80ab06ce180c2e0946b0eaa1cd23c0c78100d636da3c0c73b07c20c9ca3547678d3e33c239dc3cb099a4634a3547358ed201ac1e381911b6d1cb60d08c71037919fe36284ba800b05e400287b30cfd1c8e387884287270e4c01441ed8e46014c0f581ed19b9) (ReplayFast.packedGroup 6 0x3a625e921900060ef4074904a83ef095437b81f283970abc20c869f097e3e620b8c3d3024d01a61468001007e05c403481cb03ee43b455f919707ae0e843208541187209fc15688a90dd10ab6758864d1d6909fe25c898d025a1c2436985e083ef072c146803f02e201a41eb83a1000219041448347080603ec22d869703ee053c13b41f79c46050c2178de483970a3401f81710002072c0fb845b01be190413f41f7807e0004146806902e20f5c0e582ad010e0e8c21d8a270c8212fc0fb42ada752103451341f7807e3c1473e93670e5a0e242e1836f0d61072e14690ed157e00043e78171007e01a421d9015232e0f5c6b48d391ace412c071848726ce0b1c12a40698396142c034853f02e20f4481784e10d92046401d90151ce501a6267828d039605c400081f700d2466414482b323324ea48768abf0d861ac405e848f206e0b1c06a85c71f6101a60fb828d039630e426790ed157e00040b882ad05120acc361848f059601a4a5e81d5090251941b7869f01aa2012165c3470002465c01f85c30c06521c308800285670a4414442ad800219020fbc1cb0002465c1e88171007e1f3c32083eb1ad604066b78d650202359a0e5c28d07a205c4000803f07d6037c0e593a92332070c03281f704ff49147a78f3d0aaa35ba0fbc347023209fc00141cb80020f440fb81c3051a021c0028001099e0f440b8803f0a160fac03280ab0f6614fc38884e109ce190481787691dde000c29182cb055a0e240e5837c855b037c1de41cb8396075415982ad04f6043a165c0df1cfe35242aa8e7a83ef037c14683d102e200041f581c300ca02ac0fb86c30c8209d408c8695000652f41de827f880e415c3ca87ab087217d46b5841b1e9d09d60668347243e1fd40718215827638aa0fbc001051a0f440e1806502e200fc13f80870f66001404480010a161f7c08c83fd0e1e14d426786d70de213e432094c1021a0a643428414838707dc364417187a60f543b1817107aa00041e985d7051a00fc285853b054a150427584ed205e45c408c8eef0386021c05580a30f6646b410a813b1f061fc40848c0f058a0a5c164827506b6219416e82e51d290b1682482b5095e1a5213ac29705920d6c1728e77013612e43e24215807e000414683d30bae0f542a0850b0a7605c48b881c3015640bc82486950d861bac206886505ba17bc75a41c3a1da30e455f8195091e18ba0b8c3d507a60852093c5cb0b9a0d9a03ccd470832313a000c00107a2049c0008171038621e461e809700f2010401f827511260e8c0b6856305f6197c241841103a2084a093c00102e2070c43c8c3d04ea1d2c1e883a107460db42b186c70cbe1a3c20885bf024d09de712864d1c5107f6124835f0ced070e0fe8171012e0004020803f04ea0f441d1816d00ae0a34162828903860bfc07d82cb04ee429217fc00107a20b1414681c3007e09d402b828900ca092413bc329032a289a0fec07900020e8414681fd04ed0b1614681c304ee00041e8875500ae05c404b816d07460e8403c8041007e09d4162840301f60b2c4a182dd02ce12e42f186ca85971cb411c823d0b850b16285840b068e01940558c3d07121a94001427780020f4402b807904ea09dc0b8800107a2015c04b816d074601e413a82fb0dde0d7c5db82390342074478242779cfa09761df8388838705c400083a107a201e413a81c3042630f400e86ee8387015c00083a307a201e42df81a1176e1bba02bc171012e05b400083d1008200fc0e1805684273c1485281fd8bf60b720e1c451090640242ce405782e2025c0b6800107460f4403c827503fa04ec1af823900ae09740e180310572184c10982fe84bb00040b8809702da07f409d835f04723e0c13b83d100f200fc13a8f0504ba15c40ad868884bb0b74852423984124d9c9b88c3c83fb09dc0b88087000a025c0b6800107a201e4020803f04ea103416e81fd00ca0904121871b214a4d9c12e804c83fb05c400083d1007e09dc20683a301be09d411783eb115a08e41af823f058a30f405581fd0b320b2c30083b901de1e8c3ad84f1039a3582165c2351c4108e600083d1007e10340b88087000a025c0b683a101be09d41f58239048a07ec61e82c580ae412c0778f3903c63c0a11cccc50472098416582a504f6321a13bc001074605c40438005012e05b41e8807904ea142c2db86b70342414c1af826107ca102c405806501560ed461e91a300ae0bfc29782138d4a193c1c4417180f20004020803f202a022c64683d1074609240338563051a095420688010d6d01e60008079038a30f42ad804f04ce1be41ae803f04ea0f441d18087051a04ec358840d01ca17ac1a38703198a3c12072d0ef0c361a549ab407986ba0004020803f04ea142c8769015011632341e883a10746084c5d48067037a412c21584ad081a244c34580e508064a04473400180f205c4000424b81ae035419540d78f2e09dc6e840018002035c109c6c506d9035e000835d007e09d41eb84cd00f2035c45790ed157e0b1460882490496439c6db848126de0e3c0f993d928da43541098916871f1b0c1fb85ff0a460ddc82f81d10bd50b16000835d0e16000403c80d7058a407a06bc35d081200ec9b780af213d000603c803f04ea0f5c26683eb01ae102401d806526de405412483990002466449e400185f6))))) (q (q (q (ReplayFast.packedGroup 6 0x3fc07e853f01460ff406e846f0a0500e602f800505fa00a416984cd079e0004053879b23ae256c8f383c30d0e133c3878495013e289c5a3899280530f3c02f800505f600bc00080d31c1e01f408080290576029c8eb8c828053000401f83eb0052177401c402980521f0432581ea81a7133402f84a8813f3d8c3258f5c80fb383c266805f04aa001417e8269079e0124017800107d6027c4ad879b000e00a46708cd700fa06cc197807d000a0b4c2318520813f1c3c673405f899a0f3c01784cf000200fc28583eb00be1b943588e0f013e034c053875d20ea475c839847118ca08ac34585170222124407685250106329a076cc83020232d2069c0ed01a6020c67240ed8fea14940418ce10c9600e204fc4cd00be1b9435883cf005e00041f580df251203f499580d30fea027c9e786c316bd034e0148f0f19ca1e4c799409f800207c43e08ed880bf133c0008a7507ee017c0ff80cc80bf133c53a83f7013e13340f9805f005e000401f811f075e039c89d8083080a09cc06940e7899e254c05dc96b1ba1027e1e7802f0002077c05391d717560f3c000802f03be029c8eb87fd099e29d41fb84cf023e04541ff8da280bf1334427405983e60bc43b3402f80be016408c807f0e0e017c017800101fd017e2ee858900fe0f3c2e790af00be102426685b126763144285840901561a7c345407f879e049a02fc58900020f3c2e78707215e102426685b10242504499d86e5036202ac3fa80d90202245c0738c8e80b30f3c09384090e0e4cec055802f80be040402f8173007e0fac32380bb00fe027c79d8f091e9a01641e78589215e10247978f57200e00bc31c8f590afa484203fc001007e0fac0e5808300fe084c0f28f030c723c2a04fc1190b1e0004436803f23f6027c0dd8c3d207209e41ed91d70d921a541fb86fb000e0bec9a382c50289027e2c780010c2e03b48f09171099a027c94481b101061aea04fc58f23f60bec17e870f013e2c7a076c6030b320464000803f07d60f6c78a8f391a324d9c58f80ed0c72226c7a787b90486190205dc64700be05cc000803f0b8a07a4a3583db1e12005c61e93671fee094c58f405f899e000401f83eb19b2334c66f80630b1e04640fb8c3d079e185c3018cdd0d1e017c05d85b70d723392129c6f306e206da05dccdd19c2107405d41f7807e000466c83db024e334c03183eb03ee338464586388073191c1ec83db03ee00a40f584a50b02415c01c8791214e1f048eb859904a63364669921109bd094e0f08f0306f2430a0fbd1e1215e337c784858903c21e620f8c03f00020f6c09383d90c96000470781ea831b383c7414121881200fc00083db0092001c2eb83d9000a0bf413482fb05a60fac0908029094a06cc1038b5f0e1e1bd44ad91650bee17c413e807c82af05141aa4121a00e162499d91fb1fee23ac387809f856a23a2024c4f7013e1dda003c00505f6000401f82fd07d6001c204804906be21b412d8fe707b64cec11783d901fa0344338886d053a00a425290570f22190c2f681e10296055c70d859b1b790126000800505fa0bec1af886d04b63f9c01f83db000e102499d822f07b20a741f58029094a415c3c886430bda04040f08f090c9617247854007800a0bf417d835f0002096c01f83d9099a0f6c2c191e103fa45c400382d10456063407f8255191639d409081f119c217c402486cd00a507c6313891683d71b3c014418d800200fc2a183d9000a0bec17e825b06be0f6c2c1917105a243044368fe70a164cec1fe84f900f314d45af400583ee01e4000803f07d6094c0f882af04fe07440e7800505661c1c02981eb00fe0632157c001007e0fac0e585bb039e001415981cb20ce3ffc38383cf00a617cc0f58f1d1e361ef431641f180020abc0e59067018e07ac0f880530e0e0d0a157c0df0202000401f827f03a2073c00282af05670f6c62f81ec855f1c1c8eb87fd00a607ac9fe427f86be51ac0ef89c7048e16242d888ec84a707dc041864103ee00fc1f582f104273c7402c818d9e3a18e479240a5987a100c05280ab068e456c0c684d483ef0bc40008cd4839751ac90681de8203020c48b40798a2601e408041719fb2405a03cc001007e0fac66a8f1d00b205c403c8f2482e300fc78e800119aa0fac7ff84cd02e20f3c1858f1b0ada1624359802f0736077c7948791098e16a485390c282e3335402c81ed28d63c842b284c70d1a168a080c513000200fc66a8f1d02023c9487a9285215e51aa080c05907d601e620b85a501060eda034c59707cd0196267889280030a3403c808700d205c4000803f0a16110c080806508b603740e1823b233e0f441d1860f290e1fdc34781cb05ba42949d4874e8397072c2fd8195275242920e5cf05275223ba080c28d00d201e42218171041e000401f80fb04fe02ac07483d711261cd4201865f217e084a074c3c3099e1254175834d01d2263404d8b47242e2c92074c2eb0786165c5a38253132901e6000828d00d205c48cb827f03ee43b455f820f007e03a402083d1202a072c8cc9071187a0a4403c40e980d200041468171232e03a4363827f03ee43b455f8647007e0fac1eb84b3099e03046b38d39091a35ac6b991990201030634f82f1018103a632383eb0a82198c30384bb07a242fc074427f8c8e0fac21986c5217e150433f860707a2) (ReplayFast.packedGroup 6 0x83c29187e71eb9016e02d83d1099e13341ea84e101f62afc36494e700ba3e2c75e8d2f1bda0fcc0ac8a0913423e0423080791f6e0dfc739405d89c21b2468f805d1e6901e60858c870275017606f83f3119a24aa02dc07307a20f54716807901ea347c7aa84e10d92016c79a859f00c2037c4958ef500ba4574323879120ce04bc36091050c863c4411781cc80b7037c332873f141e01fc1f9805b1f1501fe69283f11a6501f62c791fa80f338b403984cd07aa01e403e8d7508323a2439c8f6680fb01f46ba8419041e0d1415b8e8902fa28e454286b50e7d01e61ea84cd00e638b403e8087234601e203ec07f083201f40be8e8880ff35ec0a68d5680fb083c51c86d5150901e67168079091a3d9a03cc0791d120b7450a8423085e1904685407981be191c33187fb0ab60b7475e85551aad01ce1e58f4080bf1a7c546405d8a4624aa02dc409141e24ac12b405980ba207202ac5af04c500fe31386e880730e24154801d0bcd00c612a83f703e500a6120915a80330cc400c898e803f0bbc014898f00320d34280801f0aee19d437d8982805f1c0401740198d3e1dfc00c8147245900be3fb8987132a0d34017898d0a0a0bbc601402f80620cc43fb8039088200ba01cc2ef0a120d34152872705ba4aa42808db1103e19d42e28fd508f611dc08b83a1131223ec62184670bba0cfc01c80ff010e3b2a01cc0a1034e05b407e807107bd00c64c182e30cf60d34280802f8da2263a014c1850e0a15aa009c30705d2020c4584009841e033c003cf1d098e077a002c0010e2a15642a88005000e002419383a5187a4d9c009863d03b200e4052806f01f2135415586170e1e3d8a009c3df099a000412f833f0db2157c2ac8551002622e415987ef0d4201bc28986b1047e031c21883b080270bec65c91951cca13cc339400987b60d9444c4007800a000438a81ed05fa0bec15d800700121c8c0e7844b0db2157c2ac86830df6151c23c834104ca46340fa86ed0049002600380010e2a07b436c855f0ab207640098723040a151c1a080551189001e00087150e461a0c7fb400580021c542ac855128d60bf400284cd036e1a0c7fb84cb07b6410400481bd15450016000871509a2000438a946b05fa157c2ac81b70c2e151a000c03f0002001c014802f0a860f641ef85870062037c7ff85cf0f36001475182fb00b230f4a4980ad01b21d34262822280b30beca1e803981be036486e9406806300e40008029000e00fc1ef83d9074a161c017879b0062001417d825b0b9e3a8c7ff9289187a014ca4986cf00b611cc5d280971d8a016202dc001000e00bc01f8fff07be0f642c3879b251230f402986cf0c961f0420180fe80b312fc51340398002001c01f83d9074a0f7c2c3802f0052245c48786271ffe1e6c0028f0b19c23d8c0f0870f00a630f465c8ff680630bf469e81de805f0004003803f07be172c1ec858709de0fec22281a108220e942a180290a161c9c2a086ad0cae1b1c2ed872d28de0c7418b830f005e0a9c01880b70ffd00c61ef93ff235900be0ef936b093100a600387f7051a0004003803f07b20e9401485430a820f643618fff28de00bc1ec85870b9e155c3cd9171069e108401891ff045100c621087170d860b3445581510fea0dac325841703620d144448cae805f0f642c3879b02761b941ee83ae80530004003803f07bd001e000803f000e0f6c01c83a3000e000401484330d8a19fc3328c3d00622a8a014c001000e00e401483a3007e1bb4267805f005e016486393ff217633140ea923b06ba439c057870b01ca11fa02cd21f023d00be00084cf000e1334014803900be01cc017805905c251241fb805b20ce039c139940680b700e4267802f00b20b84a2483f70002001c0f6802900b601e403e83470f2e18d203ec0010806322a03cc3f70b0a254c64f405b8202020c02d81ef0c5101660008007005e00e402c86c31085016600084cd005200e435884cf000e017c0398049005e07b417c83a30a1607cc347807928ee51b402c840f24764fec072919f08b9016601885d9198a3f14a67402f807200042678007099a00a402f802f00e60e8c61e93670ef607cc3478bfd0d62012402c827900f20d7408d8fe680f30364320940708bd016626686b10ef607cc000805927ce020c320845e80e704ec039813d057243dc0f68c3d26ce1d4c19d936880bf000400384cd00720e8c551946b26ce47ec17986b1027652d4024cae7070900e60148007000206d401c800505f613340148255007e0ae48ca819e807300a400380010072060401c8029099a001c2678001009200bc33190710cbe07b429a829b05f60ae41fc8455020e055a024c03900520e8c2668007099e158c01885d90ff6177c00a84550cca19a429a8400807300a41d184cd000e133c0008209187a00e402485630bb21fec00a807327fe12ec22a853502361002024c60f000e197a01cc60f000e197c38284cd04aa001c26784b30002158c06c80c10f7100be10483928053000400384cf0052087410783a3099a110c07f84030156197c2b180e8805300bc2668007000203fc07e8403015630f40148414805f0e8c2668007000200fc94480fd187a03fc0f68403019a0b5c17986b10bd600a65519067068d001e03f802f00020f3c266805f009200a401c886d000e048421480790a16)) (q (ReplayFast.packedGroup 6 0x15043be82d5079239e40368043004a382411080b504f60fac31887bf082e3982036c07b02de105c249405580f603fc07e8011109200cc26682d50276015405382b9231a0f6c8eb86590719015603d80fd00da004401984cd0272042c07f808d033204ec1af804f15a2177407080550a1603bc123832509f214d407c82890cc6105207cc01100f600cc02a80ff15a2133416a819107d6003406f85831cf203e432387bf037a397207cc0110066160c02a850b01fe2b4407e806d099a04e408585dd01c202340cc813b06be03bc123832509f214d4101830f05aa06441f5861b0ede46dc8d782810ce103be07f82d5099a065c1ed86530b91015607f803305aa133407e808d033203a40cb805507b503a609d835f001a405c191403381fa03fc046819910921504019828d0e4e1b445d3850d25d20ca41f0865904c605c430f4033854a150407e80ff011a0664036884925fe04ec20192e9009e0d7c5d3877306521bac387852d202e196421e40158652468c75f4011802a037c74080111cfe03a41e983cd1cf20fc42bc80ef1a9203d4683803307361e543d5843f0c8e192c0c640ef9cf639f406f84bf01dd03a600a8e7d01fa03fc65e815302be21244654011802a39f42e280e901fa03fc65e808d126e054c0af8011119503a6740856f0c9e005473e80df01d239ec1e38e7907e210fc3d49031098a0e02074ce810c9e005406f85551a9203d438d8d0707ea283c1078ba1005d005606f80e9002a194465e8e7f07a20f2c73c8e7b12561554076cd0701ea352201bc20f14310056074865100f60054074807b01fa03fc0468101005252d426687d2802b03a407e80ff011a040401494b501f2420401b80cd099e133407686650a6a1b1c29b8103002a034424e919908aa185418c94de8207096c90f8029017203741218211271a0b42080c0ff01d203e401b849f01fa023406684cd068e197c080915b047a08dc3068103243e19b411c80051f8a02d2081c4cd10e90406a5a80ed01c637ea07cc0fd01d2033426683db2802065c28e918d20860d1ca5a8e870fea03b690f866c81d30f541e780e9197a39e474080df1192152a074c3d5197a0f541e78e811cf203f407f808d0052037c2a587c30c8e4832073c2ef160e01a60348a1c80330d8c0c4898d00320c7a072c2fb0a2639dc28984e91909034e13b804788ea011a067ca3f15b2132456f40a9811202a2063ce831b9e056c7a3409981fa026407f40ad8a161c9c214804f0275003e15287270b3a003c15084a6810b040c04493c7221a02dc90f825b0e1e007444240278036009a03ac5ad0109011e2488a3a806f133c9748037099a011c2ca8074814b0b541ef40a3854a03f40438249229a0ca4052859d07ae028c32f834709fe289a052d18d062a12aa051c08704924534245858d05fa0bec22581fc81431d2c642807fa792266201dc0910cbe03ec77780fd023201e43fb808709d6028c03f904300761d2c64281da807703f404380790122197c07d8eef09d601fc820855920860f1c3fb820f023217740708221005e1824050839f00b61b1c01d82fd05f6089447e88f70d1e0ad48bf8111014a024403c865b005d029629381750836104c052831f0fd6026c3e882dd0a0e1ec2052ce871a9e1ae46aa407f81f6197c11080a101fa021c1cf85dd01c204643fb803b07ae10d403f82f705fa1f2c15a88f680ff01fc18388fd022e22ea051c4eb01f6197c11080fd010e0e7c77785dd01c21fdc1528315061a0b0c1eb88c5236a10d403f8117060d024603c80fb01fa021c02d8091003a212c0d380a502321b049108221235641042c681a10dde0714a5e80a3051202b4782946711522a72056c14f02ce09dc2f1810906e24dd2051c0a3141d0296048801d01fa016c1a38a0f0e1e0d1c00e81c5014728645138a2f13aa05fc4c9409180f203f402d80fb010e2f3c00d808f157e02441a380a30dde48ec2338a1913aa1d944c940a38dc61052048c61f0d821bac37191ab2082163430e855f0d5a13fc16e874e80f303ec07e805b07aa14d405180a101221b143a4861f00f1024626780fd0146006c07d80a1012205ec02d85350a6e0f5405284f908aa15442ac855f015a187406685470e1d02b632f86810ae9029626780fd0146006c94080fb0076028404783d500b60c8436b831b0626082438787f90cbe083c89080e90532032a051c0fd00b614d429b83cb099e0f5407d803b02da02d40bc80a50cbe10cc3048119060a088405180ad09f1028e00e810d08a6041c347917f054e028a056c0fd07aa029432f85dd01f600ec05a8609041e10cc00e83cb099e1b64347841f07a2133c18f87eb01361f4416e85070faa31645c983ed1339029607d80fd007602d400e816d02f2133c1ea805b015a1fcc08c9221060a34ac10c8221014a071435694bd018e047c065874b06e20be406a82611121031e0e280fd00b605b40bc85350a6e133c1ea808701f600ec47e917f243e15cca6084f90bd6542c13b842f18dd02b607e83d5068e105403cc0790199029600e80fd0e1e016a051c30700fd027e0008c84812f1b143be407f841e0ecc2fe8f6e80f309d490f86b080e739e41f98d0680bb1c341c1405b8a820f4479a807307aa016c07a8f550b3e037c02e80591ae901761ea807300b603d47aa83eb07e235d406f84190aaa) (q (ReplayFast.packedGroup 6 0x39ec0288029197a0f5473f859f00b614dc29a84cf006a37ec0308bf5002e08bc00a80110bba038406f81cd1cde018c07d8d4915a2155402c84f90c8e0a241f591cb1a5642ca031c029197a0f5473f83d11cf2005c06f80f50482341c144892a80a300a465e83d51cfe0f4473c87570eb240c43d08ef5053e03b201ace7b005232f4044808700b62fd400b822f002a00442ee80e101be3e0c09d81391b460a741af8261009a014c01a80510a6a14dc1e883d5093639e473f830515a2167c1f580fb0f7e426c32382890f2236343218e6f214a071a028c01502760a7473d8017045e39f40288e7705720af4737868900c616b428781cc80a3005401480691979005e00a806d002e01441ea8e771cfa01e4034c1611f06368a028c06d002e005402883d100d2116c03cce771cfa05546fd4051802201b4028828901be01a407a8e791cfe24ac683406980d2004403680510512005c07d8119128601e416f820f15a501e60368017010e00541e5904303b501a6008806d1d06014603f805a802f00442ee80e1002e0144362837100da02240348055209252f48529487163e49ca034c01700a21b14320801505a600a474186db0416421c43240518052028200bc01100d20bf400b88c30c82127436386050dfe016c24b401780d2005c014805100f2028602d8cbc80f3005401486c70cda0a241ea8cbc80a301a417e834105f60a7400e850d002e0b4c00a802900221504380853b00a21bac28a807510ae521c1b482a70f0e044439e816b085e1162034c0690a82004403c807f8caa190203cc01700d202844cc82d300f2464c9e44079802a01e40fc8e8700fe22a442c84850836352a03fc015231a01fa050c01505a6005c03482fb053a014403c81f900ea004407a80a1078e46240e186c110ae00bc44b8b468143005422d8541002206541388e7b00f7105c70384871d6901e65508abd159e28ec401817680eb03f44f580fe80a300a40088051010e03f466180330f6a01c46528cbb1982121c03a4069802e0054267821101ce215a00bc2d3002a00442ee80e1002e133c17d82fd00da02241e5807b00f20824a4387c9042e2c7c87e821b046201a203cc06d00f60f5426780150022429485f94bd0ab215342ab94650002188441d869700f101ee00e801100b60f54a4386c7214a0154a5e4017802215040368089002e007436392cf00aa4124a5e90a4802f005c036c0291979005e00b86ee80ab156400086c0802f021c02a853b054a150400a80110cb2195417e806d002e15642ab800108da0cfc01d846f072a0dfc1438772802f0a9400a94bd2356429467580170ee501b600885410cb2022400a806d297a46ac852848b290e1f2410b925c80db00542ac854d28ca000484b8aa90e9d01562a0801500221374284850b0a7a1cdc32c854f155251943a7401580221774266828d0e4e1d7c36884fb0a1a015410786590d8a00bc293843709164bec03680fb01720054a5e807b05f60284852948706fe3f0c2b340a186b2060c3a08fd510ae50b44d6407b80da03ec26680550ebe0054368869700221964146843709160f5c88780738782076a00ac06d00220a3436884cd0ebe015432c84370916022436286470e4e138c2ee80e101be0054a4387c9042e0d844788568802b004426686d10ebe015432c84370e4e01cc8528015128501ce00884cd0da21d7c02a8659086e022403680fb0c1a02e4146848b25f6021c32a802f0d8a1c9c28685dd01c20eac0398283224201ec17d8133271a029a03dd4c326b2091a039c50d09c61b4400a920b22421f32036c055099a004414686d10ebe196421b848b25f6195436280f5023201b412480a32746250c1af82931e9501b600884cd0da21d7c02a8659086e046407a828d09164bec32a802f0d8a1c9c2868359297a02849e490a505a62a9c42b8ff3153d015626686d10022015403680fd00661a5c1a7406d80221334152806d099a160c1e691710b3901b602a8011051a1b04a5e91050da21c9c29e8289141e26ac852811900e5015626680110e4e1434146861f038a1e72014c01100f603f407f808d00aa00a407c858300da133414687270ebe1b441a78d410a1a19643c58697234e113480b406d81f2015403d80fd002224fc07780d11186040c10786590efa1a5c036410380f603f407780d100aa042407c807b01fa004407780d11186040c26780550d2e05ba084c42f1bf5040e02a815281df03e403d80fd127e00442c1802900aa03fc188810301de4bfc201857e81df03f407f808d01ba042407f82d50b062b442e980ef0b5e0402084c35f0b06091c18e869c820701ec07e80ff011a03741af8011005203e402a820f0cb2194c80b81190a820b540368043016a0fac33841018c32064430d402d8b06108c2ad86f9005a0d7480e84fd111103e6014805500f603fc07e808d002203e41ef83e1126e01c4974858d08d6009406e82670f96410c05382f502a103e6014805500f603fc07e808d0022133416a940107b6037482180f906be0b4418e886281f301ec07e80ff00220b54a0084cd07b6410c18440a786be2bba014c07b01fe0044014806f099a0b54294406f81fe0f7c1f08937231a16342354029805206bc00840298b6a00442c1825900f603fc08c80fd011a456c11e8237005201bc02a85dd01c2037c323820f0cb2) (ReplayFast.packedGroup 6 0x4464281df008a06f469e801d004a13342678026804b03f407f808d008a0094008813f01320a3c08b87eb0cf9008600b800f01fa0344010865f0cc61b1c07e80ff011a004401584cf0da20f84017803305ba1f2c09682ce80571774070801501fe2b4407e8011086e1fac26685350a6e128416e91890ab2519429987e109f2124422a81071b39008600b801100420a3444540218276004400b82dd07121f8c13b4017801e004421186c50d86099c02781c5002e00ac09d86b115ce00841c293e7023d00ae07e80ff011a133414689370169008600780ff002204ec3588ae7070a044408f828b0042010ca60878b26aa0002010c13b01a6033a00bc1c5009e099c211800f01fa0344010802d25ca0c7418790d10d8a1b0c00780ff0022005c015828d01521ecc358803b023e0a2ca60863326aa00043c4403b97ee043c1e787ac8057068c3c5818a8043013c99580fc802f02b42c8400f801e0f4c1ea8755002e0204010805b0d864f3c3bb808923ca0f3415281a3005616c42ce8f5b007603ec079845b08e60e2c6988ef71f1a318c728403b802e003c040802100b61b0c9e7801107a60f543aa8777034600ac2d88f5b054a0f342ce85b5011203d4191824907160e5c23984190e723942015c00f07aa0f4c010801720e61c64040875500b61b0c9e78777007603ec0798697005500ee00783d507a6008400b90730e3202043aa805b0d864f3c3bb808901ea02d43c5808f247600ae23980c6802f008400780110056005c642402b8042003c1ea875507a600443bb888a8043003c1ea82a5079a171402d8011041e1b1c362802f0a4e17e41ac8db105ba1b442ce809b0fd61a64288400f810e016c00783cb004200ac28e86c5005e021c821918d0796004416e8c85031217e425f83e704a227f47828f7900fa1d12015c00f010e00848208011005600ec02a8c84807700ac01480108057003c04380212082155c2a6904307961d541e3805b00221b0c08083470eee283c04880f501e601742b0847308b6053c35f8e548043003c1e58011051a1c9c36883bb0a1a0084015803b243e01341a3819d150a2a444c6871314d9013690f833900b61434272852b0112021c91087210d5e3afc4a38137209e4da49c08371009900ee398802b8e4e143427d800f07961b4402d80890022083c32f86c5005e1fac2fc85dd01360c7c0c485270dc21314407835924be4b0c7e489e90d32493c75f89c90aa63b12010c7270a1a003c1e586d100b6004401086c5005e188c17e818903a50086146800f0796004444586d1023e1c9c286828d00220354311802b0f2e00846f383c1029e3672015c3470c3e07142398f5e80431e5c6f58de70d7e37ca007c05b01120084266828d0e4e1b4415283d709162ae428684350f0616749038347001e021434c905103ce0a5c062402180b600ac219803b243e04ec3588021099e1a4c13380650896470c3aa83d709da11cc959809102da0e9c1f785c301ea024c1b881a106a214e42ed40218056016c01d921f0d6204ec219802100a207142f583470c9a448c3948f6080a31ac42398051146a3d82028c6b10bd500ee015805b0d8610cc010805100c20714239803b0c46035418187971bdd00ee0158061038a0cec0448087099e1a4c03282a500761684237839480c30144015805b0d8610cc010806100c6099c032845b0c3e068c0a440638c46035418180d680c30144015805b0d8610cc04880650c46092a028c02b08664fa408f826700ca11bc048402b80220b74015802100b632149998417083201443638027099e00bc02cc12d0499009e013801080a32234008402b8042004401583890c9a3cf2015c01105ba016c363802b006b12fc107802f1f2e04b416c402180423ce2015c4cf004f026c00c83e6804300ac01380211e9e105c50a8473009e1ac41a2869f1c9d008602d80270d86008401580df0276013c90f845b01220fac03280d50c46362478b8fb10b4e0162013c0110c164cca010c05b002200849d48027041e1b1420b84191f66361c22d819b1c95009e01094bd0a9a021c0ea93a900b6022401a86c3243e06fc028806106e6009c1a380cd096e289a013c5570a9a0224043861b0d8202ac013846880c30d6c53d837480a352f402d86c3010e075490f8b0306b615647c1845b02720ae400d9001179e1a5434d8001019500d604381d52752004416e885f1f6612347258f83057237a40ac8f7a804300849d185bf006a014417d813b0df2071434a834701c61fd4727405181ca1bf40e2851b27ce1a5407a80cd0e3603ca01ac05b041e1b1417d84170a263dea010c0210057182c1074021809e00440108029868e0e22010c011009e00a40108c8480530d7c524816d03a2013c02d801123461c3c8ab82650bfe222a010c25d0021005e02a91d6802b03fc05283da8023005c00a802901be32f40438011078e46341e691cd1cf239fc1448249125603d46834011805232f402d80111cf600d46fd8061005639fc2c1865922e23a1c39987a320921e6c3ad80208057014473e80351bf639ec0148cbd00b600442cf8ef10f461d6c01585d30caa09c431d8e870b76008602a80211cdd00ae73d859f0b8a00d46fd806101be0a2474184170055014673d80351bf601840148cbd002a0f441ea8e791cfe014414e812f068a457420c80ec80a3)))) (q (q (ReplayFast.packedGroup 6 0x135c127822c80334634001835f108a43ec2de80f0802f001400b40098012001423384bf1772044a007c0190326003a00cc00512362ee44984011800a0954008839c802f0bec2898548800f001428484491f95000e00280d9000e000c00c80170a1a23841ad84db0722435200bc005000e006400b800301b2001436284cf003a501c86a83d50af612ec9d9401d800a136c47f85aa8033133400b4003802e000c28584cd0031000e0028003000e1b1400b84cf0eda07cc00e88ff027638b40a18490803b001400386c50eda005c1be84cf023e0be406a862306b650ac00e876b276609ca00ec0050d8a0df406c90d50b0a37d200cc005000e000c0f986c506fa036400c82f906b650ac05990d5020900660028007000607cc00b869f0d8a133c47f86b10276006408884911c550066002813b0d6207cc34f88068007001400386c506fa005c06c850d0e0a238437b83f70eda0d6c10d903905f21ac40d2828b0b960e445738049086643541e890bf0006240c48689130dce387c0f1862a800f001414880050032005c26784b301b2083c6a4801d000e0304266825480331b1c7444017800a03641078541002e195c00c8014803b001406480bf0f3d006600285410d8a0a4200bc0050a821b1c362820f0522001406c8e7d1a92005420c849d1cf612fc09485b904aa3a1432286d1273900566a4841b1d05004e00280130755004600282fb0a261ac409d876701061512007cb07183228da004c005131a24bc7388922800f00144c6891b148228dc0c983492669001600280070012003c2ad86c50fee127402d871f00ea02041e7812729ad003e008800f0136001c10780050c4a005429584cd051a1c9c16d82a5005e1f4427184e5063e062429383e31fba497c40f826b13d23f544e48427248e3fa419b40158022003c04d8007002a062400f86c700310056008800f07ce026a007c011000e083c32380050c4a037c26786d1005e0b7425f812d0d3e0d6412684890bf215546d84009800e0014312801101fe03ec02d80b90d8a002426786d1005e016416e4009800e03fc02d86c5002200243e88c85000a195c363865501f6419c04d8027098a133478292070ac1002600380ff00b61b14363828d0476009a003c0050022001c07f805b00121b0c320900f01e6099c027828d00ae402409d87891c56050c0234009800e002407f40078022001c002900f013e222c0084009800a403c3208011190a015c4454007800a1904806900f0df2099c1ae804f038a40243478007010e03d49d39219198a0ed410090d1179e0be4146805728da04ec5738111008e38aa003c0050c82013c8079009038a001c15280090a560a342c884aa801304ec2ea4007800a1904027900f2012133409d8ae70c65001600780fd000a0a1407f808d033211bc00880070e2e0054267811c800f001c0028472800f003c07f8009012e03f40468005050a06642378006802b02540a583868013003c07e80ff011a001406e807100120054a6b828d0a8600b200ac20f001e03f407f808d000a03740388199002200740558015099e1b4416e8131082e00d200ac00f01fa03fc046800501ba01c414281d7099a009a004c0111116003c07e80ff011a001406e8071050a06642378543000f04740ab4005800a00841af8029099a002400780fd01a204e4130822d002a03fc42480170022001c32e8c850bf24ccc9b88024800f00841af8009000a133400780fd01a204e40bc82610382005c18380cd00520f242c1802b03be001c107879a805732140084009800a13340148021002e003c07e80d1002200ec3188009041e105c01583071c5e052c674402b80420d7c014800f01fa03dc12381d1000a0344266803b002a005c00485cd04b2083c07f80110fde32142fc8025a676001a004c011009a3212002c02900420d7c00b800f01fa034407f80110a821d540198043048e00ac0e88c85004a14c43f7933b0ffa01148fa8009000a00e2004c5cd088e1aa401d8008808b003c0148098808700a4010800f01fa026407b402b8052005c0078307005500ce2a0802900420d7c00780fd006603dc123806f0b6a4122014c01705fa01142a08029002e003c07e80d101fe02340088c8500a2009402a849f0f4e0f143e5804303ad015600b800f01fa034407f808d005201142a0802100a200943aa82a525fe1ddc29587270da20d3c39b84ab09ca459c3c585cd0d55014602883e10eea4122028c7cb25d101160148021002e003c07e80d1099a133c01d8015008a0bf40088c85009a172c32c81a5004d0116007801700223214022804d800a222a022c4cf099a19843638026808700b40024015802e003c00a802480770d7c820904304de0c745d240298022003c07f80210572005c0149333099a0b74267809b01d2049401684b1071100b622180268053005c00780ff01fa212401082b9006600943aa8011057a50f401485cb0b9a111c17e933b190a112c15894928053005c008800f0bee0e22012c0110cbe00a2010c025002e00b44c28011004a005c0108513266600ec16e851f097e04ec2e2812f0d46388c267809b14ca4ac201dc0170e6100b60088389266600b4146887e805b00440c489e90256003c07e80b905ba04ec25f87511c46133c04d402b813206aa012c021002e003c07e80d126560bec28985cd01fe) (q (ReplayFast.packedGroup 6 0x10942668033003a34a2003cb8500721de42628e7d099a0122000c001000d00160028030803b027400e400380061d0a02dc00509010166002901480af000c3f940558002113a029c005191901460029396809f00143ee404d800a30e2025c00504a9012600281f2808f000c151801c808b001463c4043800a43b201fc0db003900ee9d7801c8073061c00e4035800a022a019c005016500be001863a805b000c30f402b81060072014c003144d009e0018992804b000429f401f8006001400086de803b000c0028d1100021cac002801d099a244c00f92a9104e1e348a48902803f001400e836305210076002801d003e0a344898021099e2594264892280430004395401f80021cac0008005099e1d2400f82f312a6188c002811f0175007e0018005122e17940008749000a133c90f89530c46007c458811f12d636bc1ea816302b9007e0028628803b001448480010006001428589170e561c9c34984b312261494612939910421c94562893280330004349401780060ea200ac0030541003e266821e8003001400e801f001e000c48b8001002a005c01f802111fe0064267896b023e37c2010c0050006007c48b8015007e14ac00e80010a6a18bc05e8005002a00740018917007e000431784bf120645c40b4401f800a0054001801e80030014807802105ce00044814021800a005400fc6e9085a420a00ec005002a14ac1a98912802b001400b852b002a07cc19e801d06b630e41bd401d8a5600265738008802b000c00a40198a561a7c25f82be802b007409280150042007c31b8018803f14d400f4021800a005448b8627160e249a00fc0050a5624b46ab81251d8e18dc251892708323aba00ec005002a245c295801d0a6a38b409689270c4e1a7c0b28ec6803b2c1c00cc005002a245c29589270c4e1a7c25f826c802b14ac00a812d001e006429a801d003e3a1c216805e803f00142958813085a007c06c842f0f9e354a00fc017085a23fc937852b017a130c0dd8e5c803b14ac542869f1d0e204c05e91711d8e193475e4019802a14ac096869f1d0e204c05e8019150a12fc8b882ac803314ac34f8e871026005409284bf1d6a01ec20d8ea50a323532007c52b001d0056002852b002a24b4a03852b0015005600a8334802f001400b852b04aa004c58340178006001400b852b04aa1edc00282911831005e0028900802b14d47164013800a0a42008c3331c5a053c0a58cf8801f1a7c004c2350d620852001c0090d8a003c1d68002801f002436288ff001e083c0098015002e004405f81351319005e00785d08023001400486c511fe004c00b800f00221bdc31180831ae23764671401780121b1447f800f00221bdc06a401580121b1447f800f00221bdc311811f01aa3742009c005001e002400886f70d8a3d92008c005002a004400486c5001e005c47f811f12d6004c31188b2802f000c00486c507590056002800300120d7436280b3016207ec63b8457081e331486b82448027000ca028008802300243629439000a00243628dd91099003e04b8009800a00241488e88801700148768abe8013001400a82910012002c00784cd051a1b440d6804b0f99003e002800b00120a44363801500060954009801100320f7c1ed84cf002e073c0e8801d23de02f481b801f204a317c007401f8236317c14b401d800a00440018017039e002c00a800900320f6c1af8255052204e411c800fa226003a00bc00b002a0024008801907be133c009825b00060d7c36390fb0592003405b80bd206e51fa008c00b0021004e002800b00120a4400a801307be0f8400c917926ce06a2009c0050016002414886c7099e004a005c00500120a44876800b157e007400b8294803b00140058255052211f200bc00500060d7c8f78bc11626460c33586a68017001487680090522005429584cd000e4a04887806700e6005a004c005003e002c146825505fa0bec16982910d8e000c5fa8bf31fd200742678008803f0014005800305f60d7c17e8291003e07ec3078bf32075007e002800b051a0954148800f010632f40028dd92766435200ec00500160a3412a800f0002156417e82fb04b6000c1af8291002a1d54395934b0ed20074232819521920f7a00ec005002a0bec14882bb2149002e00282d305221b1c00a820f001602cc00e8509099e1b4415282550372003c00f8083004208cc5c688d88043001426785091a1a340c64481e31f9a4054682401f800a242ca3a82ec803b001400582910d8e007c3d289008017001417e82fb0006221c00e8fe90016006c0ee401f800a02cc00f8dd91915007e002907c803b000c17d818f05f9005e0028015234a0f7a00ac005003e196400a801d00e2173400182911b7e435c11381bd002d007e00a801d0ebe24fa00ec005002a0f341e283c900060a442a087550cae19643bb8249280e243403b87e91182411c0594015800a083c1488015003a195c7444015800a00541ea84cd0022133c14885cd0b9609640018dbf217624b408e884702363fa40de910311d2005e32c84b4802b001414885cd041e000c2a08657002a00746ec8dbf21760f6423580af0ff20d7c00b401d85be13046a94015800a150432b8291041e005400285410cb2195c10780031bb236fc1ec8227101a119c0e48417041a014a00cc00500060d7c8c68019125a) (ReplayFast.packedGroup 4 0x1922006c003131a1314003800107ee013c022803d00b6014c02c806b058e002426684ad051a0d5c02a87d7002a015c0618649008e360a000c00d099a010c0009281001a1334000801d002e001c00d90370b260b849d6401b87d2003200bc00d003a001c00b85090eda1b0c001801d160619ac63a871d005e1d841a38026801b007400d8301001a133c19680068037001c00e86b10cd6460c00582c6801b001c00e86b10cd6005c0069183058d0036003801d002e0ce4358835b0cd62afc006806705823e0c15e801b02f2197447b93690d860dda00bd301002d007600e800b0032001c00e8009105a188c28686c30049007600c801d099a0144014cebf0e4d0076003835b07d23f1c31140178c46480419e86c30245004e0018026800f00640098003131a001c00b8995130e3f9440d40178006134a003c003130e004c60c83e90095000e00e80390006001c01f8028800f00e45834003806e000c00380390dba119c2f48b071d020124146802c8007001c36e8039002e27ec1a58bb900060a340254017807200dc0188039006e03ac4f6866f1346005c9c140079436001c019803708ce00e401d8747139900ce1f48a1510f62c1a018c03b1399001e003801d142a21ec4bb89fa803b133400f4007840e006400386c3142600e43bc84c5142a))) (q (ReplayFast.packedGroup 3 0x44000c0190086001c000800d001e00145fe8009278e133401440058006001c00083f7001a004c0a0801507aa1334002800b002e171c00e40179c9a3aec0a18dea801f000c003800107ee0034009800f00360f5400b81410042171c7a840218006001c00083f7001e005c002801d8ba2008a00bc00d001e000400b8006803700040038015002f2ff400440158006001c4c684c500020fdc00a400f8006001c006898d098a00041fb84cd001e00560a081351bcd003e0218007001a00045fe93c70672005402087bb04be003c3574015802a010c9e384cd006a01ac1ab85b70042000c4c684c5000e00041fb801300ae) (q (ReplayFast.packedGroup 2 0xc003800500161334368898d098a003490f8faa8017001c002921f0011001608f86d10006001402684bf000e1b0c08880230056047c267800a801b054c005c00119b50016002877d023d0016002800b000e0bcc004400b800e00143be93ff21ee4f9c1b78008800b1df400393ff000a23fc8264005899a) (ReplayFast.packedGroup 1 0xf84cd00120064003921f000626340058003000a00044be802b1929002e0018134800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34324 : (runProg 6 (evenMask 217) (s34324,get4 s34324 0) p34324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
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
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h40 h60 h63 h64 h76 h78 h79 h80 h84 h88 h100 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34324 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1968,(R Z6336 u80 80),Z1968,Z1968⟩,⟨Z2769,(R Z7300 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z4167 u14 14) u78 78),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1343,(R (R Z5286 u79 79) u103 103),Z1343,Z1343⟩,⟨Z2188,Z6694,Z2188,Z2188⟩,⟨Z2978,(R (R (R Z7429 u24 24) u80 80) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4751 u14 14) u78 78) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),(R Z5486 u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),(R (R Z6920 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7568 u24 24) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z747,(R (R (R Z5059 u14 14) u78 78) u79 79),Z747,Z747⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5817 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2532 49),Z7153,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3613,(R Z7722 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1141,(R (R Z5174 u14 14) u78 78),Z1141,Z1141⟩,⟨Z2003,Z6440,Z2003,Z2003⟩,⟨Z2785,(R (R Z7334 u24 24) u88 88),Z2785,Z2785⟩⟩,⟨⟨Z276,(R (R Z4224 u79 79) u103 103),Z276,Z276⟩,⟨Z1370,(R Z5334 u84 84),Z1370,Z1370⟩,⟨Z2224,Z6762,Z2224,Z2224⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7449 u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4772 u79 79),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1495 93),(R Z5562 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6994,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3328,(R (R Z7637 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u100 Z1749 100),Z5996,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2579 49),(R Z7187 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3649,Z7819,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4027,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R (R Z5206 u79 79) u84 84),Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R (R Z6482 u24 24) u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2837 u103 103) u127 127),Z7366,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z310,Z4364,Z310,Z310⟩,⟨Z1402,(R Z5369 u84 84),Z1402,Z1402⟩,⟨(R u60 Z2254 60),(R Z6784 u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3061 60),(R (R Z7482 u64 64) u80 80),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z564 u79 79),Z4813,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1533 93),Z5636,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z7064,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3462,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z934,(R (R Z5098 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1817 u103 103),(R Z6112 u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2617 113),Z7220,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4137 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1292 93),(R Z5245 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6592,Z2156,Z2156⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7402 u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z354,(R Z4590 u103 103),Z354,Z354⟩,⟨(R u12 Z1425 12),(R Z5408 u84 84),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2315 109),(R (R Z6825 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7511 u24 24) u64 64) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z581 12),Z4847,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5700,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2516 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3531,(R (R Z7683 u24 24) u88 88),Z3531,Z3531⟩⟩,⟨⟨Z992,(R (R Z5121 u14 14) u78 78),Z992,Z992⟩,⟨(R (R u100 Z1870 100) u104 104),Z6240,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨Z2738,Z7272,Z2738,Z2738⟩,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R Z5158 u14 14) u78 78),Z1101,Z1101⟩,⟨(R Z1973 u104 104),(R (R Z6348 u64 64) u80 80),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2773,(R Z7305 u80 80),Z2773,Z2773⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4172 u14 14) u78 78),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1348,(R Z5294 u79 79),Z1348,Z1348⟩,⟨Z2199,(R Z6716 u80 80),Z2199,Z2199⟩,⟨Z2990,(R (R (R (R Z7433 u24 24) u64 64) u80 80) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4756 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5516,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2356 109),(R Z6935 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3306,(R (R Z7573 u24 24) u88 88),Z3306,Z3306⟩⟩,⟨⟨(R u12 Z783 12),(R (R (R Z5064 u14 14) u78 78) u79 79),(R u12 Z783 12),(R u12 Z783 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5826 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2552 113),Z7160,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3617,Z7757,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3978 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),(R (R Z5181 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2038 40),(R (R Z6454 u24 24) u88 88),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u63 Z2796 63),(R (R Z7339 u24 24) u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z286,(R Z4248 u79 79),Z286,Z286⟩,⟨Z1384,(R Z5341 u84 84),Z1384,Z1384⟩,⟨Z2237,Z6768,Z2237,Z2237⟩,⟨Z3041,(R Z7456 u80 80),Z3041,Z3041⟩⟩,⟨⟨(R u12 Z517 12),(R Z4777 u79 79),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1499 93),Z5573,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7021 u64 64),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3339,(R (R Z7641 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨Z894,(R (R (R Z5083 u14 14) u78 78) u84 84),Z894,Z894⟩,⟨(R u100 Z1753 100),Z6016,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2589 49),(R Z7195 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3690,(R Z7829 u64 64),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1197 u88 88),(R Z5217 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2110 109),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2841,Z7381,Z2841,Z2841⟩⟩,⟨⟨Z320,Z4442,Z320,Z320⟩,⟨Z1408,(R Z5385 u84 84),Z1408,Z1408⟩,⟨Z2269,(R Z6789 u80 80),Z2269,Z2269⟩,⟨(R u60 Z3068 60),(R (R Z7487 u64 64) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u12 Z569 12),Z4819,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1555 29),Z5657,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2495 49),(R (R (R Z7070 u24 24) u80 80) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3467,(R (R Z7671 u24 24) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z959,(R (R Z5104 u14 14) u78 78),Z959,Z959⟩,⟨(R u100 Z1852 100),Z6136,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R Z2651 u36 36),(R (R Z7231 u24 24) u88 88),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4146 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R Z5251 u79 79),Z1307,Z1307⟩,⟨Z2164,Z6644,Z2164,Z2164⟩,⟨(R u49 Z2907 49),(R Z7408 u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u40 Z362 40),Z4608,(R u40 Z362 40),(R u40 Z362 40)⟩,⟨(R u60 (R u12 Z1429 12) 60),Z5434,(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2319 109),Z6830,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3183 u61 61),Z7519,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4868 u103 103),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1629 u64 64),(R Z5727 u103 103),(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u113 Z2520 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3563,Z7690,Z3563,Z3563⟩⟩,⟨⟨Z999,(R (R Z5127 u14 14) u78 78),Z999,Z999⟩,⟨(R Z1920 u103 103),Z6284,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2749,Z7279,Z2749,Z2749⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1117 u24 24),(R (R Z5163 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z1978 40),Z6374,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2777,Z7311,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4182 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1354,(R Z5308 u79 79),Z1354,Z1354⟩,⟨Z2211,Z6748,Z2211,Z2211⟩,⟨(R Z2994 u124 124),(R Z7438 u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z459,(R (R Z4761 u14 14) u78 78),Z459,Z459⟩,⟨(R u93 Z1487 93),Z5535,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R (R Z6945 u64 64) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R (R Z3313 u124 124) u127 127),(R (R (R Z7577 u24 24) u64 64) u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z787,(R (R (R Z5068 u14 14) u78 78) u79 79),Z787,Z787⟩,⟨Z1712,Z5864,Z1712,Z1712⟩,⟨(R u113 Z2556 113),(R (R Z7176 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3632,(R Z7767 u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3991,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1167,(R (R Z5194 u79 79) u84 84),Z1167,Z1167⟩,⟨(R u40 Z2045 40),(R (R Z6466 u24 24) u88 88),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u63 Z2805 63),Z7346,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4282 u84 84) u103 103),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1390,(R Z5352 u84 84),Z1390,Z1390⟩,⟨Z2241,Z6775,Z2241,Z2241⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7468 u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z531,(R Z4788 u84 84),Z531,Z531⟩,⟨(R u29 Z1504 29),Z5602,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u40 Z2453 40),Z7027,(R u40 Z2453 40),(R u40 Z2453 40)⟩,⟨Z3353,(R (R Z7648 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨Z907,(R (R Z5089 u14 14) u78 78),Z907,Z907⟩,⟨Z1765,Z6052,Z1765,Z1765⟩,⟨(R u113 Z2603 113),(R Z7200 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3706,Z7837,Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4125 u14 14) u78 78) u84 84),Z88,Z88⟩,⟨Z1254,(R (R Z5227 u79 79) u103 103),Z1254,Z1254⟩,⟨(R u109 Z2122 109),Z6520,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z2862 u24 24) u64 64),Z7388,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z332,Z4492,Z332,Z332⟩,⟨Z1412,(R (R Z5392 u84 84) u103 103),Z1412,Z1412⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z6794 u24 24) u88 88),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3076 60),(R (R Z7502 u24 24) u88 88),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4830 u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1565 29),Z5678,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),(R Z7077 u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R (R Z7675 u24 24) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z980,(R (R Z5109 u14 14) u78 78),Z980,Z980⟩,⟨(R u100 Z1859 100),(R Z6174 u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2682 49),(R (R Z7235 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4156 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,(R (R Z5260 u79 79) u103 103),Z1327,Z1327⟩,⟨Z2177,Z6664,Z2177,Z2177⟩,⟨(R u113 Z2934 113),(R Z7412 u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u40 Z371 40),(R Z4633 u103 103),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z5445,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2323 109),Z6837,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3199,Z7533,Z3199,Z3199⟩⟩,⟨⟨(R u12 Z591 12),(R Z4878 u103 103),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1639,Z5734,Z1639,Z1639⟩,⟨(R u49 Z2524 49),(R (R Z7115 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3572,Z7703,Z3572,Z3572⟩⟩,⟨⟨Z1009,(R (R Z5132 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u40 Z1936 40),(R Z6296 u80 80),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2754,(R Z7289 u64 64),Z2754,Z2754⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R (R (R Z5168 u14 14) u78 78) u103 103),Z1131,Z1131⟩,⟨(R u40 Z1984 40),Z6422,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2781,(R Z7319 u64 64),Z2781,Z2781⟩⟩,⟨⟨Z247,(R (R Z4192 u79 79) u84 84),Z247,Z247⟩,⟨Z1358,(R Z5325 u84 84),Z1358,Z1358⟩,⟨Z2215,Z6757,Z2215,Z2215⟩,⟨Z2999,(R Z7442 u80 80),Z2999,Z2999⟩⟩,⟨⟨Z505,(R (R Z4766 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1491 93),Z5555,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2384 45),(R (R Z6976 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,(R Z7632 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1734 u36 36),(R Z5970 u80 80),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2575,Z7183,Z2575,Z2575⟩,⟨Z3641,Z7780,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4003,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1187,(R (R (R Z5200 u79 79) u84 84) u103 103),Z1187,Z1187⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R Z6474 u24 24) u88 88),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z2820,Z7360,Z2820,Z2820⟩⟩,⟨⟨Z300,Z4334,Z300,Z300⟩,⟨Z1394,(R Z5358 u84 84),Z1394,Z1394⟩,⟨(R u12 Z2246 12),(R Z6779 u80 80),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u60 Z3054 60),(R (R Z7473 u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4804,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u93 Z1527 93),(R Z5627 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u104 104),(R (R Z7056 u24 24) u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3385,(R (R Z7654 u24 24) u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5094 u14 14) u78 78) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1789 u36 36),Z6080,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2613 113),Z7208,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3716,(R Z7845 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4130 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1278,(R Z5233 u79 79),Z1278,Z1278⟩,⟨Z2145,Z6560,Z2145,Z2145⟩,⟨Z2877,(R Z7397 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4534,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u60 Z1420 60),(R Z5399 u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2306 45),(R (R Z6820 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7507 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z577 12),Z4838,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5683 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2512 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,(R (R Z7679 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5116 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R u100 Z1866 100) u104 104),Z6212,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u113 Z2719 113),Z7242,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3764⟩⟩,⟨⟨⟨Z139,(R (R Z4162 u14 14) u78 78),Z139,Z139⟩,⟨Z1335,(R Z5266 u79 79),Z1335,Z1335⟩,⟨Z2184,Z6680,Z2184,Z2184⟩,⟨(R u60 Z2958 60),(R (R (R Z7424 u24 24) u80 80) u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4666,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5476,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2328 109),(R Z6868 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R Z7563 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4896,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1655 u80 80),Z5797,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2528 49),Z7124,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3591,Z7716,Z3591,Z3591⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5139 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1956,(R Z6316 u80 80),Z1956,Z1956⟩,⟨Z2762,(R Z7293 u80 80),Z2762,Z2762⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z6338 u80 80),Z1969,Z1969⟩,⟨Z2770,(R Z7301 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z158 12),(R (R Z4168 u14 14) u78 78),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1344,(R (R Z5287 u79 79) u103 103),Z1344,Z1344⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,⟨Z2979,(R (R (R Z7430 u24 24) u80 80) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1473 29),Z5489,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2334 45),(R Z6932 u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7569 u24 24) u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z748,(R (R (R Z5060 u14 14) u78 78) u79 79),Z748,Z748⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5819 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2549 113),Z7154,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3614,Z7730,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),(R (R Z5176 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2032 40),Z6444,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2786,(R (R Z7336 u24 24) u88 88),Z2786,Z2786⟩⟩,⟨⟨Z277,(R Z4232 u79 79),Z277,Z277⟩,⟨Z1380,(R Z5335 u84 84),Z1380,Z1380⟩,⟨Z2233,(R Z6763 u64 64),Z2233,Z2233⟩,⟨(R u60 Z3009 60),(R (R Z7452 u64 64) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4773 u79 79),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1496 93),(R Z5564 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2395 45),Z6995,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3331,(R (R Z7638 u24 24) u88 88),Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u100 Z1750 100),Z6002,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2586 49),(R (R (R Z7190 u24 24) u80 80) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3651,Z7820,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4028,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,(R Z5213 u79 79),Z1194,Z1194⟩,⟨(R u45 Z2089 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2838 u103 103) u127 127),Z7377,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z314,Z4386,Z314,Z314⟩,⟨Z1403,(R (R Z5382 u84 84) u103 103),Z1403,Z1403⟩,⟨(R u12 Z2255 12),(R Z6786 u80 80),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u60 Z3062 60),(R Z7483 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u12 Z566 12),Z4814,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u93 Z1535 93),Z5641,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z7066,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3463,(R (R Z7667 u24 24) u88 88),Z3463,Z3463⟩⟩,⟨⟨Z936,(R (R Z5100 u14 14) u78 78),Z936,Z936⟩,⟨(R u100 Z1846 100),(R (R Z6122 u24 24) u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2626,(R (R Z7227 u24 24) u88 88),Z2626,Z2626⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4138 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1293 93),(R Z5247 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2159,Z6630,Z2159,Z2159⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7404 u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z355,(R Z4592 u103 103),Z355,Z355⟩,⟨(R u60 Z1426 60),(R Z5410 u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),(R (R Z6826 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7513,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z582 12),(R Z4851 u103 103),(R u12 Z582 12),(R u12 Z582 12)⟩,⟨Z1606,(R Z5717 u103 103),Z1606,Z1606⟩,⟨(R u113 Z2517 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3538,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3538,Z3538⟩⟩,⟨⟨Z993,(R (R Z5122 u14 14) u78 78),Z993,Z993⟩,⟨(R u45 Z1873 45),(R (R Z6246 u24 24) u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2742,Z7273,Z2742,Z2742⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1112,(R (R Z5159 u14 14) u78 78),Z1112,Z1112⟩,⟨(R Z1974 u104 104),(R (R Z6354 u24 24) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2774,(R (R Z7306 u64 64) u80 80),Z2774,Z2774⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4174 u14 14) u78 78),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1349,(R Z5296 u79 79),Z1349,Z1349⟩,⟨Z2204,(R (R Z6719 u24 24) u88 88),Z2204,Z2204⟩,⟨Z2991,(R Z7434 u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4757 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1484 93),(R Z5524 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2357 109),(R Z6936 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3310,(R (R Z7574 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨(R u12 Z784 12),(R (R (R (R Z5065 u14 14) u78 78) u79 79) u103 103),(R u12 Z784 12),(R u12 Z784 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5841,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2553 113),(R Z7169 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3618,(R Z7758 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3980 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1146,(R (R Z5183 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u40 Z2039 40),(R (R Z6456 u24 24) u88 88),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u63 Z2801 63),(R (R Z7341 u24 24) u88 88),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z289,(R Z4262 u84 84),Z289,Z289⟩,⟨Z1385,(R Z5345 u84 84),Z1385,Z1385⟩,⟨Z2238,Z6770,Z2238,Z2238⟩,⟨Z3045,(R Z7457 u80 80),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z518 12),(R Z4779 u79 79),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1500,Z5587,Z1500,Z1500⟩,⟨(R u109 Z2409 109),Z7022,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3341,(R (R (R Z7642 u24 24) u64 64) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z900,(R (R (R Z5084 u14 14) u78 78) u84 84),Z900,Z900⟩,⟨Z1755,Z6020,Z1755,Z1755⟩,⟨(R u49 Z2590 49),(R Z7197 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3691,Z7830,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4122 u14 14) u78 78) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1198 u88 88),(R Z5218 u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2115 109),(R (R (R Z6492 u24 24) u64 64) u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2843 40),Z7384,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z322,Z4462,Z322,Z322⟩,⟨Z1409,(R Z5386 u84 84),Z1409,Z1409⟩,⟨(R u100 Z2270 100),(R Z6790 u80 80),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u60 Z3072 60),(R (R Z7488 u64 64) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z570 12),Z4821,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u29 Z1556 29),Z5658,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2505 49),(R Z7073 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,(R (R (R Z7672 u24 24) u64 64) u88 88),Z3488,Z3488⟩⟩,⟨⟨Z960,(R (R Z5106 u14 14) u78 78),Z960,Z960⟩,⟨(R u100 Z1853 100),Z6154,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2660 100),(R (R Z7232 u24 24) u88 88),(R u100 Z2660 100),(R u100 Z2660 100)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4147 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1316,(R Z5253 u79 79),Z1316,Z1316⟩,⟨Z2165,Z6648,Z2165,Z2165⟩,⟨(R u113 Z2921 113),(R Z7409 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z364,Z4616,Z364,Z364⟩,⟨(R u12 Z1430 12),Z5438,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2320 109),Z6832,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3195,Z7520,Z3195,Z3195⟩⟩,⟨⟨(R u12 Z586 12),Z4872,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R (R Z1630 u24 24) u64 64),(R Z5728 u103 103),(R (R Z1630 u24 24) u64 64),(R (R Z1630 u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,Z7694,Z3564,Z3564⟩⟩,⟨⟨Z1003,(R (R Z5129 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1924,Z6286,Z1924,Z1924⟩,⟨Z2750,Z7280,Z2750,Z2750⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z5165 u14 14) u78 78) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u40 Z1980 40),Z6390,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2778,Z7313,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4183 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z5318 u84 84),Z1355,Z1355⟩,⟨Z2212,(R Z6749 u80 80),Z2212,Z2212⟩,⟨(R Z2995 u124 124),(R Z7439 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z469,(R (R Z4762 u14 14) u78 78),Z469,Z469⟩,⟨(R u93 Z1488 93),Z5537,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2363 109),(R (R Z6947 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7581,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z794 12),(R (R (R Z5069 u14 14) u78 78) u79 79),(R u12 Z794 12),(R u12 Z794 12)⟩,⟨Z1729,Z5942,Z1729,Z1729⟩,⟨(R u113 Z2557 113),Z7177,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3633,Z7776,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3995,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1170 u24 24),(R (R Z5195 u79 79) u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u40 Z2046 40),(R (R Z6468 u24 24) u88 88),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u63 Z2807 63),Z7349,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4284 u84 84) u103 103),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1391,(R Z5354 u84 84),Z1391,Z1391⟩,⟨Z2242,Z6776,Z2242,Z2242⟩,⟨(R Z3049 u124 124),(R Z7469 u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z554,(R Z4792 u84 84),Z554,Z554⟩,⟨(R u29 Z1505 29),Z5606,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2458 u64 64),(R Z7030 u64 64),(R Z2458 u64 64),(R Z2458 u64 64)⟩,⟨Z3357,(R (R Z7650 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨Z908,(R (R Z5090 u14 14) u78 78),Z908,Z908⟩,⟨(R Z1786 u36 36),(R (R Z6054 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2604 113),(R (R Z7201 u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3707,Z7838,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),(R Z5228 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6524,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2867,(R Z7391 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z347 u79 79),Z4520,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1413,(R (R Z5393 u84 84) u103 103),Z1413,Z1413⟩,⟨(R u45 Z2297 45),(R (R Z6806 u24 24) u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7503 u24 24) u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u12 Z574 12),Z4831,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5680 u103 103),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2509 113),(R Z7078 u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R (R Z7676 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨Z981,(R (R Z5110 u14 14) u78 78),Z981,Z981⟩,⟨(R u100 Z1860 100),Z6178,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2708 113),(R (R Z7236 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4157 u14 14) u78 78) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1329,(R Z5261 u79 79),Z1329,Z1329⟩,⟨Z2178,Z6668,Z2178,Z2178⟩,⟨Z2942,(R Z7417 u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z374 u24 24),(R Z4636 u103 103),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1440,Z5448,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6849,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3206,(R Z7551 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z618,(R Z4879 u103 103),Z618,Z618⟩,⟨Z1645,Z5736,Z1645,Z1645⟩,⟨(R u49 Z2525 49),(R (R Z7116 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,Z7712,Z3575,Z3575⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z5133 u14 14) u78 78),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u40 Z1937 40),(R (R (R Z6302 u24 24) u80 80) u88 88),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2756,Z7290,Z2756,Z2756⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1138,Z1138⟩,⟨(R u40 Z1987 40),Z6428,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2782,(R (R Z7320 u24 24) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z250,(R Z4198 u79 79),Z250,Z250⟩,⟨Z1359,(R Z5329 u84 84),Z1359,Z1359⟩,⟨Z2219,Z6759,Z2219,Z2219⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7443 u64 64) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4768 u79 79) u84 84),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),(R Z5559 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6977 u24 24) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3320,(R (R Z7633 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1735 u36 36),(R (R Z5982 u24 24) u88 88),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2576 49),Z7184,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3642,Z7785,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1190,(R (R Z5202 u79 79) u84 84),Z1190,Z1190⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z6476 u24 24) u88 88),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R (R Z2834 u103 103) u127 127),Z7363,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z303,Z4336,Z303,Z303⟩,⟨Z1395,(R (R Z5365 u84 84) u103 103),Z1395,Z1395⟩,⟨(R u60 Z2248 60),(R Z6780 u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u60 Z3055 60),(R Z7476 u80 80),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4806,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u93 Z1528 93),(R Z5628 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7059,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3395,(R (R Z7655 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5095 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u100 Z1799 100),Z6092,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2614 113),(R Z7214 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3718,(R Z7847 u64 64),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4131 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1281 93),(R Z5235 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2146,Z6564,Z2146,Z2146⟩,⟨(R Z2887 u104 104),(R Z7398 u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4536,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u12 Z1421 12),(R Z5401 u84 84),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6822 u24 24) u88 88),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7508 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u12 Z578 12),Z4840,(R u12 Z578 12),(R u12 Z578 12)⟩,⟨(R u93 Z1580 93),Z5688,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2513 113),Z7088,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,(R (R Z7680 u24 24) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5118 u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6216,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2731,Z7245,Z2731,Z2731⟩,Z3765⟩⟩,⟨⟨⟨Z141,(R (R Z4163 u14 14) u78 78),Z141,Z141⟩,⟨Z1336,(R (R Z5277 u79 79) u103 103),Z1336,Z1336⟩,⟨Z2185,(R Z6688 u64 64),Z2185,Z2185⟩,⟨(R u60 Z2959 60),(R (R (R Z7425 u24 24) u80 80) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4680,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z5481 u103 103),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2329,(R Z6880 u64 64),Z2329,Z2329⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7565 u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4899,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5798,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2529 49),(R Z7127 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3593,Z7719,Z3593,Z3593⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R Z6326 u80 80),Z1957,Z1957⟩,⟨Z2763,(R (R (R Z7295 u24 24) u80 80) u88 88),Z2763,Z2763⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1091,(R (R Z5146 u14 14) u78 78),Z1091,Z1091⟩,⟨(R Z1971 u104 104),(R Z6340 u80 80),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2771,(R Z7302 u80 80),Z2771,Z2771⟩⟩,⟨⟨(R Z164 u36 36),(R (R Z4170 u14 14) u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1345,(R (R Z5288 u79 79) u103 103),Z1345,Z1345⟩,⟨Z2197,Z6704,Z2197,Z2197⟩,⟨Z2982,(R (R (R Z7431 u24 24) u80 80) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4754 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1475 29),Z5499,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2335 45),(R Z6933 u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3304,(R (R Z7571 u24 24) u88 88),Z3304,Z3304⟩⟩,⟨⟨Z750,(R (R (R Z5061 u14 14) u78 78) u79 79),Z750,Z750⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5821 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2550 113),Z7156,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3615,Z7749,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),(R (R Z5178 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2033 40),(R (R Z6450 u24 24) u88 88),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2787,(R (R Z7337 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z283,(R Z4234 u79 79),Z283,Z283⟩,⟨Z1382,(R Z5336 u84 84),Z1382,Z1382⟩,⟨Z2235,(R Z6764 u80 80),Z2235,Z2235⟩,⟨(R u63 Z3012 63),(R Z7454 u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z512,(R Z4775 u79 79),Z512,Z512⟩,⟨(R u93 Z1497 93),Z5566,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),(R Z7000 u64 64),(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3333,(R (R Z7639 u24 24) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u100 Z1751 100),Z6004,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2587 49),(R Z7191 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3684,Z7821,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4030,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1195 u88 88),(R (R Z5214 u79 79) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u45 Z2090 45),(R (R Z6486 u24 24) u88 88),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R (R Z2839 u103 103) u127 127),Z7378,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z315,Z4402,Z315,Z315⟩,⟨Z1406,(R Z5383 u84 84),Z1406,Z1406⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z6787 u80 80),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨(R u60 Z3066 60),(R Z7484 u80 80),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4815,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1553,Z5645,Z1553,Z1553⟩,⟨(R u49 Z2490 49),(R Z7068 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R (R Z7668 u24 24) u88 88),Z3464,Z3464⟩⟩,⟨⟨Z941,(R (R Z5102 u14 14) u78 78),Z941,Z941⟩,⟨(R u100 Z1847 100),(R (R Z6124 u24 24) u88 88),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2628,(R (R Z7228 u24 24) u88 88),Z2628,Z2628⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4140 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1299 93),(R Z5249 u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2160,Z6632,Z2160,Z2160⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z7405 u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u40 Z357 40),Z4596,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u12 Z1427 12),(R Z5413 u84 84),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2317 109),(R (R Z6827 u24 24) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7515,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z583 12),Z4852,(R u12 Z583 12),(R u12 Z583 12)⟩,⟨(R Z1627 u24 24),(R Z5725 u103 103),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2518 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3540,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3540,Z3540⟩⟩,⟨⟨Z997,(R (R Z5123 u14 14) u78 78),Z997,Z997⟩,⟨(R u109 Z1905 109),(R (R Z6248 u24 24) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,Z7274,Z2743,Z2743⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R (R Z5160 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1975,(R (R Z6356 u24 24) u88 88),Z1975,Z1975⟩,⟨Z2775,(R (R Z7308 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4175 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1352,(R Z5299 u79 79),Z1352,Z1352⟩,⟨Z2209,(R (R Z6736 u24 24) u88 88),Z2209,Z2209⟩,⟨Z2992,(R Z7435 u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4759 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1485 93),Z5527,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2358 109),(R Z6940 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R (R Z7575 u24 24) u88 88),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨Z785,(R (R (R Z5066 u14 14) u78 78) u79 79),Z785,Z785⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5845,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7172 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3619,Z7759,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2040 40),(R (R Z6458 u24 24) u88 88),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z2802 63),(R (R (R Z7342 u24 24) u64 64) u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z292,(R Z4277 u84 84),Z292,Z292⟩,⟨Z1388,(R Z5347 u84 84),Z1388,Z1388⟩,⟨Z2239,Z6772,Z2239,Z2239⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7459 u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4780 u79 79),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1501 29),Z5593,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2435,Z7025,Z2435,Z2435⟩,⟨Z3351,(R (R Z7646 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z901,(R (R (R Z5086 u14 14) u78 78) u84 84),Z901,Z901⟩,⟨Z1756,Z6024,Z1756,Z1756⟩,⟨(R u49 Z2591 49),(R Z7198 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3694,(R Z7831 u64 64),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4123 u14 14) u78 78) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1199 u88 88),(R Z5220 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2116 109),Z6496,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u40 Z2846 40),Z7385,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨Z325,Z4477,Z325,Z325⟩,⟨Z1410,(R Z5388 u84 84),Z1410,Z1410⟩,⟨(R u100 Z2273 100),(R Z6791 u80 80),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7489 u24 24) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u12 Z571 12),Z4822,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5674,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2506 113),(R Z7075 u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,(R (R Z7673 u24 24) u88 88),Z3489,Z3489⟩⟩,⟨⟨Z962,(R (R (R Z5107 u14 14) u78 78) u103 103),Z962,Z962⟩,⟨(R u100 Z1854 100),Z6156,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2666 100),(R (R Z7233 u24 24) u88 88),(R u100 Z2666 100),(R u100 Z2666 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4148 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R Z5254 u79 79),Z1321,Z1321⟩,⟨Z2174,Z6656,Z2174,Z2174⟩,⟨(R u113 Z2928 113),(R (R Z7410 u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4628 u103 103),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u60 Z1431 60),Z5439,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2321 109),Z6835,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3197,(R Z7530 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u12 Z588 12),Z4874,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R (R Z1631 u24 24) u64 64),Z5732,(R (R Z1631 u24 24) u64 64),(R (R Z1631 u24 24) u64 64)⟩,⟨Z2522,(R (R Z7113 u24 24) u88 88),Z2522,Z2522⟩,⟨Z3566,Z7698,Z3566,Z3566⟩⟩,⟨⟨Z1004,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1004,Z1004⟩,⟨(R u40 Z1925 40),Z6288,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2751,(R Z7282 u64 64),Z2751,Z2751⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1127,Z1127⟩,⟨(R u40 Z1982 40),(R (R Z6402 u24 24) u88 88),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2779,Z7314,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4184 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R Z5322 u84 84),Z1356,Z1356⟩,⟨Z2213,(R (R Z6752 u24 24) u88 88),Z2213,Z2213⟩,⟨(R Z2996 u124 124),(R Z7440 u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4763 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1489 93),Z5538,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,(R (R Z6973 u24 24) u88 88),Z2382,Z2382⟩,⟨(R Z3316 u124 124),Z7599,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u12 Z795 12),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u12 Z795 12),(R u12 Z795 12)⟩,⟨Z1730,Z5962,Z1730,Z1730⟩,⟨(R u113 Z2558 113),Z7179,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3635,Z7777,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1172 u24 24),(R (R Z5196 u79 79) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z2050 40),(R (R Z6470 u24 24) u88 88),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2810,Z7350,Z2810,Z2810⟩⟩,⟨⟨(R Z298 u78 78),(R Z4299 u84 84),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1392,(R (R Z5355 u84 84) u103 103),Z1392,Z1392⟩,⟨Z2243,Z6777,Z2243,Z2243⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7470 u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z558,(R Z4793 u84 84),Z558,Z558⟩,⟨(R u29 Z1507 29),Z5621,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,Z7039,Z2467,Z2467⟩,⟨Z3359,(R (R (R Z7651 u24 24) u64 64) u88 88),Z3359,Z3359⟩⟩,⟨⟨Z926,(R (R Z5091 u14 14) u78 78),Z926,Z926⟩,⟨(R Z1787 u36 36),(R (R Z6056 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2605 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3708,Z7840,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1260 29),(R Z5230 u79 79),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2133,Z6536,Z2133,Z2133⟩,⟨Z2868,Z7393,Z2868,Z2868⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4524 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨(R u12 Z1416 12),(R (R Z5395 u84 84) u103 103),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2298 45),(R (R Z6818 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7505 u24 24) u88 88),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u12 Z575 12),Z4833,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u29 Z1567 29),(R Z5681 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),(R Z7079 u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z5111 u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1864 100),(R (R Z6186 u24 24) u88 88),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2713 113),(R (R (R Z7237 u24 24) u64 64) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4159 u14 14) u78 78) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,(R Z5263 u79 79),Z1330,Z1330⟩,⟨Z2182,(R Z6672 u64 64),Z2182,Z2182⟩,⟨Z2946,(R (R Z7422 u64 64) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z380,(R Z4644 u103 103),Z380,Z380⟩,⟨(R (R Z1460 u76 76) u84 84),Z5449,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 Z2325 109),Z6865,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3207,Z7555,Z3207,Z3207⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4881 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5792 u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2526 49),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3577,Z7714,Z3577,Z3577⟩⟩,⟨⟨Z1042,(R (R Z5134 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u40 Z1940 40),(R (R (R Z6304 u24 24) u80 80) u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2758,(R Z7291 u64 64),Z2758,Z2758⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1139,(R (R Z5172 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1993,Z6432,Z1993,Z1993⟩,⟨Z2783,Z7325,Z2783,Z2783⟩⟩,⟨⟨Z263,(R Z4212 u79 79),Z263,Z263⟩,⟨Z1360,(R (R Z5332 u84 84) u103 103),Z1360,Z1360⟩,⟨Z2222,Z6760,Z2222,Z2222⟩,⟨(R u63 (R u60 Z3004 60) 63),(R Z7446 u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4770 u79 79),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u93 Z1493 93),(R Z5560 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2386 45),(R (R Z6978 u24 24) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3325,(R (R Z7634 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1736 u36 36),(R (R Z5984 u24 24) u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2577 49),Z7185,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3644,(R Z7790 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1191,(R (R Z5203 u79 79) u84 84),Z1191,Z1191⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z6478 u24 24) u88 88),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R Z2835 u127 127),Z7364,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z308,(R Z4340 u103 103),Z308,Z308⟩,⟨Z1396,(R Z5367 u84 84),Z1396,Z1396⟩,⟨(R u12 Z2249 12),(R (R (R Z6781 u24 24) u80 80) u88 88),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u60 Z3056 60),(R (R Z7478 u64 64) u80 80),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z562 u76 76),Z4809,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1530 93),Z5632,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2484 u80 80),Z7061,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3434,(R (R Z7656 u24 24) u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5096 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u100 Z1800 100),Z6096,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2615 113),(R (R Z7215 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3719,(R Z7851 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4132 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1286 93),(R Z5240 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2150,Z6586,Z2150,Z2150⟩,⟨(R Z2888 u88 88),(R (R (R Z7399 u24 24) u80 80) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4539,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨(R u60 Z1422 60),(R Z5403 u84 84),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2313 109),(R (R Z6823 u24 24) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,(R (R Z7509 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u12 Z579 12),(R Z4841 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1581 93),Z5694,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2514 113),Z7092,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3512,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3512,Z3512⟩⟩,⟨⟨Z988,(R (R (R Z5119 u14 14) u78 78) u103 103),Z988,Z988⟩,⟨(R u100 Z1868 100),(R Z6234 u80 80),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2734,Z7246,Z2734,Z2734⟩,Z3767⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4164 u14 14) u78 78),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1337,(R Z5279 u79 79),Z1337,Z1337⟩,⟨Z2186,Z6690,Z2186,Z2186⟩,⟨(R u60 Z2962 60),(R (R (R Z7427 u24 24) u80 80) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4688,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5482 u103 103),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2330 45),(R (R Z6889 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7566 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z729,(R (R (R (R Z5057 u14 14) u78 78) u79 79) u84 84),Z729,Z729⟩,⟨(R (R Z1657 u80 80) u88 88),Z5807,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z7138,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3594,Z7720,Z3594,Z3594⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R Z6328 u80 80),Z1960,Z1960⟩,⟨Z2764,(R Z7296 u80 80),Z2764,Z2764⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1095,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1095,Z1095⟩,⟨(R Z1972 u104 104),(R (R Z6346 u64 64) u80 80),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2772,(R Z7303 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z4171 u14 14) u78 78),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1347,(R (R Z5290 u79 79) u103 103),Z1347,Z1347⟩,⟨Z2198,(R Z6712 u64 64),Z2198,Z2198⟩,⟨Z2989,(R (R (R Z7432 u24 24) u80 80) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4755 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1477 29),Z5501,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),(R (R (R Z6934 u24 24) u80 80) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3305,(R (R Z7572 u24 24) u88 88),Z3305,Z3305⟩⟩,⟨⟨(R u12 Z782 12),(R (R (R Z5062 u14 14) u78 78) u79 79),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5824 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2551 113),Z7159,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3616,Z7754,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R Z1144 u88 88),(R (R Z5179 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2034 40),(R (R Z6452 u24 24) u88 88),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z2795 63),(R (R Z7338 u24 24) u88 88),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z285,(R Z4240 u79 79),Z285,Z285⟩,⟨Z1383,(R Z5338 u84 84),Z1383,Z1383⟩,⟨Z2236,(R (R Z6767 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u63 Z3018 63),(R Z7455 u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4776 u79 79) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1498 93),Z5568,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2397 45),Z7017,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3335,(R (R Z7640 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u100 Z1752 100),Z6008,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2588 49),(R Z7193 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3689,Z7828,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4036,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1196 u88 88),(R Z5216 u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2107,(R (R Z6488 u24 24) u88 88),Z2107,Z2107⟩,⟨Z2840,Z7379,Z2840,Z2840⟩⟩,⟨⟨Z317,Z4428,Z317,Z317⟩,⟨Z1407,(R Z5384 u84 84),Z1407,Z1407⟩,⟨(R u60 (R u12 Z2261 12) 60),(R Z6788 u80 80),(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R u60 Z3067 60),(R (R Z7485 u64 64) u80 80),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4818 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1554 29),Z5648,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2491 49),(R Z7069 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3465,(R (R Z7669 u24 24) u88 88),Z3465,Z3465⟩⟩,⟨⟨Z958,(R (R Z5103 u14 14) u78 78),Z958,Z958⟩,⟨(R u100 Z1848 100),Z6134,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u60 Z2646 60),(R (R Z7229 u24 24) u88 88),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4142 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1304,(R (R Z5250 u79 79) u103 103),Z1304,Z1304⟩,⟨Z2162,Z6636,Z2162,Z2162⟩,⟨(R u49 Z2895 49),(R Z7407 u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u40 Z360 40),Z4599,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R u60 Z1428 60),(R Z5423 u103 103),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2318 109),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7516,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z584 12),Z4854,(R u12 Z584 12),(R u12 Z584 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5726 u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3559,(R (R (R Z7687 u24 24) u64 64) u88 88),Z3559,Z3559⟩⟩,⟨⟨Z998,(R (R Z5125 u14 14) u78 78),Z998,Z998⟩,⟨(R u109 Z1906 109),Z6266,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2748,Z7275,Z2748,Z2748⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1116 u24 24),(R (R Z5161 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R Z1976 u104 104),Z6362,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2776,Z7309,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4176 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,(R Z5303 u79 79),Z1353,Z1353⟩,⟨Z2210,Z6746,Z2210,Z2210⟩,⟨(R Z2993 u124 124),(R Z7437 u80 80),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z455,(R (R (R Z4760 u14 14) u78 78) u103 103),Z455,Z455⟩,⟨(R u93 Z1486 93),(R Z5534 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R Z6941 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R (R Z7576 u24 24) u88 88),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z786,(R (R (R Z5067 u14 14) u78 78) u79 79),Z786,Z786⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5848,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7173 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3620,(R Z7762 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3986 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z5188 u14 14) u78 78),Z1148,Z1148⟩,⟨(R u40 Z2044 40),(R (R Z6460 u24 24) u88 88),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u63 Z2804 63),Z7344,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4280 u84 84),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1389,(R Z5350 u84 84),Z1389,Z1389⟩,⟨Z2240,Z6774,Z2240,Z2240⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7460 u64 64) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4782 u79 79),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1502 29),Z5601,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u40 Z2450 40),(R Z7026 u64 64),(R u40 Z2450 40),(R u40 Z2450 40)⟩,⟨Z3352,(R (R Z7647 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨Z906,(R (R Z5088 u14 14) u78 78),Z906,Z906⟩,⟨Z1763,Z6036,Z1763,Z1763⟩,⟨(R u113 Z2602 113),(R Z7199 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3704,(R Z7832 u64 64),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4124 u14 14) u78 78) u79 79),Z87,Z87⟩,⟨Z1200,(R Z5224 u79 79),Z1200,Z1200⟩,⟨(R u109 Z2121 109),Z6516,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u40 Z2852 40),Z7386,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z329,(R Z4484 u103 103),Z329,Z329⟩,⟨Z1411,(R (R Z5391 u84 84) u103 103),Z1411,Z1411⟩,⟨(R u100 Z2279 100),(R (R Z6792 u64 64) u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7501 u24 24) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u12 Z572 12),Z4824,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨(R u29 Z1564 29),Z5675,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z7076 u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R (R Z7674 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨Z979,(R (R Z5108 u14 14) u78 78),Z979,Z979⟩,⟨(R u100 Z1858 100),Z6170,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R Z7234 u24 24) u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4155 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R Z5256 u79 79),Z1322,Z1322⟩,⟨Z2176,Z6660,Z2176,Z2176⟩,⟨(R u113 Z2933 113),(R (R (R Z7411 u24 24) u80 80) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4630 u103 103),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u60 (R u12 Z1432 12) 60),Z5441,(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u109 Z2322 109),Z6836,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3198,Z7532,Z3198,Z3198⟩⟩,⟨⟨(R u12 Z590 12),(R Z4876 u103 103),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R (R Z1632 u24 24) u64 64),Z5733,(R (R Z1632 u24 24) u64 64),(R (R Z1632 u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7114 u24 24) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3570,Z7701,Z3570,Z3570⟩⟩,⟨⟨Z1005,(R (R Z5131 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1930,(R Z6294 u80 80),Z1930,Z1930⟩,⟨Z2752,Z7287,Z2752,Z2752⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1128,Z1128⟩,⟨(R u40 Z1983 40),(R (R Z6404 u24 24) u88 88),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2780,Z7316,Z2780,Z2780⟩⟩,⟨⟨Z244,(R (R Z4190 u79 79) u84 84),Z244,Z244⟩,⟨Z1357,(R Z5323 u84 84),Z1357,Z1357⟩,⟨Z2214,Z6753,Z2214,Z2214⟩,⟨(R Z2998 u124 124),(R Z7441 u80 80),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z495,(R (R Z4764 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1490 93),(R Z5551 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),(R (R Z6975 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,Z7620,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z796 12),(R (R (R Z5073 u14 14) u78 78) u84 84),(R u12 Z796 12),(R u12 Z796 12)⟩,⟨(R Z1733 u36 36),Z5966,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2574,Z7181,Z2574,Z2574⟩,⟨Z3639,Z7778,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3999,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1186,(R (R Z5197 u79 79) u84 84),Z1186,Z1186⟩,⟨(R u40 (R Z2051 u36 36) 40),(R (R Z6472 u24 24) u88 88),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2817,Z7351,Z2817,Z2817⟩⟩,⟨⟨(R Z299 u78 78),(R Z4306 u84 84),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1393,(R Z5357 u84 84),Z1393,Z1393⟩,⟨(R u60 Z2245 60),(R Z6778 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z3051 u127 127),(R Z7471 u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4795 u84 84),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1509 29),Z5623,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,(R (R Z7041 u24 24) u88 88),Z2473,Z2473⟩,⟨Z3375,(R (R Z7653 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z927,(R (R Z5093 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1788 u36 36),Z6060,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2612 113),Z7204,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3710,(R Z7841 u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4129 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1261 29),(R Z5231 u79 79),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2136,Z6548,Z2136,Z2136⟩,⟨Z2871,Z7395,Z2871,Z2871⟩⟩,⟨⟨(R Z349 u103 103),Z4532,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u12 Z1419 12),(R Z5398 u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2302 45),(R (R Z6819 u24 24) u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7506 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z576 12),Z4836,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5682 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2511 113),(R (R Z7081 u64 64) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R (R Z7678 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z5113 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R u100 Z1865 100) u104 104),(R (R Z6188 u24 24) u88 88),(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u113 Z2714 113),Z7241,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4160 u14 14) u78 78) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1333,(R Z5264 u79 79),Z1333,Z1333⟩,⟨Z2183,Z6676,Z2183,Z2183⟩,⟨(R u60 Z2957 60),(R (R (R Z7423 u24 24) u80 80) u88 88),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4652,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5473 u103 103),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2326 109),Z6867,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3208,Z7557,Z3208,Z3208⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4887,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1654 u88 88),(R Z5794 u103 103),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2527 49),Z7119,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3589,Z7715,Z3589,Z3589⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R Z6310 u80 80),Z1943,Z1943⟩,⟨Z2760,(R Z7292 u64 64),Z2760,Z2760⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,(R (R Z5173 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1996,Z6436,Z1996,Z1996⟩,⟨Z2784,Z7330,Z2784,Z2784⟩⟩,⟨⟨Z270,(R Z4220 u79 79),Z270,Z270⟩,⟨Z1369,(R Z5333 u84 84),Z1369,Z1369⟩,⟨Z2223,Z6761,Z2223,Z2223⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7448 u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4771 u79 79),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1494 93),(R Z5561 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2393 45),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3327,(R (R Z7636 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1737,Z5988,Z1737,Z1737⟩,⟨(R u49 Z2578 49),Z7186,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3645,(R Z7796 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4020 u103 103),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1192,(R (R Z5204 u79 79) u84 84),Z1192,Z1192⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z6480 u24 24) u88 88),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨(R Z2836 u103 103),Z7365,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z309,Z4356,Z309,Z309⟩,⟨Z1400,(R Z5368 u84 84),Z1400,Z1400⟩,⟨(R u60 (R u12 Z2252 12) 60),(R Z6782 u80 80),(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3060 60),(R Z7479 u80 80),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4811,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u93 Z1531 93),Z5633,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z7063,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3460,(R (R Z7658 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5097 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u100 Z1801 100),(R Z6100 u64 64),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u113 Z2616 113),Z7216,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4134 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1287 93),(R Z5242 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2151,Z6588,Z2151,Z2151⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7400 u80 80),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z353,(R Z4589 u103 103),Z353,Z353⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5404 u84 84),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2314 109),(R (R Z6824 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3176,(R (R Z7510 u24 24) u88 88),Z3176,Z3176⟩⟩,⟨⟨(R u12 Z580 12),Z4844,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1590 93),Z5698,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2515 113),(R Z7094 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3528,(R (R Z7682 u24 24) u88 88),Z3528,Z3528⟩⟩,⟨⟨Z991,(R (R Z5120 u14 14) u78 78),Z991,Z991⟩,⟨(R (R u100 Z1869 100) u104 104),Z6238,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨Z2736,Z7254,Z2736,Z2736⟩,Z3769⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4166 u14 14) u78 78),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1342,(R (R Z5285 u79 79) u103 103),Z1342,Z1342⟩,⟨Z2187,Z6692,Z2187,Z2187⟩,⟨Z2965,(R (R (R Z7428 u24 24) u80 80) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4716,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R u29 Z1468 29),(R Z5483 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R (R Z6905 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7567 u24 24) u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z746,(R (R (R Z5058 u14 14) u78 78) u79 79),Z746,Z746⟩,⟨(R (R Z1658 u80 80) u88 88),Z5809,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2531 49),Z7143,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3595,Z7721,Z3595,Z3595⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1967,(R Z6334 u80 80),Z1967,Z1967⟩,⟨Z2768,(R Z7298 u80 80),Z2768,Z2768⟩,Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34324 ok34324)
