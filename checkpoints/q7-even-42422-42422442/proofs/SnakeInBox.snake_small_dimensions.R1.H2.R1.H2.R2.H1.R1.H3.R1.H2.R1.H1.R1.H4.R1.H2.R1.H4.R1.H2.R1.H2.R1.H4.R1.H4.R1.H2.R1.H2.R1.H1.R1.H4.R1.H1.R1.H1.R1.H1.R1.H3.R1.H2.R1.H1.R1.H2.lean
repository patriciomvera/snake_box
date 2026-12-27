import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s37098 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 9445615753738217619478) (lf 57349)) (node (lf 86441664369572064459407374) (lf 1144030864524427348) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197728433) (lf 1144013269854748718) (lf 141300197728433) (lf 141300197728433)) (node (lf 1892581) (lf 936839992360697894) (lf 1892581) (lf 1892581))) (node (node (lf 13356032135) (lf 3490139) (lf 127557308317776) (lf 13356032135)) (node (lf 11611234443) (lf 123155503644696) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 954863182198439990) (lf 110514274869385) (lf 110514274869385)) (node (lf 197919140249672) (lf 1130537662861443182) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 5435940877) (lf 963859940656201752) (lf 9445840948013237714992) (lf 5435940877)) (node (lf 92487031301390908245950482) (lf 864783498035593246) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 7852433477) (lf 1130484879725854732) (lf 7852433477) (lf 7852433477)) (node (lf 16443547861) (lf 7305550241306580729868) (lf 16443547861) (lf 16443547861))) (node (node (lf 118207768879251) (lf 5100650531) (lf 118207768879251) (lf 118207768879251)) (node (lf 499739) (lf 900819992307105846) (lf 499739) (lf 499739)) (node (lf 1827027) (lf 738675561106538518) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 7674593210272011567118) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335431) (lf 3424565) (lf 134151425392676) (lf 1335431)) (node (lf 1351717) (lf 6641530511643681980440) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1008916274136809518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1130533260654116912) (lf 1876069) (lf 1876069))) (node (node (lf 7379454317793297612932) (lf 3211625) (lf 140753461313646) (lf 7379454317793297612932)) (node (lf 90673421238059478307651620) (lf 1008898685977493532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772246155) (lf 1144019866924712000) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 6124994647185017716744) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 107212853313564) (lf 9002902928456405270596) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 1144001175226794014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 1130484879860072462) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17114783987) (lf 108861046964236) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900690) (lf 1008905279020367907) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1400987) (lf 14228455508) (lf 1400987) (lf 1400987)) (node (lf 761941) (lf 11141341222) (lf 761941) (lf 761941)) (node (lf 3260675) (lf 82473304375316) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 108863462883376) (lf 4630683653)) (node (lf 1368103) (lf 774702701878804504) (lf 1368103) (lf 1368103)) (node (lf 5839069255) (lf 8264961099116549947444) (lf 5839069255) (lf 5839069255)) (node (lf 15906676933) (lf 135250333057080) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 3342711) (lf 891803990382542886) (lf 42333143932939)) (node (lf 8707709976289488437388) (lf 1144000075715166236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879407054918) (lf 1144030862041055308) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 8523735147) (lf 140746616209416) (lf 8523735147) (lf 8523735147))) (node (node (lf 86321931657363) (lf 10603749406) (lf 9445831958406169002064) (lf 86321931657363)) (node (lf 31339772698647) (lf 963857187447865374) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951430) (lf 1130512367651176462) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248985321) (lf 1062926485121597452) (lf 17248985321) (lf 17248985321))) (node (node (lf 84122774184073) (lf 13087719478) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 8264952087519248678956) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 16846225512) (lf 6376054815) (lf 6376054815)) (node (lf 3490059) (lf 7231862348601457147924) (lf 3490059) (lf 3490059)))) (node (node (node (lf 4764803079) (lf 3490125) (lf 17180917816) (lf 4764803079)) (node (lf 97318121824393) (lf 7896026202248525037592) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874311) (lf 1144013269854945332) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 1130533262130511942) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154239499) (lf 3506559) (lf 1153018270220484656) (lf 3154239499)) (node (lf 1450033) (lf 8265042150715703230492) (lf 1450033) (lf 1450033)) (node (lf 1712328) (lf 10402988040) (lf 1712328) (lf 1712328)) (node (lf 16443662547) (lf 1152996279987929096) (lf 16443662547) (lf 16443662547))) (node (node (lf 7822122132367603810436) (lf 94562496659500) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855784546461073558) (lf 94569274900524) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1549291054145634376) (lf 1130500273425743892) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 1711431637323710524) (lf 8559964868217642598414) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1286173) (lf 13423370312) (lf 1286173) (lf 1286173)) (node (lf 8523341855) (lf 1008900880974053420) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 90170355810340) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440925) (lf 127553416003606) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 286727) (lf 3244331) (lf 8560226081394077073430) (lf 286727)) (node (lf 999886538786652302) (lf 1144031964036055126) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1153027620231151792) (lf 954863182198259758) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1876131) (lf 1130534359494672422) (lf 1876131) (lf 1876131))) (node (node (lf 4899151881) (lf 3408225) (lf 135253889826896) (lf 4899151881)) (node (lf 1417261) (lf 6346391615862070296604) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 116560447045686) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 6493884492663606050824) (lf 15638241481) (lf 15638241481))) (node (node (lf 3288440841) (lf 10939990040) (lf 1098986069003108408) (lf 3288440841)) (node (lf 16308953267) (lf 6641602572536254922782) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 1130493675819008012) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 81373255860236) (lf 2023543) (lf 2023543))) (node (node (lf 100615582834823) (lf 117658683621422) (lf 100615582834823) (lf 100615582834823)) (node (lf 352283) (lf 1144014372185554998) (lf 352283) (lf 352283)) (node (lf 1728715) (lf 137998776074262) (lf 1728715) (lf 1728715)) (node (lf 70927023611969) (lf 8560081961807954444302) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597579) (lf 3178809) (lf 11140530214) (lf 1597579)) (node (lf 10773348927598900822020) (lf 711652307095502872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 97926090784102505085681668) (lf 622638) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047258149) (lf 107762541953080) (lf 7047258149) (lf 7047258149))) (node (node (lf 1006739467) (lf 3195245) (lf 9445525689442251440164) (lf 1006739467)) (node (lf 97318390292621) (lf 7084324429206577840156) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 8265105220901695832128) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 9445408580458776805384) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 8781587035567761784900) (lf 7748434236364146507923)) (node (lf 134702322573461) (lf 7822230222052832739358) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667591) (lf 16845488142) (lf 7986667591) (lf 7986667591)) (node (lf 17114783959) (lf 130851279847436) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 12080930868) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1144037461929738336) (lf 1548349) (lf 1548349)) (node (lf 761885) (lf 16845766704) (lf 761885) (lf 761885)) (node (lf 3449251) (lf 91269397528596) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 130853695766576) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 9371720692151699734552) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023044231) (lf 7822284277342989189172) (lf 127008023044231) (lf 127008023044231)) (node (lf 15369543845) (lf 936856485035114564) (lf 15369543845) (lf 15369543845))) (node (node (lf 5167751181) (lf 3375485) (lf 9445615762534310641702) (lf 5167751181)) (node (lf 26941189316623) (lf 98966515908636) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879004368910) (lf 123159530176596) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 69826438291503) (lf 747672308692598792) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525670547) (lf 94569275613228) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258023) (lf 116558836432926) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 1071941932995690510) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17181884648) (lf 5534689832924518449166) (lf 17181884648) (lf 17181884648))) (node (node (lf 84122707067016) (lf 105558217089088) (lf 84122707067016) (lf 84122707067016)) (node (lf 12684992669) (lf 100067101294636) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 16375513115) (lf 15101321431) (lf 15101321431)) (node (lf 3490065) (lf 7305703368091958116372) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 129755526299716) (lf 2617434119)) (node (lf 128104984289445) (lf 864774696439644184) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436416069) (lf 117659824472116) (lf 5436416069) (lf 5436416069)) (node (lf 16040911047) (lf 1153059506604736582) (lf 16040911047) (lf 16040911047))) (node (node (lf 253967) (lf 734173610880778264) (lf 9445615768031868780592) (lf 253967)) (node (lf 4362477613) (lf 8265096193911231774748) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1130500272620437512) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 8707745983091911983112) (lf 16309182643) (lf 16309182643))) (node (node (lf 7822230220957885309060) (lf 900814494413422636) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107989974220062870) (lf 109962437656622) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549291054145536024) (lf 1130511268542185492) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 14093889002893308837950) (lf 91268994875406) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 103914386137229) (lf 116553870311491) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292319) (lf 116559775957036) (lf 12819292319) (lf 12819292319)) (node (lf 1153045214564942032) (lf 891802896575283236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359007) (lf 140747555733526) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 96768029491236) (lf 77978150488493595035746308)) (node (lf 303139) (lf 15033172035) (lf 303139) (lf 303139)) (node (lf 581699) (lf 1144014369366392878) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 138000520904752) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111943) (lf 3539297) (lf 134155988795496) (lf 110512261111943)) (node (lf 59926403964941) (lf 711654508132024348) (lf 59926403964941) (lf 59926403964941)) (node (lf 1044949476249747652) (lf 9371954895824997842998) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1049465172316979368) (lf 8707493781512778776584) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1225005487863463944) (lf 1143997876692082712) (lf 1098987168514752568) (lf 1225005487863463944)) (node (lf 31339638579221) (lf 94568603549726) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206597) (lf 1130511268005314572) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975162455) (lf 6493929530858903093260) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 118208171532435) (lf 819754099167117364) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548459) (lf 954873083440300104) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130531059885998102) (lf 1663131) (lf 1663131)) (node (lf 17249067201) (lf 1062927584633225230) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 872488965) (lf 3391803) (lf 127554489745446) (lf 872488965)) (node (lf 99517145063557) (lf 86871619387416) (lf 99517145063557) (lf 99517145063557)) (node (lf 125908377215173) (lf 1144030862041055278) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 138002668585016) (lf 7852564549) (lf 7852564549))) (node (node (lf 11476770955) (lf 3424627) (lf 8560181053094384680996) (lf 11476770955)) (node (lf 103915728511117) (lf 94568469331996) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947084) (lf 139650862661696) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429720636300764741676) (lf 107761266884616) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004497941) (lf 810734798842003486) (lf 8560226107782356140102) (lf 29139004497941)) (node (lf 1098981675319574692) (lf 7084369466302363254814) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 65426781003799) (lf 1130494775464869902) (lf 65426781003799) (lf 65426781003799)) (node (lf 16577650871) (lf 6494001588452941152268) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301641) (lf 864791194952532022) (lf 31337759301641) (lf 31337759301641)) (node (lf 532541) (lf 864785690750468140) (lf 532541) (lf 532541)) (node (lf 123160135106716) (lf 16845930564) (lf 123160135106716) (lf 123160135106716)) (node (lf 3383707) (lf 108861583835156) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13153894456) (lf 13221601413)) (node (lf 819747502366670982) (lf 1008889885857529880) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486466154191170060422) (lf 9371810779537410097204) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047274567) (lf 1130533261996294212) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907278172292) (lf 3473789) (lf 8781587019075087368230) (lf 774704907278172292)) (node (lf 61026049810471) (lf 100066027552796) (lf 61026049810471) (lf 61026049810471)) (node (lf 663625) (lf 139652339056726) (lf 663625) (lf 663625)) (node (lf 16040935654) (lf 7305703361494888349704) (lf 16040935654) (lf 16040935654))) (node (node (lf 117108525703317) (lf 109964250382408) (lf 117108525703317) (lf 117108525703317)) (node (lf 93694038668630720082395158) (lf 9371909846634584522782) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5839167513) (lf 1130485979774369812) (lf 5839167513) (lf 5839167513)) (node (lf 2056427) (lf 8781316789903305113614) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 963875879145463872) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 7896071249239915102252) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 16510050422) (lf 14967038111) (lf 14967038111)) (node (lf 3195157) (lf 1044916484390191124) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3211609) (lf 140750642741316) (lf 10134560903)) (node (lf 1044931881915957412) (lf 7822320290746845429784) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 4899512329) (lf 864791189114060854) (lf 4899512329) (lf 4899512329)) (node (lf 15503777959) (lf 1130537660848177232) (lf 15503777959) (lf 15503777959))) (node (node (lf 86871016292486) (lf 83565971005464) (lf 8560226095687728234544) (lf 86871016292486)) (node (lf 12886352044) (lf 117658213859356) (lf 12886352044) (lf 12886352044)) (node (lf 7718232147) (lf 1130517864806744072) (lf 7718232147) (lf 7718232147)) (node (lf 7852679221) (lf 8560226073697495678984) (lf 7852679221) (lf 7852679221))) (node (node (lf 47830836387863) (lf 11544059948) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 139649252048942) (lf 35737953558553) (lf 35737953558553)) (node (lf 778267) (lf 1130531059751780372) (lf 778267) (lf 778267)) (node (lf 141304358953183) (lf 108861181181966) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 990895282651873428) (lf 1335372) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 70922862534705) (lf 9371909854331165917228) (lf 70922862534705) (lf 70922862534705)) (node (lf 942181) (lf 1130534359360454692) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 7305658333195195957270) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 114360215797796) (lf 1335429)) (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 12885426222) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1130512369932877872) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3260771) (lf 134156257230956) (lf 110512261243017)) (node (lf 59926672416781) (lf 92369446092828) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476249731208) (lf 109964048269376) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 5534689829625983565832) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225023082331209736) (lf 810737553593761820) (lf 1153049056546455608) (lf 1225023082331209736)) (node (lf 64325255864357) (lf 86866519244830) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 1130534357749841932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13798732086116386390102) (lf 91268860657676) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 118209782210711) (lf 98966985867316) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564827) (lf 116559507521612) (lf 1564827) (lf 1564827)) (node (lf 6510321741) (lf 1130538756467507222) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 7674737325460087685134) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 135251071254566) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 864783497632940056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026930679425286276) (lf 1144037459110920238) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443580645) (lf 130852286480440) (lf 16443580645) (lf 16443580645))) (node (node (lf 7453250302387237781643) (lf 3162487) (lf 792724797640802342) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 954848888547033116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436399631) (lf 123158724870216) (lf 5436399631) (lf 5436399631)) (node (lf 15906717868) (lf 129751499767816) (lf 15906717868) (lf 15906717868))) (node (node (lf 46732801187861) (lf 963859941058854942) (lf 9003056051943247773766) (lf 46732801187861)) (node (lf 1098981675319459988) (lf 7379562407478526738462) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 118211661586583) (lf 137998239203342) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372058511608756486326) (lf 8560081960708442816524) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1677893641) (lf 100060658950198) (lf 1677893641) (lf 1677893641)) (node (lf 4094009373) (lf 1144008871808188460) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 13959299099) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 130851816718356) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3293511) (lf 15838576696) (lf 1105927)) (node (lf 1035927981061849222) (lf 98966247473176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4899528773) (lf 9371846808334429126708) (lf 4899528773) (lf 4899528773)) (node (lf 7986798663) (lf 1130538759554515012) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 3383707) (lf 1044931877552980016) (lf 774704907278172292)) (node (lf 91277957943850287122169894) (lf 7896071240443822080028) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6510223437) (lf 1130480481410842632) (lf 6510223437) (lf 6510223437)) (node (lf 7986913395) (lf 9076590792574226530312) (lf 7986913395) (lf 7986913395))) (node (node (lf 117108525670533) (lf 117660831776854) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 94569274654764) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510256201) (lf 1130493676355878932) (lf 6510256201) (lf 6510256201)) (node (lf 1711438234930479196) (lf 675618013189423118) (lf 1711438234930479196) (lf 1711438234930479196))) (node (node (lf 1286299) (lf 12885450816) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 7896107278036934131756) (lf 4228309023) (lf 4228309023)) (node (lf 8657838175) (lf 747687708499165220) (lf 8657838175) (lf 8657838175)) (node (lf 3326231) (lf 10066788374) (lf 3326231) (lf 3326231)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 130855172161606) (lf 11208351879)) (node (lf 1400875) (lf 1143997876692156440) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9371810780636921724982) (lf 57729796874249) (lf 57729796874249)) (node (lf 197919140266084) (lf 1130537662458789992) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10604372102) (lf 864780748853870616) (lf 9003056039848619868208) (lf 10604372102)) (node (lf 3691421747) (lf 139648446742556) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 1130537656016338952) (lf 16309215443) (lf 16309215443)) (node (lf 7852433461) (lf 5460875833932270125068) (lf 7852433461) (lf 7852433461))) (node (node (lf 84023517546408279848181778) (lf 98959536537635) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 1405158271937314840) (lf 98967321411636) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1810643) (lf 1130537656821645332) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106334) (lf 130851414065166) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10551816850382935736334) (lf 139651063988300) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806492703664705601584) (lf 819754091852234798) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 843843) (lf 91269867438118) (lf 843843) (lf 843843)) (node (lf 3260709) (lf 8560081966206000955414) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 7674737329858134196246) (lf 155653)) (node (lf 105014031999119) (lf 14362632278) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115624304816) (lf 864791188308672558) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925349) (lf 1130517866820010022) (lf 1925349) (lf 1925349))) (node (node (lf 1122313) (lf 3539291) (lf 129756331606096) (lf 1122313)) (node (lf 15772000427) (lf 9371954879332323426328) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035271) (lf 1008906378532192310) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 1130538762373087342) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288457225) (lf 963853888912908312) (lf 891820483057057848) (lf 3288457225)) (node (lf 12282405043) (lf 11275583518) (lf 12282405043) (lf 12282405043)) (node (lf 5704818709) (lf 1130485979237498892) (lf 5704818709) (lf 5704818709)) (node (lf 16443547829) (lf 7674485122781442850828) (lf 16443547829) (lf 16443547829))) (node (node (lf 87421443301511) (lf 10939367470) (lf 87421443301511) (lf 87421443301511)) (node (lf 516147) (lf 100066833039414) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130493676490096662) (lf 1827019) (lf 1827019)) (node (lf 2105473) (lf 7231916388498450808846) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597575) (lf 3359031) (lf 135250937036836) (lf 1597575)) (node (lf 10773132750418740527108) (lf 7379400274593406222360) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042086981) (lf 13422362670) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 1130534360165761072) (lf 7315726437) (lf 7315726437))) (node (node (lf 900812294652502150) (lf 3260777) (lf 135256305746036) (lf 900812294652502150)) (node (lf 90673421238059478307651596) (lf 11275567132) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128656485138570) (lf 8265096213702441074752) (lf 128656485138570) (lf 128656485138570)) (node (lf 1941613) (lf 675614714654539784) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 954852741669879836) (lf 9445624786226239815748) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 7084360459103108497438) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 698140415144149006) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 114358605185036) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 1008905283517022260) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2056363) (lf 14362673238) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 16845684774) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 6493929535256949604372) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 114361021104176) (lf 4630814725)) (node (lf 30239724199943) (lf 6715389545532692463640) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821732469624815622) (lf 100067638165556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 138005219033144) (lf 15906676901) (lf 15906676901))) (node (node (lf 5167489029) (lf 3449251) (lf 1153012772662345766) (lf 5167489029)) (node (lf 26941189349415) (lf 7379508363183486566428) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322848423588385046542) (lf 14362001484) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 69826438324271) (lf 9002749773083725561864) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 99516071190675) (lf 13087522846) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 1008893184392658974) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917328870719638) (lf 1130517865209397262) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140753999134952) (lf 7674728317161321299980) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 84122707067016) (lf 1144014369366499382) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953559197) (lf 98967589650476) (lf 12953559197) (lf 12953559197)) (node (lf 1040479) (lf 15838961772) (lf 1040479) (lf 1040479)) (node (lf 3375377) (lf 8560027921910960783380) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1543626759) (lf 3359055) (lf 108864805060676) (lf 1543626759)) (node (lf 128104984289447) (lf 8264961083723387158552) (lf 128104984289447) (lf 128104984289447)) (node (lf 7047028807) (lf 7896161325630509187124) (lf 7047028807) (lf 7047028807)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863))) (node (node (lf 2080497671) (lf 3539327) (lf 7305793455477668479024) (lf 2080497671)) (node (lf 35737416622125) (lf 963856087936237596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1835217) (lf 16845438984) (lf 1835217) (lf 1835217)) (node (lf 16443662515) (lf 7305793433487435923464) (lf 16443662515) (lf 16443662515))) (node (node (lf 7822230220957885309074) (lf 810742501865848876) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1107989974220161190) (lf 11544100908) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792315561036808216) (lf 85222083723284) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 2089087) (lf 8781325797102559870990) (lf 2089087) (lf 2089087))) (node (node (lf 10478164998020038606868) (lf 1144024264971190339) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 11543347244) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942032) (lf 137999715598372) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473693) (lf 130851950936086) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548871) (lf 3309867) (lf 9076734915458884042774) (lf 548871)) (node (lf 999903581552459926) (lf 1144031961552699459) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922736) (lf 963870381587218478) (lf 140750441922736) (lf 140750441922736)) (node (lf 1925351) (lf 1130537658029604902) (lf 1925351) (lf 1925351))) (node (node (lf 9740205143286557491204) (lf 3473761) (lf 140751448047696) (lf 9740205143286557491204)) (node (lf 26941055131685) (lf 711654506118758428) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455598217) (lf 9371900852629469298742) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 630578718380752904) (lf 15638241449) (lf 15638241449))) (node (node (lf 5435924489) (lf 10201096216) (lf 1153029265336860728) (lf 5435924489)) (node (lf 8929043885775664726162) (lf 774706002426953758) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470319301) (lf 1130494775330652172) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 666609714423037964) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 118207768879239) (lf 1335342) (lf 118207768879239) (lf 118207768879239)) (node (lf 11584834534455200006170) (lf 1008911880922333248) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 1130511268676403222) (lf 2056403) (lf 2056403)) (node (lf 8657838145) (lf 8707655914397899292686) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335443) (lf 3211577) (lf 107763280150566) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 6641539518842936737816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 139646433067054) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 138001863180344) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885787659) (lf 3244397) (lf 891802890870915108) (lf 2885787659)) (node (lf 103915728511141) (lf 7822194192156302082076) (lf 103915728511141) (lf 103915728511141)) (node (lf 59928820162573) (lf 117660629778496) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315693613) (lf 90169080578056) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 774706001822973982) (lf 9076734940747651481668) (lf 1220629)) (node (lf 134702859460757) (lf 7896017198347805163550) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839052823) (lf 738675560569667598) (lf 5839052823) (lf 5839052823)) (node (lf 17114783927) (lf 134149814779916) (lf 17114783927) (lf 17114783927))) (node (node (lf 13745439023113) (lf 12080144436) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575925) (lf 17047027838) (lf 4362575925) (lf 4362575925)) (node (lf 15101305045) (lf 2056248) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 96766955749396) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 134152230699056) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 819738698689396760) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035945575462789314) (lf 7896071253637961613364) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892455) (lf 1130517868833275972) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3391869) (lf 8560181054193896308774) (lf 42334217805837)) (node (lf 61026184060967) (lf 7084369465202851627036) (lf 61026184060967) (lf 61026184060967)) (node (lf 1712209) (lf 9371954912317672259668) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 7305658325498614562824) (lf 8523735087) (lf 8523735087))) (node (node (lf 117110136283283) (lf 98967322124340) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258007) (lf 9371900839435329765406) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1130534357884059662) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17181868264) (lf 81373390077966) (lf 17181868264) (lf 17181868264))) (node (node (lf 10268885128) (lf 954868679756480547) (lf 10268885128) (lf 10268885128)) (node (lf 864795044384964764) (lf 9371765739143089799212) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114603743) (lf 16375832692) (lf 17114603743) (lf 17114603743)) (node (lf 3522833) (lf 7674638249566820237332) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 130855037943876) (lf 4764917767)) (node (lf 128104447385737) (lf 7822284261949826400280) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 123157382692916) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1130533262801600592) (lf 16040911015) (lf 16040911015))) (node (node (lf 385039) (lf 711652308504789016) (lf 7674737344151785357360) (lf 385039)) (node (lf 106114751766697) (lf 116558702215196) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 137997836550152) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056519836713138) (lf 9445615746041636225032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 94563100811308) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 11274911790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054011318296) (lf 1130512368053829652) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 14093889002892771967038) (lf 96766553096206) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 121506572181645) (lf 116561319460940) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325175) (lf 9371900847131911159852) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668560) (lf 1130512369127571492) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408159) (lf 7305649325995941199894) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 11006312484) (lf 1106053)) (node (lf 319523) (lf 15033983072) (lf 319523) (lf 319523)) (node (lf 614467) (lf 105558217064494) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 882802294390292528) (lf 1990891) (lf 1990891))) (node (node (lf 92919001325701) (lf 3162467) (lf 135255500439656) (lf 92919001325701)) (node (lf 33538393350181) (lf 8264852999531353325596) (lf 33538393350181) (lf 33538393350181)) (node (lf 936859236700815496) (lf 139650191573046) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1925227) (lf 78074452492296) (lf 1925227) (lf 1925227))) (node (node (lf 1225023080049508360) (lf 92369916755996) (lf 1153030364848504888) (lf 1225023080049508360)) (node (lf 64324987412501) (lf 810734797835321374) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510330671253) (lf 1130512367516958732) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826975162423) (lf 675616913677795340) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 118209782145171) (lf 864790095440904244) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056381) (lf 963880282695057480) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1130533258909286422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304358772929) (lf 1071934784022183950) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 129753513033766) (lf 1409359877)) (node (lf 125906229469349) (lf 92369177657368) (lf 125906229469349) (lf 125906229469349)) (node (lf 117111478853765) (lf 14362001454) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 127553751547960) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624254603) (lf 3539315) (lf 9445624768634053771300) (lf 13624254603)) (node (lf 130304007577741) (lf 810733698323693596) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 13422395464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906717924) (lf 108860778528776) (lf 15906717924) (lf 15906717924))) (node (node (lf 46731190542357) (lf 864777994370547742) (lf 9076734941847163109446) (lf 46731190542357)) (node (lf 1098981675319574676) (lf 819741998700740638) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232641372183) (lf 792718756098211854) (lf 52232641372183) (lf 52232641372183)) (node (lf 135805995245751) (lf 792710503989641228) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1677910025) (lf 900819991971561526) (lf 1677910025) (lf 1677910025)) (node (lf 4094074925) (lf 954857684640055340) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 13288128539) (lf 1826911) (lf 1826911)) (node (lf 3178761) (lf 114359142055956) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 13288128568) (lf 11074183301)) (node (lf 1035927981128999074) (lf 10200924184) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1035945575395639430) (lf 7822320306140008218676) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 1071964473856475204) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3506557) (lf 882802288551723056) (lf 85771370446980)) (node (lf 34637770711055) (lf 7379562406379015110684) (lf 34637770711055) (lf 34637770711055)) (node (lf 794705) (lf 139653010145376) (lf 794705) (lf 794705)) (node (lf 17047609578) (lf 7674638242969750470664) (lf 17047609578) (lf 17047609578))) (node (node (lf 99516071190661) (lf 13087604812) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104730989123407855654) (lf 123155906297886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510272585) (lf 9932333076) (lf 6510272585) (lf 6510272585)) (node (lf 8658002029) (lf 82472901722126) (lf 8658002029) (lf 8658002029))) (node (node (lf 253979) (lf 1008911880586788928) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 8265006130714777223212) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 16846340214) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 90170020102166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 114362497499206) (lf 11208302727)) (node (lf 1044928033423917192) (lf 109961363914776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259970569) (lf 7822284278442500816950) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1130538760359821392) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86871016292486) (lf 810737553325326360) (lf 8707800048277673082928) (lf 86871016292486)) (node (lf 12886352040) (lf 9371909845535072895004) (lf 12886352040) (lf 12886352040)) (node (lf 5839151123) (lf 1130531058946473992) (lf 5839151123) (lf 5839151123)) (node (lf 64329148440629) (lf 8707800026287440527368) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 47832447000599) (lf 11543273516) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 819754099502661684) (lf 35737953542169) (lf 35737953542169)) (node (lf 680011) (lf 1130533258775068692) (lf 680011) (lf 680011)) (node (lf 141304358953151) (lf 114358739402766) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 990895282651873420) (lf 622659) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568176) (lf 123156845821996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 827459) (lf 1130537657895387172) (lf 827459) (lf 827459)) (node (lf 3522847) (lf 792716001547780118) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 127554355527716) (lf 1597573)) (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 1144019866924613678) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 936845489918836784) (lf 1990819) (lf 1990819))) (node (node (lf 756688309476966532) (lf 3309923) (lf 135255768875116) (lf 756688309476966532)) (node (lf 59927477723173) (lf 810740302372831260) (lf 59927477723173) (lf 59927477723173)) (node (lf 630859) (lf 954868679756578880) (lf 630859) (lf 630859)) (node (lf 15906726091) (lf 81372987424776) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 819744752848519196) (lf 1153051255569743928) (lf 1543675923)) (node (lf 64325255864341) (lf 963857187447619614) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 1130537656284774412) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13798732086116386258998) (lf 96766418878476) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782145159) (lf 98961147322420) (lf 118209782145159) (lf 118209782145159)) (node (lf 2056383) (lf 123156577386572) (lf 2056383) (lf 2056383)) (node (lf 794717) (lf 11006148635) (lf 794717) (lf 794717)) (node (lf 3187075) (lf 8560226076996030562318) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 140748629475366) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 963862689435271192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670170696942895236) (lf 17046683694) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 138004682096696) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3211639) (lf 7674638259462424887334) (lf 1155085)) (node (lf 8707655931444491223180) (lf 963856087935991836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747471) (lf 139651399532616) (lf 7449747471) (lf 7449747471)) (node (lf 130307833233580) (lf 130851011411976) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 83417800140907063963435012) (lf 963857187447791646) (lf 9445831952908610863174) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 864777994974527518) (lf 1499191) (lf 1499191)) (node (lf 135804116164759) (lf 882790748645785614) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249001717) (lf 8707655913298387664908) (lf 17249001717) (lf 17249001717))) (node (node (lf 3825410069) (lf 963870381587324982) (lf 3825410069) (lf 3825410069)) (node (lf 499757) (lf 7084360466799689891884) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 13959913552) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 134150351650836) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 15972810808) (lf 1006706695)) (node (lf 97318121824421) (lf 7379517368183718068248) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 954862082686812212) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798631) (lf 1153059506470518852) (lf 7986798631) (lf 7986798631))) (node (node (lf 94568470126724) (lf 3408255) (lf 1062946276330897456) (lf 94568470126724)) (node (lf 91277957880799342247591950) (lf 105563585773596) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510223433) (lf 1130481580922486792) (lf 6510223433) (lf 6510223433)) (node (lf 7986896947) (lf 936823494652919816) (lf 7986896947) (lf 7986896947))) (node (node (lf 117110136348821) (lf 1376419) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418967) (lf 810742502201393196) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510256153) (lf 747682760227078164) (lf 6510256153) (lf 6510256153)) (node (lf 1711438234930479164) (lf 7231799294908138962958) (lf 1711438234930479164) (lf 1711438234930479164))) (node (node (lf 1302683) (lf 13087801408) (lf 1302683) (lf 1302683)) (node (lf 8523341879) (lf 109962706092076) (lf 8523341879) (lf 8523341879)) (node (lf 8657838161) (lf 1130494776941264932) (lf 8657838161) (lf 8657838161)) (node (lf 3424537) (lf 107762206408726) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 134153707094086) (lf 13355835527)) (node (lf 3154485291) (lf 116558433779736) (lf 3154485291) (lf 3154485291)) (node (lf 7047028745) (lf 7896107283534492270646) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 1130538761970434152) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 86871016292486) (lf 864774695835664408) (lf 9076843016143592292400) (lf 86871016292486)) (node (lf 7717953587) (lf 92369580310558) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 1130538755527983112) (lf 14430134419) (lf 14430134419)) (node (lf 13724904574675183108148) (lf 5534662810227242549260) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 84023517546404981246148614) (lf 98966985670702) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516157) (lf 954862088324022324) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1130538756333289492) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106302) (lf 134149948997646) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10551960965571011592206) (lf 14228414548) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806492703664705568816) (lf 98961147199534) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 942187) (lf 137999849816102) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 9076590800270807924758) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3309863) (lf 8560181045397803286550) (lf 548869)) (node (lf 122606218043535) (lf 14362001475) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151792) (lf 900819985864507438) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990885) (lf 1130531060959739942) (lf 1990885) (lf 1990885))) (node (node (lf 1677795335) (lf 3318163) (lf 130855843250256) (lf 1677795335)) (node (lf 15771984011) (lf 139648178307096) (lf 15771984011) (lf 15771984011)) (node (lf 114912455614601) (lf 12214435894) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 1130538762775740532) (lf 15638257833) (lf 15638257833))) (node (node (lf 5435940873) (lf 1008895936929988632) (lf 936856480001851448) (lf 5435940873)) (node (lf 12148170899) (lf 1144006674933071902) (lf 12148170899) (lf 12148170899)) (node (lf 7852433429) (lf 10403020812) (lf 7852433429) (lf 7852433429)) (node (lf 16443416757) (lf 8559928838321111941132) (lf 16443416757) (lf 16443416757))) (node (node (lf 100615985504407) (lf 5100822574) (lf 100615985504407) (lf 100615985504407)) (node (lf 516139) (lf 963870387090407478) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 1130494776001740822) (lf 2056415) (lf 2056415)) (node (lf 8658083937) (lf 7305703364793423233038) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 1204363) (lf 3408183) (lf 140748495257636) (lf 1204363)) (node (lf 10773348927599370608674) (lf 8264843990133075312664) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 46734412128261) (lf 116553870311470) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 1130537658700693552) (lf 7852597349) (lf 7852597349))) (node (node (lf 900812294652502148) (lf 3309929) (lf 140753998184566) (lf 900812294652502148)) (node (lf 90673421238057828838834188) (lf 1144006674798854172) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 59928551710789) (lf 116561118134336) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742797) (lf 7305586267904576503816) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 10940022812) (lf 8560226106682844512324) (lf 12013723795)) (node (lf 93091568025198314593222676) (lf 7379508364282998194206) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 5839151175) (lf 1130485979371716622) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 127552744914956) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900678) (lf 1008905279020490804) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 2056347) (lf 1144031964371599446) (lf 2056347) (lf 2056347)) (node (lf 761933) (lf 11811553307) (lf 761933) (lf 761933)) (node (lf 3293443) (lf 675621311724306452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463472261) (lf 3522881) (lf 127555160834096) (lf 9463472261)) (node (lf 56628540203047) (lf 8264916047727113371672) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 7379562419573154644020) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 891820488761327684) (lf 16443547845) (lf 16443547845))) (node (node (lf 3020136461) (lf 3187075) (lf 7305793449980110340134) (lf 3020136461)) (node (lf 26941189349391) (lf 7822230220953321111580) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920488879407054862) (lf 15033172044) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7449960495) (lf 9445471630853560107016) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235091) (lf 1144003926154002462) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 10603823134) (lf 65424767508503) (lf 65424767508503)) (node (lf 1108007568553951382) (lf 1130531059349127182) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17181884660) (lf 8560226075896518934540) (lf 17181884660) (lf 17181884660))) (node (node (lf 84122707067016) (lf 900825483422752832) (lf 84122707067016) (lf 84122707067016)) (node (lf 12685058221) (lf 9371756731943835041836) (lf 12685058221) (lf 12685058221)) (node (lf 778271) (lf 16846258284) (lf 778271) (lf 778271)) (node (lf 3408145) (lf 7305658332095684329492) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3408207) (lf 114362363281476) (lf 2617368583)) (node (lf 128104447402121) (lf 100065759117336) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899528713) (lf 116560312827956) (lf 4899528713) (lf 4899528713)) (node (lf 15638257831) (lf 1130537660177088582) (lf 15638257831) (lf 15638257831))) (node (node (lf 3154239495) (lf 3277185) (lf 7674728336952530599984) (lf 3154239495)) (node (lf 3288719405) (lf 10469605404) (lf 3288719405) (lf 3288719405)) (node (lf 15034097864) (lf 1130493675550572552) (lf 15034097864) (lf 15034097864)) (node (lf 16577880275) (lf 7674728314962298044424) (lf 16577880275) (lf 16577880275))) (node (node (lf 7822230218758660702340) (lf 819749701120606252) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161174) (lf 100066832859182) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1549291054145634328) (lf 137998641856532) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 70927023792239) (lf 9445408583757311688718) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10478164998020038606860) (lf 1144024269602144328) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575583) (lf 1144008871808434220) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 882795697320525860) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490077) (lf 134150485868566) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3391789) (lf 9445669796933746163734) (lf 286739)) (node (lf 999903581552459918) (lf 15033172003) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140750441906352) (lf 1008906378532012078) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990887) (lf 1130538757541249062) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325703) (lf 3490145) (lf 129757942218856) (lf 92919001325703)) (node (lf 26941055131661) (lf 6715326497336932417564) (lf 26941055131661) (lf 26941055131661)) (node (lf 128106595131529) (lf 117659958689846) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 7231754255613330292744) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5436219405) (lf 13087473688) (lf 936857579513495608) (lf 5436219405)) (node (lf 1482805) (lf 7895981169550786134046) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 1130500272888872972) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 8707529812508821061644) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 118209782161559) (lf 548910) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564861) (lf 12886278208) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130512368188047382) (lf 1728667) (lf 1728667)) (node (lf 1729453183866765376) (lf 8781442890692871716878) (lf 1729453183866765376) (lf 1729453183866765376)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 108862791794726) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 711652309108768792) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 1008922871206674478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 138001997414456) (lf 7315693637) (lf 7315693637))) (node (node (lf 80396297311661228071944203) (lf 3285391) (lf 1153011673150717988) (lf 80396297311661228071944203)) (node (lf 97318390243469) (lf 7895981168451274506268) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 123158187999296) (lf 59928551661581) (lf 59928551661581)) (node (lf 59930162339885) (lf 96766150443016) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 29138736029715) (lf 86865915265054) (lf 9445669822222513602628) (lf 29138736029715)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 7986667543) (lf 1130493675953225742) (lf 7986667543) (lf 7986667543)) (node (lf 16577781975) (lf 135249326424076) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 1144013272338382900) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575917) (lf 810742494416715820) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 13153894427) (lf 15101304989) (lf 15101304989)) (node (lf 3514795) (lf 9932570644) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 135251742343216) (lf 10000375941)) (node (lf 100616656707719) (lf 83567984361496) (lf 100616656707719) (lf 100616656707719)) (node (lf 963880284776317062) (lf 8265006135112823734324) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449944167) (lf 1044942876092203076) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 3416479) (lf 9002902911963730853926) (lf 95118293049483)) (node (lf 61026184060943) (lf 7822239228152575868956) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223437) (lf 139652204838996) (lf 6510223437) (lf 6510223437)) (node (lf 139654017663206) (lf 792708304966385672) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 86321931657349) (lf 100066833752118) (lf 86321931657349) (lf 86321931657349)) (node (lf 34638307581975) (lf 8265105202209998159902) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510272597) (lf 1130538755930636302) (lf 6510272597) (lf 6510272597)) (node (lf 2089211) (lf 666610813934665742) (lf 2089211) (lf 2089211))) (node (node (lf 10268868744) (lf 954868685058244672) (lf 10268868744) (lf 10268868744)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 16846323828) (lf 15101321375) (lf 15101321375)) (node (lf 3522835) (lf 882786895388934164) (lf 3522835) (lf 3522835)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 134153572876356) (lf 4765048839)) (node (lf 128104984289417) (lf 8265006119719660945432) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 9371954894725486215220) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781959) (lf 1071971070926241872) (lf 16577781959) (lf 16577781959))) (node (node (lf 3154239499) (lf 92369916723224) (lf 8560181059691454447664) (lf 3154239499)) (node (lf 105564995944616) (lf 9371900838335818137628) (lf 105564995944616) (lf 105564995944616)) (node (lf 7718215763) (lf 1130511267736879112) (lf 7718215763) (lf 7718215763)) (node (lf 2007157) (lf 7674737322161552801800) (lf 2007157) (lf 2007157))) (node (node (lf 17044108140563) (lf 954857689941966892) (lf 17044108140563) (lf 17044108140563)) (node (lf 35737953558581) (lf 123156577386542) (lf 35737953558581) (lf 35737953558581)) (node (lf 778333) (lf 936833944576983060) (lf 778333) (lf 778333)) (node (lf 14093884494345342271550) (lf 9529917454) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 846763051944411276) (lf 117660831105100) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325151) (lf 8265105209906579554348) (lf 17114325151) (lf 17114325151)) (node (lf 140752589652176) (lf 1130533259848810532) (lf 140752589652176) (lf 140752589652176)) (node (lf 3440927) (lf 6494001593950499291158) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 107763145932836) (lf 1138821)) (node (lf 352291) (lf 1144037461594194016) (lf 352291) (lf 352291)) (node (lf 680003) (lf 954868679756480558) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1130511270421233712) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 3195235) (lf 140753058660456) (lf 110511187370117)) (node (lf 26941055082509) (lf 86871887822876) (lf 26941055082509) (lf 26941055082509)) (node (lf 1044945627757707400) (lf 7822320312737077985344) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 6493893499862860808200) (lf 7449976939) (lf 7449976939))) (node (node (lf 1225023082331226124) (lf 774708756574732316) (lf 1044949469739221048) (lf 1225023082331226124)) (node (lf 33538930286629) (lf 819741997224280094) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 1130531059214909452) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826975031351) (lf 8707538819708075819020) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488007) (lf 900818892459933748) (lf 100615985488007) (lf 100615985488007)) (node (lf 1564851) (lf 13423149128) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1130534358420930582) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 7674728318260832927758) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 130853024677926) (lf 2483101701)) (node (lf 125906229502117) (lf 810740302104395800) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276696404162) (lf 1144031961552699438) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6778560549) (lf 138004279394360) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476787339) (lf 3195253) (lf 8707908128071660404772) (lf 11476787339)) (node (lf 130303739076749) (lf 819740897712652316) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747531) (lf 116561655005256) (lf 7449747531) (lf 7449747531)) (node (lf 130307833233580) (lf 114358336749576) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 29138736029701) (lf 86866519416862) (lf 9445669823322025230406) (lf 29138736029701)) (node (lf 1098977826827436180) (lf 100066161770526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 65426780905495) (lf 1130500273023090702) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204310192311) (lf 7305703363693911605260) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 3825410071) (lf 900819985864613942) (lf 3825410071) (lf 3825410071)) (node (lf 4094074909) (lf 1008900880973807660) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 13288824902) (lf 6510338135) (lf 6510338135)) (node (lf 3211529) (lf 127553281785876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 13959299128) (lf 13221666949)) (node (lf 1035920284480454790) (lf 1143997876691910680) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 7896107282434980642868) (lf 1646665) (lf 1646665)) (node (lf 7986864231) (lf 1130534361507938372) (lf 7986864231) (lf 7986864231))) (node (node (lf 94567463469188) (lf 3539325) (lf 891809487940681776) (lf 94567463469188)) (node (lf 61026049777679) (lf 864776895462899740) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 137997836312584) (lf 53331750395977) (lf 53331750395977)) (node (lf 17047609574) (lf 8560081958509419560968) (lf 17047609574) (lf 17047609574))) (node (node (lf 117110136316053) (lf 116561320149076) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855638) (lf 9371954882630858309662) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510272537) (lf 10403086356) (lf 6510272537) (lf 6510272537)) (node (lf 7852630109) (lf 6124994650483552600078) (lf 7852630109) (lf 7852630109))) (node (node (lf 221203) (lf 1008911876090257472) (lf 221203) (lf 221203)) (node (lf 8523358271) (lf 105564659515436) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 17180917787) (lf 1843297) (lf 1843297)) (node (lf 3162391) (lf 91269531746326) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355786375) (lf 3293529) (lf 127556637229126) (lf 13355786375)) (node (lf 1044931881915957384) (lf 954846689524023320) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7047094345) (lf 8265006136212335362102) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 1130533264412213352) (lf 1908841) (lf 1908841))) (node (node (lf 9597698182) (lf 819744752580083736) (lf 8781587024572645507120) (lf 9597698182)) (node (lf 105564995944616) (lf 123155772080156) (lf 105564995944616) (lf 105564995944616)) (node (lf 14430150867) (lf 1130533257969762312) (lf 14430150867) (lf 14430150867)) (node (lf 7852564565) (lf 9445669789237164769288) (lf 7852564565) (lf 7852564565))) (node (node (lf 47832446984211) (lf 13087637548) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405154423445291032) (lf 864790095776448564) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 12765570287955020955674) (lf 1071941933398343700) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 141304358887615) (lf 127552879132686) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8117414155484147122316) (lf 1597516) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96718788228421268288241712) (lf 9371954890327439704108) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 827427) (lf 1130538757407031332) (lf 827427) (lf 827427)) (node (lf 3178789) (lf 7231916392896497319958) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3195187) (lf 129753378816036) (lf 1138823)) (node (lf 1400995) (lf 6346382606463792283672) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 954873077803057198) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1130517867491098672) (lf 1597603) (lf 1597603))) (node (node (lf 900803497552822404) (lf 3342691) (lf 140753327095916) (lf 900803497552822404)) (node (lf 59926403915789) (lf 92369446338588) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996939) (lf 1008911876090331200) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 6493920521460625080328) (lf 16040943819) (lf 16040943819))) (node (node (lf 82814444134824463330082835) (lf 864780749122306076) (lf 7674737355146901635140) (lf 82814444134824463330082835)) (node (lf 64324987297813) (lf 1008893184392413214) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 1130538755796418572) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13798700558169410289718) (lf 9395699724) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6715326495144419672198) (lf 954862087988478004) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1466539) (lf 1376332) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 11007123492) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 8781587005880947834894) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 11811618864) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 11275534360) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276495052932) (lf 7084369478396991160372) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638241445) (lf 134150821412920) (lf 15638241445) (lf 15638241445))) (node (node (lf 1946263563) (lf 3252619) (lf 9076590809066900946982) (lf 1946263563)) (node (lf 8707709976289488486540) (lf 1008892084880785436) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449698375) (lf 963886874261880908) (lf 7449698375) (lf 7449698375)) (node (lf 15906668716) (lf 134149546344456) (lf 15906668716) (lf 15906668716))) (node (node (lf 83418980732527781374738436) (lf 10603487262) (lf 8707908152260916215888) (lf 83418980732527781374738436)) (node (lf 31339772796967) (lf 7822284265248361283614) (lf 31339772796967) (lf 31339772796967)) (node (lf 122609976533143) (lf 1130511268139532302) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577896681) (lf 882782497342423052) (lf 16577896681) (lf 16577896681))) (node (node (lf 3825410057) (lf 12215148598) (lf 3825410057) (lf 3825410057)) (node (lf 499741) (lf 7379508371979579588652) (lf 499741) (lf 499741)) (node (lf 778327) (lf 16846028880) (lf 778327) (lf 778327)) (node (lf 3358987) (lf 135249863294996) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1543577607) (lf 3375437) (lf 16375513144) (lf 1543577607)) (node (lf 92919941079177) (lf 819738700165857304) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 1008905279020564532) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1130517868967493702) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 3441023) (lf 1098975073886732336) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 9371810766343270563868) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15034097864) (lf 1130484879457419272) (lf 15034097864) (lf 15034097864)) (node (lf 13651122103080490516530) (lf 1098953083654176776) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 117110136283269) (lf 1597608) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 864785697729937452) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704851481) (lf 1130494775867523092) (lf 5704851481) (lf 5704851481)) (node (lf 1711438234930348092) (lf 7305586271203111387150) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 1269907) (lf 1144019866924638272) (lf 1269907) (lf 1269907)) (node (lf 4228243487) (lf 954857684640301100) (lf 4228243487) (lf 4228243487)) (node (lf 12987084341976450695248) (lf 792723704772952100) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3375389) (lf 108861718052886) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 135253218738246) (lf 11208417415)) (node (lf 3154468875) (lf 8265105198911463276568) (lf 3154468875) (lf 3154468875)) (node (lf 114912455614661) (lf 109963377180726) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353597059760200) (lf 1130534364192292972) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1006739465) (lf 83567984533528) (lf 9445795912016963928112) (lf 1006739465)) (node (lf 3691405331) (lf 810740302507048990) (lf 3691405331) (lf 3691405331)) (node (lf 8929188018558074372242) (lf 1153059502443986952) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 78074720927756) (lf 16443662549) (lf 16443662549))) (node (node (lf 84023517546408279848181766) (lf 100066497314862) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 499763) (lf 12080971828) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 10403102742) (lf 2056413) (lf 2056413)) (node (lf 9445881521099733975230) (lf 135249460641806) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613777399830) (lf 14227767363) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664571351088) (lf 1008905279020367918) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 942147) (lf 1130511269750145062) (lf 942147) (lf 942147)) (node (lf 3326245) (lf 9445525681745670045718) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 9445624760937472376854) (lf 155655)) (node (lf 855771350710796430) (lf 14362894422) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922748) (lf 100060658843694) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876163) (lf 1130533259983028262) (lf 1876163) (lf 1876163))) (node (node (lf 4899020807) (lf 3375457) (lf 134154378182736) (lf 4899020807)) (node (lf 1053936882281627786) (lf 756691609286066204) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595147913) (lf 1144014369366573110) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 76974940848136) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5436219407) (lf 10200834072) (lf 1062957271447273528) (lf 5436219407)) (node (lf 16308936883) (lf 774706000413687838) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 16845471756) (lf 64327135043605) (lf 64327135043605)) (node (lf 1103514964915290292) (lf 5534689831825006821388) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 118208171548823) (lf 116559171977262) (lf 118208171548823) (lf 118208171548823)) (node (lf 417835) (lf 12215189558) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 85222217941014) (lf 1826971) (lf 1826971)) (node (lf 8658083905) (lf 7674638246268285353998) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1335435) (lf 3424567) (lf 96768163708966) (lf 1335435)) (node (lf 10773348923200854310916) (lf 85772107743256) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681115943860034904130) (lf 123151745384494) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 1130538758212337712) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 3342697) (lf 7305658340891777351716) (lf 1138699)) (node (lf 97318390292645) (lf 774704900902060060) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162629) (lf 9371900858127027437632) (lf 59928820162629) (lf 59928820162629)) (node (lf 59930564993069) (lf 7674521149379438624776) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 14161207443) (lf 10469531676) (lf 8707800059272789360708) (lf 14161207443)) (node (lf 99517816152213) (lf 810734799445983262) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054855) (lf 10403037198) (lf 6376054855) (lf 6376054855)) (node (lf 17114783975) (lf 129751768203276) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551422750854) (lf 12080021539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9224227824150015983770) (lf 15033761888) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 11812429872) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 90169885884436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 129754184122416) (lf 10000343173)) (node (lf 10847144912193109418018) (lf 94568200896536) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118210990497927) (lf 864790089602433076) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 1130512371275055172) (lf 16443547813) (lf 16443547813))) (node (node (lf 5167620109) (lf 3219847) (lf 7674728331454972461094) (lf 5167620109)) (node (lf 34637904994343) (lf 8264952078723155656732) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879407022094) (lf 17046683724) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 8523735143) (lf 6494001586253917896712) (lf 8523735143) (lf 8523735143))) (node (node (lf 99516339626131) (lf 1144001175226966046) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 7896161313535881281566) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 1130533258372415502) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16510779624) (lf 8707800028486463782924) (lf 16510779624) (lf 16510779624))) (node (node (lf 10268885140) (lf 900827140743299136) (lf 10268885140) (lf 10268885140)) (node (lf 12685058205) (lf 8264961094718503436332) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 16846274670) (lf 8523603999) (lf 8523603999)) (node (lf 3457297) (lf 792714902036152340) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764852231) (lf 3457359) (lf 127556503011396) (lf 4764852231)) (node (lf 97318121808009) (lf 7379562404179991855128) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729259986953) (lf 8265105214304626065460) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527))) (node (node (lf 3154370575) (lf 734172511369134104) (lf 8560172052492199690288) (lf 3154370575)) (node (lf 4362477615) (lf 1144000075715411996) (lf 4362477615) (lf 4362477615)) (node (lf 15034097864) (lf 1130494775062216712) (lf 15034097864) (lf 15034097864)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 7822230220957683957892) (lf 864785690951942188) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107986125593821334) (lf 105564391079982) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549285556453179416) (lf 882790749048438804) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 14093889002893308969022) (lf 90169483231246) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 85837127663780156267462668) (lf 116559171977292) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114341567) (lf 8265096202707324796972) (lf 17114341567) (lf 17114341567)) (node (lf 140752589668572) (lf 1130511269615927332) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522845) (lf 135249997512726) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3457325) (lf 91270471270436) (lf 548883)) (node (lf 8191210140077751713934) (lf 15033720928) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 565315) (lf 12214255662) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 96767425577008) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 3514795) (lf 130857453863016) (lf 110511187370119)) (node (lf 59926403964965) (lf 7084261378811794538524) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035209) (lf 123157516910646) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 7674476113383164837896) (lf 15638012073) (lf 15638012073))) (node (node (lf 5436219401) (lf 1144003925751349272) (lf 1044943972181000248) (lf 5436219401)) (node (lf 31339638579237) (lf 8264916051025648255006) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470319253) (lf 137998104985612) (lf 134704470319253) (lf 134704470319253)) (node (lf 65428660084791) (lf 82472767504396) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 100615985488019) (lf 1597486) (lf 100615985488019) (lf 100615985488019)) (node (lf 1548467) (lf 109962437689416) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130517865746268182) (lf 2056395) (lf 2056395)) (node (lf 17249067233) (lf 9002803819577788989454) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1089541) (lf 3359035) (lf 114360350015526) (lf 1089541)) (node (lf 125905692598437) (lf 7895918115857467949080) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 14227767342) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 114359611818040) (lf 7315693605) (lf 7315693605))) (node (node (lf 9597722763) (lf 3482023) (lf 9445615761434799013924) (lf 9597722763)) (node (lf 130304007577765) (lf 8264916049926136627228) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344237589254090412032012) (lf 9371954901322555981888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 9127264264) (lf 7315497005) (lf 7315497005))) (node (node (lf 29139004465171) (lf 810737553727979550) (lf 9445831951809099235396) (lf 29139004465171)) (node (lf 846776247694688404) (lf 98966650126366) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 47834326425623) (lf 747682759824424974) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 140746884644876) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677910037) (lf 1144013269854871604) (lf 1677910037) (lf 1677910037)) (node (lf 4362575901) (lf 819749693805674540) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 13154607172) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 107762072190996) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 140749300564016) (lf 11074117765)) (node (lf 127005875314855) (lf 963853888912736280) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035937878814244998) (lf 105565196386356) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986815079) (lf 1130531062973005892) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049477) (lf 3441021) (lf 8560226090190170095654) (lf 95118293049477)) (node (lf 25841409253391) (lf 8264961085922410414108) (lf 25841409253391) (lf 25841409253391)) (node (lf 663629) (lf 123159664394326) (lf 663629) (lf 663629)) (node (lf 139654017663206) (lf 7231916385199915925512) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339658901) (lf 105564391891008) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633159703) (lf 117658348077086) (lf 65424633159703) (lf 65424633159703)) (node (lf 5839167561) (lf 698140415546802196) (lf 5839167561) (lf 5839167561)) (node (lf 2056435) (lf 8707529813608332689422) (lf 2056435) (lf 2056435))) (node (node (lf 1269787) (lf 954868679756505152) (lf 1269787) (lf 1269787)) (node (lf 4362592311) (lf 7822284272944942678060) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 16509747227) (lf 17114587351) (lf 17114587351)) (node (lf 3178773) (lf 891794094777892884) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 135253084520516) (lf 9597689991)) (node (lf 792726454291169416) (lf 105563317338136) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7047028805) (lf 139650057355316) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1130534362313244752) (lf 16577781927) (lf 16577781927))) (node (node (lf 3154370575) (lf 774708756306296856) (lf 9076689893756261417008) (lf 3154370575)) (node (lf 11879678120) (lf 8265105201110486532124) (lf 11879678120) (lf 11879678120)) (node (lf 5704933395) (lf 1130512367248523272) (lf 5704933395) (lf 5704933395)) (node (lf 7852679253) (lf 8560181037701221892104) (lf 7852679253) (lf 7852679253))) (node (node (lf 30238650343447) (lf 1008900885470511148) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 1376302) (lf 31339772813337) (lf 31339772813337)) (node (lf 761931) (lf 1130517865612050452) (lf 761931) (lf 761931)) (node (lf 141304358953199) (lf 107761669537806) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 990878240020267148) (lf 622627) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 117659287601196) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 1071946881670430756) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 7231871356900223533078) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 108862657576996) (lf 1204357)) (node (lf 417827) (lf 17046986878) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1008911876090232878) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 891809493645049904) (lf 1925283) (lf 1925283))) (node (node (lf 110512261111941) (lf 3228003) (lf 130857722298476) (lf 110512261111941)) (node (lf 59926672416805) (lf 774711505353801756) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044949476249747592) (lf 8265042170506912530496) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7315742763) (lf 8781289765007005958152) (lf 7315742763) (lf 7315742763))) (node (node (lf 1225023082331226120) (lf 89620667023388) (lf 1062963868517138488) (lf 1225023082331226120)) (node (lf 31339638464533) (lf 864777994169073694) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 1130533258238197772) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 65427854778423) (lf 90169349013516) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 118208171532423) (lf 900818886352986164) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 1144024267790205000) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1130537656955863062) (lf 6510321749) (lf 6510321749)) (node (lf 141304291655872) (lf 9445615749340171108366) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 4630585349) (lf 3522875) (lf 134151559610406) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 819747501359153176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954873085387358340) (lf 15033172014) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906709733) (lf 138004547862584) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624270987) (lf 3277173) (lf 9445795905419894161444) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 85767007617052) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747527) (lf 9371909869724328706120) (lf 7449747527) (lf 7449747527)) (node (lf 130307833233580) (lf 127552476479496) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 46732801155093) (lf 954852741804097566) (lf 8781695123058330501190) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 9371765731446508404766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 85221681070094) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805189939383) (lf 7674638245168773726220) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 31337759285257) (lf 31337759285257)) (node (lf 499765) (lf 11543101484) (lf 499765) (lf 499765)) (node (lf 794719) (lf 16845946950) (lf 794719) (lf 794719)) (node (lf 3260681) (lf 129752305074196) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221798021) (lf 3260743) (lf 15570108472) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 7379508360984463310872) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 109963242962996) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 1130537660042870852) (lf 7449927719) (lf 7449927719))) (node (node (lf 94568470126730) (lf 3359103) (lf 936845484885475376) (lf 94568470126730)) (node (lf 91276186993368266130636814) (lf 7822284264148849655836) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436448841) (lf 138004682096667) (lf 5436448841) (lf 5436448841)) (node (lf 139654017663206) (lf 9002803816279254106120) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516339626117) (lf 117659019165731) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730988573316399126) (lf 139648580960286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5839069209) (lf 16845537300) (lf 5839069209) (lf 5839069209)) (node (lf 7852630077) (lf 6493929531958414721038) (lf 7852630077) (lf 7852630077))) (node (node (lf 221195) (lf 12886237248) (lf 221195) (lf 221195)) (node (lf 4228309039) (lf 9371810775139363586092) (lf 4228309039) (lf 4228309039)) (node (lf 6510338129) (lf 17181925504) (lf 6510338129) (lf 6510338129)) (node (lf 3277079) (lf 96767089967126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134610055) (lf 3342681) (lf 129755660517446) (lf 10134610055)) (node (lf 1044931881915941000) (lf 10201169944) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436416009) (lf 105565330604086) (lf 5436416009) (lf 5436416009)) (node (lf 1621353597059760200) (lf 1130534363923857512) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10604372106) (lf 819738699561877528) (lf 8707908134668730171440) (lf 10604372106)) (node (lf 1466419) (lf 9371954881531346681884) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 1130534357481406472) (lf 16309199059) (lf 16309199059)) (node (lf 7852564533) (lf 9445831918823750402056) (lf 7852564533) (lf 7852564533))) (node (node (lf 47832447049751) (lf 1144008871808360492) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405158271937331224) (lf 900818892795478068) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827037) (lf 1130534358286712852) (lf 1827037) (lf 1827037)) (node (lf 140204310388927) (lf 129751902421006) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302559) (lf 139646433067075) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 139649520484396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 792724804284579878) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 7305703369191469744150) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 130852890460196) (lf 1204359)) (node (lf 1466531) (lf 702645107840745496) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 963880277192015918) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1130531061630828592) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812293645844612) (lf 3178857) (lf 135255903092846) (lf 900812293645844612)) (node (lf 90671650296583557193433100) (lf 954855490448949276) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 614411) (lf 12885524544) (lf 614411) (lf 614411)) (node (lf 16040943787) (lf 82472499068936) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 85767007789084) (lf 8560181070686570725444) (lf 10134659219)) (node (lf 93089501971846011145191444) (lf 10603577374) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 698139315632504846) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13798732086115580952630) (lf 107761535320076) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7895918115861830975622) (lf 963869282075697204) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2056371) (lf 139649252048972) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 16845668388) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 9076734911060837531662) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 107763951239216) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1144006674530418712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 7379517383576880857140) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 138005084799032) (lf 16443613413) (lf 16443613413))) (node (node (lf 5167489035) (lf 3277175) (lf 9445525690541763067942) (lf 5167489035)) (node (lf 8707709974640019669132) (lf 10469359644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449665551) (lf 14227767372) (lf 7449665551) (lf 7449665551)) (node (lf 1957999) (lf 135249057988616) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 10940039198) (lf 8781695128555888640080) (lf 83418980840614172431630340)) (node (lf 34638441930791) (lf 105563719991326) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 891797947900542990) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001705) (lf 936825693676175372) (lf 17249001705) (lf 17249001705))) (node (node (lf 10330428896601853558792) (lf 12214362166) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559221) (lf 7822230229749414133804) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 15570526312) (lf 8523604055) (lf 8523604055)) (node (lf 3457291) (lf 140747421515796) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2617319431) (lf 3457357) (lf 16509747256) (lf 2617319431)) (node (lf 128104447402149) (lf 7822239225953552613400) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436416071) (lf 12080218164) (lf 5436416071) (lf 5436416071)) (node (lf 16040927463) (lf 1130531063107223622) (lf 16040927463) (lf 16040927463))) (node (node (lf 2080497675) (lf 3473791) (lf 1107982273275691056) (lf 2080497675)) (node (lf 91277957943850287122137102) (lf 7822320292945868685340) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15034097864) (lf 1130485978969063432) (lf 15034097864) (lf 15034097864)) (node (lf 16577896691) (lf 1107960283043135496) (lf 16577896691) (lf 16577896691))) (node (node (lf 6641530511650192507012) (lf 94568939110444) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 900814494748966956) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510157849) (lf 792718756500865044) (lf 6510157849) (lf 6510157849)) (node (lf 1711438234393477180) (lf 7674521152677973508110) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 1269899) (lf 963880284506996808) (lf 1269899) (lf 1269899)) (node (lf 8523341871) (lf 963864884029259820) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490641) (lf 1130500274499485732) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391773) (lf 114359276273686) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 140750776959046) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 117657945423896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595147973) (lf 9371846809433940754486) (lf 128106595147973) (lf 128106595147973)) (node (lf 197919140266056) (lf 1130537662727225452) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 3288457229) (lf 954852741401444376) (lf 9445831940813982957616) (lf 3288457229)) (node (lf 7717969971) (lf 819747501761806366) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 698136016963354636) (lf 1744981) (lf 1744981)) (node (lf 16443662517) (lf 7231763265011608305676) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301523) (lf 105564055535662) (lf 87421443301523) (lf 87421443301523)) (node (lf 499755) (lf 864791195288076342) (lf 499755) (lf 499755)) (node (lf 1810587) (lf 16845553686) (lf 1810587) (lf 1810587)) (node (lf 9445881521099197104318) (lf 140747018862606) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10551960982613777399822) (lf 14228676692) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 141300197744817) (lf 12080021550) (lf 141300197744817) (lf 141300197744817)) (node (lf 106994141370981130044981282) (lf 1130512369261789222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 936831191234314262) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p37098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f63a687210efa160437540f98bba1dac46b8886810f230c3ed4085883214fc336845280b318ec21a400980ba017c030805b010e02140849077027a3dc47ee9041205a016410d8db706ee192c337866b20f20024128835d01f11e06314822681f303e410281850f0228cc3658a3e8013016491c90750012000412d90170f46414a1bbc059247241d410d80090002095412c905304b60d7c80b907d0c52193c1bb413d80ba017c02d8059083204f46be8f531faa19c407c845323b617441f4820a827b1064085805f00b6016409e8f73205e19c48e291da827b04f40848085010e017c02d80590ffa20b481a866923f247d423e902a905b0164338923923b6475c1af8f751ef23df432791f50da211f434c8f6f23723dda3fecf6b23ae409a09ed0770212042c042808700be01640048001027a410c817821b0ce248e412a908104b6193482a90190f4718a41bbc67d1142228c3cf87a30fee20b4113837705120fbc178413d80be016c02c813d0ffa40c491c91d71ee940c690990308ffb04f420c9077010a021c02f805b00b21ff47b491f901f240ac23e844d0332061c52d47fd80b219c43fe91d7a3b619c420c91c581f2066422947fda3ea086c23e8f6f0ffa475c8e28f67095a3d2c12d8f7700a60abc321823a827b10640848085010e017c0308059204e19c4909845323ea4114291847d0c9a40fc3fe800b027a404427f85011f56412c08f8053065a05940c691e4a47b0fac3bd523b8a1614442c95239843619941318254a417193433f400b8016000490552378e0a1d1a91ac30306c548ce02a8164a4630ec41fc522fa42e20aa916c8c5113d21ce3d188730acd48060ec9200a4571d343c05215915a20b283bc05d00be016419d9077242a476c7ea507786760424043805f00c201640048001208240b410d825904a21804305864b0cca096c83a90170c5219f4450879f0fee089c144829d0d6e41da90ac10902160214043805f00b6016420c922b205e3da481380f5002a47e4815847d23ea180421c51f980b2484c818841923f240d433484530a7e48543279038a3f3016490990310c9a106490a84530c02182c336903923f212b43fe9033201e0abc35b521580b2484c81886270a464852915c33b00b2476a914c47d23e9485690a867ca44f17542715225882e086402b802ca44711fc90852218c8210f290fd21d0cf946fe0038001237d1f4646387d09a93352c6a48592a43b485c450521b8c92015c21c484f910a213a09ec503000e000409e51bf827e46fc2b3521990e2485e46387f6946b0db451a521591461e8c27188730baa15a2909c4832423198c8fa520f8a0629c2906c053065a05923fec64d0c4e002400091d70cfa032445382270f4f1e9c3fe40b983be02e28e2c50300160004313864d2389482e31391c58cfa46d4216413d8ace471443888c7018e1f4409e5209818e032455851b9895a46e2903c8a3240b22b44395203816e03ca900c593072607d28ffc419089947d620c844ea3d310648fa4d33a36634ca3d7c7f30bba1ebc44847e9a3d21fa28fec4c323f71eac3f75177910e1772433d17710cd47e632791b8a3ef1d3412c866b0cde1e028fac671089d47ce3378256a3e3086c12c51ef824a06728f6c11f0339455e2d69156a3d70f240f851e991b2221a8f3c159029200b28f2d04123b6409a0f8c5af03e1478e33691e18832114a8efc3c105d6100a8eec4190ce2114a8edc21b0ce209628ecc3c1080d475e32691b8a3ab33143c98c9ea39707648e5486391b2218a3e9c8ad0fa522ae45e88aaa37f46fc3e851d3918e21228e8c67104ad473e3ef88888f571eac433480d919a20323d8c7b110c6131a8e6c8cb11111ea63d4886ea3970f0c0f951c9909e22143fd51c78d1e12628e2c00b000210a48e1c567238321248dfc8c710e146f641088c30fc146ee34787488ef71d343bd51b980160004313842b236f19f48dac849118e22828d9c1db03be03ca8d8c6990d6946be41088c3119d46b633386cca357184c36651a98c02180c36651a7a2a6234a8d2c8d71191468e1e08402a3430df41aa519f843a087c1d3519d802a03ca8c1c3cf2305466e8c683f6a3331eac3e38114a32f20f43efc8cd0fbd1f2642181150f5b1eb43e45195845a0f1415b4127824e082a40fc8cd103d464e20d841d0b25464609586ed0a35463e0e885a903c54636465883ca3170f1c8c4c14f07f9461e15e822d05e546160f981ef078e05928c1c2f906a946062d4875ca2ff05540e6517d83b60614105517b8c8a10ea8bcc7f50dab23143ff46d38da6182c36a40f781ee007407c489391c60fd4422c7af1089206e3d7881a8f371e6c44985fea2e345c43b55177915e237a8bac08d031306240e5517385ba45c646f8817915e205a409c8d9102545be08f802c841b076c106516d89ea146a465c8cd119545ae03780f2a2d320ec8b3c8d90fd1459647087f1911e1fc246bc8d911ad458e05d82bca2c30e3c1b1515f877e100a8aec5ff113e2314449515b87f2456646b88d91075455e1e481f2a2ab0f441d781d105c60fe4062884303ca454e3d687e4a2a3074406281e5229f04548a6c7df119a1f128a5c5b70bb907c60ec815103e10ff60ec81f087f70ff41bd83faa29307442ce83af03c5451e0e985bb07a607f28a2c0990399450e1b883cf07f5) (ReplayFast.packedGroup 6 0x47829b6c57507164db444052e388de4b8a9bbc66d23e9113620c852308994dd602092e2a6e701d49b8c66923e948b634c86b28fff19443ff922d255d4dbe32093188fcb1f941c5936d911e20d29b5c66b0d994da61868164900f20e440348538af215023ffc21308221ffc429824b08860cec29181a2a4cf084c90582cb24cd49a610982cb24d14d9e0d1802501e94d963128676a6c70fbc1bc51b5808249148da92e281f316e407c5361a4ee4d7e932867ca6bb026c00a80f4a3e7086c1af91f2a6b71e7442a5325a64a05ea435c8cd10d54b8e207862725c54d668cb83f2a6a310449a851dd81024772289c1230b251436289850ca6af084c16a8248885b103c21653558426092a98dc2130ca64c6a949c07d04360d7c9495353806606e404553518a56110a973c21325cd21be2ba886f118621f29a7c65325e94d360598592a69701ec8f053498c4e4d1e326867aa68b1894957469b8d36164a950c7bb254219ea9a1d2a10f754d06935808aa67f198c22a91f4a617106403f853f08a14b2e03492ca912b198c227c41900ea113a3ecc05f0cb64c2a006c6550d2a1c7445d88c1118e20e444a87d90bfe00340bd533d8cbe1a4299dc26d0d2122a646388a8a6730d0c9219276905f2364417838aa66f1a2c30f52f584264bd2990c52b26414cd631b91b0a667184c368532188221974990933186824bda997c04701394cb620c8663090e113a8e8c21b23a14c2e93b86d90e3a4c2c403532b8e620d9a994c1c101411486023809a8a3b14742bc8520a62f01b498b532787820ada992c7d9107221da991c7310a8d10ee20b843aa6434bbc221531f8b5e07ba98ec6030da11f5646287d48beb17d42f7931b8682092a98cc41700a210e298bd2f325de49de10992769093212428188c710e215aa98ac6950d614bbe9778858a62706340e553118e42187a987c06125e54c3623f8690a61720e44605309918e22542ff42578436095a45cc8c511714c1e001817aa60b009406c53038426017c93bc65b24ed4c06207803708594bfe34c86d0a5fb1dbc36952fb8fbe1faa935d26b10911c7e0f481668e371c7c2fb871aa5f300dc92c52f78426197412552f585920922979c4110cb214a422152f1913e19ea966c3ed0ba6082a453c8a7100d0ac63298341259a499497542a985620aa41d352ef910a2012976c2b301a94bae311867ca357199c8d58738a5d3494c44f52e78596092292cc40f0c62140421645498832120492c45478a8e16042a451e9810247a2972c4f50a894b8e281842ca2f7105c8bd52e180ba05ec001808aa5bf0d3c96648a79072229c33c52dd8cb214d422152dba55e018496cc8a525af022c3dcc8850f710da6336807508a10d9e1b3839506d14b560229296a48f084492352cd84264b32969c2130686092c932867ea5a3005c009819ca59f004c0cf526d84260924936808aa59b194c034824a8897106422552cb8426046c0d68341049605ec40187d7915a1f5a964c07b089d0ce6394872b03410cd619c838f06694b1e2d592c58b9217928e8c08123a14b0e0c385d10a894b060a885af0a354afe1d883bb17754af6022809b003a03520d2c1bd03723eb20d0c1a5003e068291ec72b24794aee95d8fad036a3e8295dc1bb035e3f6295cc11f02bd1af62d585e48d731af430186b8a56f16940648fd50d5e0a8c95ac8d1101f22bc40752b383de047c8c252b1899e29da957c6510cf94ab639d851aa55709ec16e52a98c9208fa286c50d0b254a9e05780d084b30fa412c52a5882e192411f815b08794a8e08f819ea2e345c416e52a19072229a94fc4cf1989089e108803b053a089a94ec11f02c94a6e0ad8332a53302bc07a5297815e0352093c1db024e164a943c149250d4a5610d92938cde0962948c7950bd54a3e07a8281015e0afa946c4170b5610f22f6c2eb014917ae2f685770bd520de1c58847106d4a2e1aa88dd104f230c4135289882e191421e85af0a2a0ff2943c5af07f94a1615c82c10502034a0f9c1d903e54a0e2e685e4a50302bc069527f83be076406944f789ee1baa93ec855116b231c45a527b815e03ca93cc21d050200b293bc343049549d6010861ea4e710440368442a4e31fe445bc8ad116d49be10d866b0c3d49b636a87b2a48301bc92047f78fee49ae46387b4a4d319ec933c24924cb1b5444f526390a623143d95261803e497e01280f2a4bb38fc18b8d78a4b7233c436c8c310d94966025843a8dcb187c3a786e50b25495e00887f5118a1e6292ac3d107e910ae207842aa4a72314429525186862e02927c211044d4936038809ca4931d3c924524b881e189c235842aa4931b842c95247862e18a401f8228a48b189c237867ca4870dd43ff88c51051490605a80f0a47f48fc08680ff1ee548fe77e81071e4547e608f8160a3cb126c2cc84ae81b7174c1f6877e81af035c00a80daa3af136408a517d87d245f28e2c74d0b9e1cd43be51b983a60f640b781fca0ef074c1ee80ef03fd40c61e892309fab0eec357875e94670ec42cd85b5105b17741fc87fd911a223c421420b83b6082a3edc5cb0e9a1e4c1f3877e881b1ea43f6440b995a1e1c669416983a214140f1416382c6005c0b440a5881a0e3420540a3814a004c05147a380aa10da3cfc7b50f3b00443cf879c88a71a74251437781660352042c07f0109)) (q (ReplayFast.packedGroup 6 0x517e216842b0b3e13aca2ec4b110be20c2a2dc25f2821510631d9440a5cf195c973545586325152a2cc07f2421515e31a842aa88f198ca2354558c6608a2a29c4890d2151461818364a89f08a4917d22f06e951362819414a897195c124544986ce0d045c0544789064b22a22c6630d21510e03e9410a88311fc21c543f88c219eaa1ec3c703d950ee8db842aa87301bc94c543780760a54927543580820c5c114543380d20d049aa54318086116ca118228a85f4fd4450542d8aee1512a15c181025150a60399410a84f18f411d5425a5ea49949225423a42e228495754218ce24df2a0fc5810bc95076021863528360c5c42887a70451506e281842ca8330c5c923922f06f1505e32993eea82b18d492791c90859504e90f8780a823199412a540f8c9208f2a06c3c10806502e1cb82bca813012c245809ea80f192411d5405855a08eaa01c1af28034d44295887390e6215a9adc11b015200e4208935b26a14ffe0248236a7fb491c9fdc629243d4fe690b88a10cf14fde039826101354fd690b8228a65b01d499653f38096123404f4b8586ce0d045c253f186824ee29f7c0430c5219ec4509217249e4fb614492d4a7d718a433e5369808610b411484ff26d14e4e3299392a7d3017c9a953b58daa03d497b802527694f3e02093cea7cf19ac8f8524b9142474c267924aa6a301ac9a853e587c610129f1c80f0f994f86181832ea7bf19bc12a53dd8a2a10f29edc60b0d6502c634f80b1050d4f661f28408a7af1c1428b53d58cbe4bfa9e9c51702c94f46253924a885315ac8e08428a79f140c21453cd87d60e9a9b0cf6726c24f347b3531b80d24c6a9e6c075203212ec8f08669203d4f2e40e87dc9093212442353c98cd247829e3c5ab0a314e4e9c9934e94c306d41a2852d14c14f168e988a10cfd4f0e1f693c18ba608329dfc33b04954ef644f92aea777229433f53b98c4e092a9dbd1d3114249129dac33b03454e3601e938ca76718c421653b182e6110a9d7c04b0c7610e29d6c3c307f94eae1f28206a7534ba433f539fa73e405a9d3c5830bc94e96130807324cd4e8e3f985748d0310e421b86450a3519fe34085ef0cfd4e862e68208a6c34d8480c539f8a563f4a8bdc51522f54e7603a91fea73701d48c153998cca1a429cbc5d3041d37a66f48deb0b254e5631b8690a72749949c7534f80ca4d3a9c8c65304914e3e313867a917b019445e52efa5de4bda8b0d16108094e36254924aa6eb1d2c36f8748a6c312e480b53458c4a1a0299cc64108714cc663e8a7306de315a990c65126fd4b761f492db8b9a0832969c79501494ade254803d0c4e46dc92552b38f1e17aa952c33b0e7149b62d681eea4d3160428d52678cd609528fbc6230cf11f4e3e98010a3cb1d0405251858ce211428c1c66308a105a62ce8168a2a3194c9694a3380be49b2472c46725b523660ec92b2919b086495248c78f1628ca462c1d92309230e1dc9150917f194c93448bd8ca6499a459c65326c122c602f9338915f01b499048ad87764ada44ec21b23ed226e23193449133197c99d47d986861f6244bc05f25e917d603485f4911f104496e488d80da4cc23c0c2110f01221626691e483c707440f141f983a607e20ffc1d303fd089610882248457084411542238422088a114c211045107960e881e483cf07440f34427881e109a214c40f085110be207842e91070db48c1420183a608020fec1d303f907ee0e981fa88871044221424984260922123c213048d211e2379374823b211c08e47f3908e1fca3f3c8470fcd1f2e42387ca9017223c40547bf911e1efa430c88f111920e644788608f7720e43dd47a5910a1e9243ac88510e9216644288588f4322bc3d0485f915e217a3e3c8af0f8d21f6461887c9043230c4104809919a20223e0c8cd0f81207646c881c815b2364056482391b2208a440c8ad11c921fe45688be8f7b22f43de4301918e0c023ccc8c50f311b7645986dc90fb22c436e45ff913a17fa43dc89b0bfd21e644c85fe906b225c2ff4575910615d2419c87d0ae920c643f8574903b21e42ba480b910215d2404c87b0ae90e2e41a838a8f9b20cc1c547c190620e2a180c81d060109fe405827e8f7b202413f411d8f9a0472056c7bd01591efe3e080ac8f431efc05640118f4200423ccc79900211e963d28010a63f076498f538b8b5a4a0a97bc06d25ed0da620c8368a61f119498752c988324b2212cc21b04b14aa610c92a889ef1d3c27b42278c5e089a229c41b08a54e262e290768f47105c3d15221882e488202cc41700b1455e0ec91568253077409446eb8e9e1baa143c21d050d1de63a687788efb1d343be477f8e9a1dfa12ac21b04a9094e10d82528947106c25141ed83b207b20f7c1d903dd07d60ec81f4847f086411f423d843208f211cc219047108ee10c823a84a3086c1284437882e10da21ec41708791a863a886a088a31064228430b843e0c2a27ec41d09f908de10c82368413076c104420f83b6083a103c1db040d46061de91808873105c21c4435882e10d28f9c07d23e54c2e336930aa70f01e491c51c587d6471206dc74d01b5476e04091daa437105c90d5385873a0e5c1b1538389ea15029c0c17f00594dfe23791b48497194c109935f04950b0619483a685770aec1c882c0a6fb12048fa537ba4b247042b5537980ea) (q (ReplayFast.packedGroup 6 0x493aafac1dd03be086c040802cabe701ec24b55f18b8e07faaf7c5a9077a1d7aaf6d16907ed1f4e1658c0e827f1f4c09f55eb8cd24bfaaf4c7290a81579e23288aeabc706cc295939a9b4f56c46d38d0501fe0424693806f19c156c66d38d0501fe56c2986c0430c6a578c98649c787e2271a6f7cdef097e34aaaf2c6410096122c21c55e3a39210aa9fdd3fb28e5578631b86b2abbf193431393f8a72b19949ca55dd84ca0952aedc31916b535262c885870afe16348d98d48abb30fc42ed8b8aabaf18dc35a559380a6564aaeac529140d574e28089549c8b11c42328e44aba312fc69d55cf80aa4ae2ae6c0610885572e1968166ab931a6493755c78c4e18a470980571bb95716327867cab870184ae0c1bd011556fe18c8343132156f630586baab770d0c5b955b3ab66089aadcc45b255d56de22a867eab6b12b4239842aab671fec3dc949e81f703ec69f55b183be076c07d8d26ab5f017c97355ad87a60fda439c52910e64bcaad5c67101020952ad4c0cb03c9569e20e84190a855696320863f0a2d568e2e8873103321512ad0c3cf06a20fdcacfc827107d56763a8869d0b25566e2d780b7015e164c1c981f2ab331674a7455978322065c016559589ea1462ac9c32d2af51ab635686a722b9562613d80eb2b1156461f485d10332082aac7c59d2b0556362e881870411562e2e881870415562617283df0d9645c2103c3e9032a081aac3c4d30b6e56162ce95830b13473c2ee45838b12160c2a25583877203140f2515da2ba19eaa5bc5a5296e54daac0c14f066955d61d682e32ae955fe33a8746aafb184c383557b8c8e08faabcc7290b9e1df2abbc151263d553e1e3954eaaeb09ec15155738f0617aaab8c4eb1039555639a9554aadf054428c556d8316072aab5c5ad231555a636582dcaacf45643b4517387ce1e4caa4476d8d9645cc3b655658cde094aab1c27b05ca22b2ab0c6f90641557e023809eaabb1e54203555b85c24b4aaacc5790a89551e2e383e10e2a551aaabc5ad0f265542aaac18d06c9554e1f085c70ed555462e585e6aa9f053c0f6554d8c8608ea40dc2dd10361312a82c12b2a09552e1dc94c50df21f9c46a9536aa930efc203554782ee1db48b282009033206416e55458e561df2412c7c1104a0d4240cc7f11031550e1e18ff0aa830efc7f8553f8b565322a9ec3c3080d54ee40982dcaa730f6c3b455378d5e16943b055358b961e3c2f34fd58b4a3f52a99c6470e8d12c624d84b08bd317242f4487b8f4a21eaa98c6ed230154be1ea8768aa5b1a6431f86b2aa570edc37c875caa53499c1b35527845a0cbaa92c3030665548e8c6875eaa43055428d551f8b5a455c1fe804d019a050401651af876e46bc3ae551d904e1fb2a8dc5ad07f954662e585e4aa2f0adca8ac6430479544e1f38406aa2302340e5550f87ce1e448ec550d877a16a4351875eaa17053c1995509845a0cc2a83c4f50a8554163768332aa07126c262550182aa0ccaa58c605296153fe27085eaa9fb0f9c3c88408a9f701fc8f654f9a3f61312a7bc3e3080553d62e6917c85434ad415054f387c21da4a78d16503fd14c607785c50d96131443288690f5620243f988df040214c43b654ef8b86126ca7254ed8d460af2a75c6cb0ed553a609881e2a35f46bc19054e78d962dbaa72c76b10ce1312a71c39d0571538627a8516a9bf02ec0f354dd87ce1e4c20454db82b60ff2a6cc83911c1535e40588e0a9ab16b49d654d38e2a1da2a68c7952981533e2d594c10b02145aa66c2f9105d532e3c180a4a99317242f354c7a97e12baa62c3b30b3e032c09c81e6a98732fca60c5ab0bcd206e40d8868a97f217c3f154bd8cda113aa5dc83911a552e62518592a96f234442f84b0a96b0adc14186b2a967015499c54b18c261aca11bc053046d52be0b5870906c952b63d584c2a95716b48e554a981de2dbaa53c5ad03e5475e03f91fe9fe30f8c2034ecb8192039c17281ff23ae3a963e387ee9d433fc4752806d00d63a82752cff11d9601a47524ff180ba017c0308ff0a737017c232865d0116498c221530d8c6a50da3e6c1c125451e860dd85030082470c216449f8c7a012411d434d890e4e6a149c63b26190a2ea2a8319245d08460219455239249620f5c04d02ce07640f5859282eb084420887b50f66485c36a9253249e4bdc221829305160d341a381750f9a1e7424f87a0a94b0cfca4e516f80ee45baa51c65d04910486090830aa94301e49f3525f80ee497c0d3549f8012022a9c8c65300be4e449aa82f907ae527616e88170f99526e03d9370a93318f43485497806e06f49a0d34124b14b8e019935324d64b8a9d9c5072765525601b88e4a9271eac418526780f2499aa48c7b9114a523e329867ca91b194c922548b8a46112a999c60d2665522601984712835521e027823aa90b0ffc1d34223862e088aa35c64928d5520e3fb8228a6d318d49b454818ba20832371c6e3061551fe02693dc8e3f013438f547d80a6191c196823ca8f71334540547980a210daa3bc7b9114a4e3aa3ac629255d51ce3149436a8e3192402b843ca7771ee49dd42878d3e0a1aa37c037011551b609184fca68f18a49a3546b80ae10eaa34c2d52721233646680d0a8cf11f498c54658356022aa2fc62728bd518e31a924f05124a5aa30c63b09124c628bdc05522f5) (ReplayFast.packedGroup 6 0x47263a587450d124722b2dc3cf2335596642283f6acaf460409586ed0a3959562e081feaca70bcc827565181ba0832b27c0e702de07e2b26c3b11faa22b446a83852c9721141fc564987d20e9ab23c16b038d591614186a0ac871fcc9b45405809e5012a6dc3c729b559060bb85c103f958fe0aa851cac7b16a4ac1563b873a0afab1cc327057d1bbe3779308ac6f0bcc15d562d8dda1c14b16875cac6b1c94397861eac670324151563182560bdc199562f902620eab16c5a1199558ae1e383fcac530264b13c22d04ed3b2e1ee8ecaa8ff1914a3f54258ca65092466c0571199384e22d8e129a5f11c469756258ca64baaacdc1d92b35570602f95c0ab871194ae155b3807656caa18c635286150fe328943eab13097ca2152b788d64ada9c9c46b272521262378848a77311bc9dc529b8e0a4a6aa71c5af29c555be31295c4aaab0facaaa550b89ea55baa84c5c32b1153ce2e394f2a9d30f1ca85549f876a53a2a34c031293d514e1e29508a7d311ec9f44223807e088aa0dc63b28a5505602f9468a5eb010ca0a52ed8082506a3dfc05125d9075603292f4823b075408e41d783ae1efa056c1d701590c0610b830084ff085413f47bd842a1ef2ad4c3b92b5154a62e39528a9a70f6ca6952d7877a4b5aa2bc04328ad4e561319394a94701b4a51552b8b4254aa97cc47125f14ece02093b28f9b01c43e65537877654daa6dc5af29b5223e035888eac470f9496d5621878607c270dc6431c3537de3228df6a80f015ca03449f84d6127a9d7c48d275d46160409184a553015c95455f587c2459c46b95f4ac3f0f94ac555f58b8e54a40fe870902d61512ad4c5a72b5157462e685e6ab930ff40f980af23cd571e0ac81f4a5370c0c94d552987c21da2a82c3bd0b521f7c46581e32a0a4602a69c5bf29a554862e583eb0ef9547e2e3916711ae07f41a28768a4eb169c93a54e382b6519e382851aa8bf0f24a8f544d82de451a2b8c72b06c90d2646b876b0ece15c41a4882ea86b174c1f6922b030a54a48d9413f83fe3a9408b40a9815200e409f53dd8b8205c40fe51a1a2ce20ec3f6882706e20b9c8d083f2a72f174c1f6877ca6d3126c2cf8574a67f15dc2c087052a414c460c283e906c14b8e1e2822d29c6542296bc5a903c949d606381e4a41f17143be8779079a1afca7c81fea3931c9c98851b387da4e5a736c387079e39341f94e53879e0b8c13d83f30716393619e82d69c931b2c60f4e4580e6098404f4e2f8092099caa64e1b809e0ad411f4e178c7e5722709c0370c4e23943288627255e00dc450889f23a6494c21685512b99096612c820a9c1f00d431488e48e3f01340f493050e3d38068e9921726d137de02a93dc9bdf123444a4ddd808618d42164dbf80e2047c0e081a29b6b01cc9ef41ab83ba077c0d54d7d8cd21b326bac01323e9359e9af82489a7f0d041254ce18c4e11bc45f40fb81f634fc6704d5f9b5e11646da4d3f9a7e369a695c6351a5534fe69f927e9a9305bc6be4d3f80260114ad84d2b808634aa0e7c0430c6a493a07dc0fb039d34de01192749a5710ac8e4924e9a3f122499c40fb802656c402880fb1c2611c400995b1009a03ec6af804f1bba0144709941d1c1d03ee00995b1009e01440178d2b01f635246b38d3f00c234dc68f8d751ada37ba6bad5d11ca5347e00995b1009a35d425f8d1e9adb34cc0db92d70ff534fe0818d3e9acf004cad881db24f5352600995b100a2391207dc0fb27aa370a695c0fb0026484c6954d2f8372483a695cd2b002656c4027804d00a2043c6974d338c6a50d2697ce491ada4064a0e8e2e9a57004c99f80fb81f611ec07d8da71b8611549b78e4c83570864027802c81f736fc6d380831b8607640ef80fb083234cc695802f006e00d4afa81ab01b237dcb0f4d2b81f634bc6d380fb1a5610646a495f500a201340278d669a93369c07d8d331a5635246e181dd03be46cc9128df7203239b470d8e010c52385a8d9d1b31c26040c69d4df78c82519a695cda71a563526009927e9a5703ec6958d2fabd6370a695cd2b0c4e369c6978df700be49fc02692e31abd34be8d981031a5e352470bc05f117d34ae07d8da7083257d4027804d010246cc70b81d901ae0a24695805b25c534aea268d2a9c2f357c0818d1e9bcb0a2435c4d679bca359c3148e530c9a19ec4509217248e38a2699c1cf0026043c0828d329b3b189ca4741cfa4fe369a0d5cde504ea581a07dcda7039e03ec017927e81f749fc70b804f009a004c14480fb242e1e046ce40fb81f607740ed87b510aa022c08181a91b6a194422185232366067c68f81ab1a4503ee0ef81db00c2016c07d4e1783b2035a0e7ce1700c207640ef81cf005e034a0e7c1d903be034c32880bb039e0764028804f2b8e384c6ee80d705121e043fa87fb24a6213c221842b093616f4267945eac3f0ad480c561d8f66586e9299350ac33189c21548978cba225ab0bc47d243539362388e4cac0f013cb0356158a023192b09c34f0a5a3232b08c0532a99583e02b954c9c730abc35c4d379a6e38e2b06c66b25fd582e0c681c69a6f12fc69b56098382026ab03c643056a08eab02c491013d580e2438540ac0318dca2255ff83ba077c30a8617005957f633386d0aa9b0abcaa6526ba4d64d4aafdc43f092957e628a95ca8527198c14955f7a2f2)))) (q (q (ReplayFast.packedGroup 6 0x1bb4b285189827a102c8d083b129d20f541fc883d11960f143cb95ff2a9e462482782ad0b2a5b1cac055ffa9d20f5409e840b23420ec41fc883d11962ba4aff83c52a0a5936a298aa0abff0ec41ea83f9107a232c57487df078a0e7457a85a9231e4b5cb51875ea9d304f466953818ea20a0c1d3531d878a08d43818330868f074c8b38813068e20ba8ccc5c72d0520360c193808f6301bc04f413da3421ec409e880d0f0630dc5f9872b247a09ec9cb86bf16a659ec40c480d86060fac8d0874d07625b0cb1483f9107620f48b3880d119646640ec83c7029e53a41d3832f0dda09e4110875d0b2a15b40fa80bb16a60a7c0ff80e71769466641e87df233104f63d882f123420ec4b43813d186e323c5a98bf304f657fc3f58815263a1ca4b6c55ff901a58cc662413d8f620bc4b2683ed0ba61e0c06d9397027a57fc3338ba72cc208cc3458270ac9b1ec4b26519997e658f457a47b18f624664b3d91a1233258a4181955507d65b943c1923d186e2d4c667872b0d7e5b4c1b187ef0482205c16f56e5ac520f141d883f9107620f48b388cb2a0a2bbca7496e52d8d2bbe5778abcad4704ac05d96518d46461a3d8c7b1061a1d8c1ab80f72cf613947b984d119711ec62e983ed2ca21ec244ed68723420ec41fc883d11965a8a3d8cc3707da174c8d0830d0ec60d5c1d896cb113a1afcb7c812b2df640c43c1939719722bd439484d1231e333c3ee84410b7a1ec2b7dc12b076220f43ef96faadf30c343b18357234222741f685d32d961394b7c90310f064e5c65c86670e5213442258ccf088241cab7cc6bf2d0e0f148d0883b107a204c3ef88cb05ba09e4b518783272e2bd4afe92d70d322e9c05d822d057d5a8e1d88ae92df122761f685d32cca036c44e873f0e761ca45d3822d04e65a8c19a56fba31e2bd2b7cc335045a2e9ab17c3d105be58bc81856d187da03749e05199878a0c0cb684811a3321fba3d6c1150f5a2042b7bc4d111855bd6b7a8aef2da658f45f656f5961e58f454956f3976a58f455e56f189a2110426156ef81ee3daab76d16903f95aeeb5d83f2add708b41384aef95265b4c57756e9839a071c038809eadcf13d496056e58ada16940ff8b42adc716a43af56e185ee20bab6fc38705a20d4ab6ec35719595b6e465875eadb30f5c07381f905ae0d3c1a090deadaf16a41de96cf03c55b567ea94bba976597225ac221065d02b607583d704f60b941dd81d10b520314461963d0fba1f8c409882f0f8e203c16b82dd05fa0bfc08882a3053e195c12186c5096a1aac01a80ad10f55b4e07383dd2ca95b461f5874d03b64c440c283a723660a0403c80f4ad9f469c8c05575818a58f4aba880f0fc55b3607b967b1ed95b2e86e954e99072b3c93a8c82ad9349ec0099296ad8f1bb43ae50dd841a02bcb3a50dba1b643843a990dcad8b01f412a56c38ba645f2b60c3a7041a5afe05a9674ad7b051c0ab802cad7745a40fc56b9a32e0fe2b5bd16907f15ace8b481feacbb1694357965cad6313ac9b4562987a20f4c58e4771ab2e082a3b7c24d24f10d5e6358cd30ede0d5c3c196b10e121dcc3b887290e761cfc3959628913b4a4c44e8079236558a68d083b12d0e0fe441d882322ce4c74667964d2d0e5accb1482f3013208b413996b5913a01e49e05629ac522e9ab59cc8f15025a740b9835505ee514c5d356b1acca468461b8b532d5f40c441d96aba2ce4e2298ecc3716a6323c66780e72d0146861738c3686af48f4b4380db076230dc5a98c8f05ce074c073931d0e121ca466785c102ee07fc8d087ef0fda459c3f88a81102e209c41d8e6d06ae2e9c120868f0132394c139822d17e54c768dd8ba6a393180498e476f99a631ac3b791c8abff528444e807d041d0b661208bf3186e0f4413d90312c5e0b623b7c76f0f065aaa70bc66b0436385c30f8283074e0afc02695fead570ec461b82e7206220f446596ad2d561d1ab56c6ed0e0a5a4e3ae85a1199147268e49692acc359a45f9969b0d325982b49d6932d571a3c5d356938e965a4c3a456a9878a1d3418183eb074e0a0c3685187a30e0cd2b49c7290cce1c14b4956a7873a0e4419856a5828600b2b51cdbf0415049e105812703451bae18386eaad431a24b4a569f86620ccc029823aad3b2a041b88c8ead37284c507861eac9b59a4662964d17e504f618386ff02792ba637687050eba46042d08ae8a393180c30486070e064722b49c4e326f25a4c21e5699860a00b2b4bc63f0c6e1d1ab4ac7030e8d20669c483dd103120e6172827b0776169435780c92c66204441c84b0868f0b5c1a381f8ad274de4009804b23c2125ab46c3fd2d1a07cab48c0e9027d5a3e0279426ad0f0f44b43568d809a0352b45c1f307fa013494b568985d2593291fd23f1e36410c0808f6aad0f0f3c606568582163c6ab41c0e703fd5a060bb81f8acff0e9c8cf82830c3d59f607b8f6b2cf703ac0748b1cacf357b48dc56758416083403b80f4abe74a3cb3a95f2acef45a41f9567580de4a3a9b3c5d307da4e5c105820d0e5201dc9b35673804a068ab38c4e321154de624c9379092159be0398250acdb0bc4827566b81d217140ff566985d22fcab33d3972bfa036ab32c5d307da48aab31c15b03e9598666284e30d5e133c879565f85ce40c2ae4c5af2b91597606484b1899e12c2b19c6af2c65) (ReplayFast.packedGroup 6 0x15444178ccf05ee0cbc01782d72e420904041808904e61a3c65c402f8ba2037407280e1041e06648fc8c8f005e0bf492b8228963b0eeca9b92b52c652bbe2e88199041d2abe1a383bf0dda2c74bae83e7080e1e0c5a98aef07ba039c1ab8a45155e460446488d322ce454cb2781f92dea2f1c0b5873528a15d76bae8b1d877e1bb41ab96f30f062c74203576387ae0f7c6484347877e0d1c1f284072ebe1e0c3768aefad9e2bd21a3cc372eba0f9cbaf8b53186e5d741ee80e704f60d5cbac834706065554bb08aef0fde205cb16824105ad5d86b1e87dd22ce5b4c667434786ae5d6457a83bb07ba039c13d963d0fba0d1c647575f86ae2fca3cfc79f01155d761ab975b97e65d545a98af52c7a1f748b3919919a55d661728bf2ad9f5b3cb1e4e4d8fd61fbc3e088171c992c761f18b1caeaf0f948af57398fce5ce2b79cabd2d9e5bcabaac3dd07be2d52b86c1d10fc92c766068b1d2e1a5bcaba9c58b0afa1462ba7c4cf2e9d5d468cb83f6ae9f03ac08a570d87b25c32ba3c5a32e8d5d3693d801325015d2e06e8114a9cb170ca7257498b460ebcba3c13303c55d168b49198ae87138c821574181ce5bbab9fc3e5080d5cf61de92748dd71b2c7bc435786ae1bac6565653877a463a375d65307c60e5c1ca83c52e7a5cfc5d3822d28a60ae431f80a50e8209dc03993db23e113e627c87230dfe1baab9fd73d2ca60e545d3822d28a64794138573d85d62e9ab41c3e10b8e5a0caa9573b81d25c82b9cc8d50ec15cde105807704195cd61e28157019e07b2b99c09b2e5a011c0f65731a04e3dac16a9048ae5f0b2c84f572d808a026a942c6b32509594e1ab9653078a100c656572b808a0272b94c06f233a026ab92d2d100e2026ab90d2d7229a0442b5ac7f111c254a2b56c5c107c2534c0bb9682aca7594c5d356a790461f72b49d2ff251d4d76037935caca70d5c1758cacac5b0c0ca74c72b06c5508e3478272a7cf01c40d1521f877a53a288cc3e50805095e0398256a1870bac8af4edf88aa19f2764c27704e22a4e0399294913b01cc9f3435787de0d5a3b7c72b272d0d5e1d883570f0e46841ea83f9107a232c3b18797113a0f14b29822d0ede0c0ca29832f0dda056cb49476f827a0d5c3c391a10ec61e5cb298a812d3a08b41d8878723420f541fc883b11ae0a2418690ad0ede2a4c04494eb18412a4e8708ee104da098488c90c30c52194c9fc82248edf1e1c85684550d1e1dbc139911923b618a4889942304491dbe22a878721c209b41309119218618a4329921f04490d5e44e81d9078a04f41868357174e08b4549830328a60cbc0ab814702b63b24205874d07d61cac50983a70ede0d8a764c3b11d922354422965f14a230842ae8c2c9d931bb4b494a93827a5a747648a9308153b268d0903d2d0e46841d883f3107e021c41e88cb1076208c8b38ba7027a0c341ab889d15023b240448cb89d9308b4b538a81191e58b47648edead4f5ab4b53562d8f2e58b4770826d0e953b7e5a9964f186d3b263a681d9078a174c1f696b5074e08b4b90826d1dc23b243a0873f066a3b7c095834f037d5c8617b97212d5a1d1ab90c7090e520d540b98ccead531cc40cc8364acc705bc1aa556587620f54ab2564d8b5e598aab2c78726cf0fe48aec83b1c2f235ca754ae98b4a12ac3af470d8e1a1c4c8ae4ae1aaca476c128807d0a8d22768d0889c959f0f3c1b883f6913b22743b1840b159e04f444e83d50ec6102cb92883d0f2e04f41d8906129d22b82567c30307aa0f141d883f9107a232ca828ae92c992a8607485c5027d227644e840b0f062a4c18183eb0e5648f43be83630b0e19acb544a93827a5a7409e878326ce5b32512c5d307da5ad244ec3c5027a5ca43a6889d2c522a841168a2506061cac1f5931d28a60cbc1b283630e0a1bfc08f807d02c2067c00d85cf1c2e48aa512d629027a5c9441d883d22ce0ec4a748a25157a2b3cb278a9295432a841d79720ae532bdc61c83b129d25c8e41e9030913b5c8c11681db027a0f143a685d307da082c8cf9727113a0c0c39583a7263a514c197966506c60a0c38286ff0cd6187c00d8160913b0f14b91822d027a0fb42e9820b2e4e083403b96872e4a068c394889cae4f0c1408f832e913b174c1f6820b02d6083444e9664ae4b0fec1fc83af15c1227609e883d113a2b841d794e895c328941b88ace913b20fc043883d027a0c341d8835729d2526c44e8a2515c2414c0958465037d5c8e6698aa10ba60fb4106972306061cacb32926706c55c8e1d796872e430fe4a74883ca783036c9e086bf01ba0b72b8fc3b10eb95c7639a922aae3703dcb3d8f7eae1349d4ac18be0adbf5c2457a4767adbe1d9ab8cc5c30ed15c5e1bf83f2ae2b061c0e357138e0a055419a563b878a58ec19756b9ad7249d2b88d2fb24e95c3e0628f1aae1b4becb35570ba0b2404c14e8f1cae130ebc6478cc5079e4d6493a5707818e453ab82c397057d5c0e1d79274ae0315e42a154eb8b8653aab7fc7dd16a65bf68b396a2adf71a3c3a556f9acb2238ab72c18b088e151ab6cc3f92d8f20ec8b3966aad470f4cb355683a2ca07f2a57d529295e07f2b36c7df05d2594641e83f8abff087cb4c5581895a44128c4d1a725ad04f609e8797081646848c4966ca9d3232c3ef83c50b5254148c792d723021d7c1ce812b0176)) (q (ReplayFast.packedGroup 6 0x5e9e8c7918102560c74bd2d0ad04ce0722bc5d79b2f155e36bc68c6aaf470f948ec579baf362e9abd0c49b099e1312bcfd79f19a55dc609c9770af3f1b2c61b579d808a034abcdc0ad2f330bac8d1c3e523454a2e0b9928aaf2f04c48c7579584820b6a3e4c7c907f528ce232865d14655e4e3428738af1309c4bc48274af1b5e3c65656ef85e25bbab8ec3eb2e395e06331861ea7c70e3c1b24aef87e60fe41b687830ede3032188c3e915dd0a7e18b831127c60a7a1a3c3b3068d5d8ebb18c0d07b630e2056c0ad15e95d863478274aeb70fac39597098f221df2056c0ad17e55bfe376916c992f0f8c3c8872b22c102b60568c972dfe58f264bc0ad192e58f43ee916716a65aa46474c97815a325c65683eb0f2255e461b976116a5325e056975b186d26861b7837318e902c61de9780815b02b40588af485b30fec65640b1aeda0b644d083bd0b52325c0588783195a0fec41e87df2e1102c616c802f0796076cbc683ed01b62684058579186da323a4d0cc8f06da32b2058c74d186e325c1788bf3018a3ccc05883a705ee2684647577783b61d341f685d32786036cabc820b2e6e068c0928287074d0b6664b83e92eee0614bc685d30ede1cac3c1922b06ce32b435f82d8af1b0ef464b8cd3195a21ec41e87df2c7a2fcabbbcc972f1a1e0c656976d2eee1f7c41e83fb2f1f0dcc540578d8ede102cbc5d76d150232b41b99060868f1f743f1882f101e0d1a056c0ad15e95e26024957a868f0e1c187829e815b02b45f9963d0fba204c5578c3705ca09ec1a38cd2815b2fcc01780ad191e2bd417c89a1186d4a2e1ed87152516534aa1ac72b28695e1e1f0966a85bf0adc32182de89ef18f411e438586121bf427b42df809208f216dc2df070a0b6abc2c731031a4cacad58546a9db09e4a76875eaf071bb43a257818fbe232c8c7831b2301567eacf8882aac304e4ab057778b525ddaacfd59f07e55dfe18e918098831c043a540ad815a3102bbec3b50b4604e40f1577b907a5de61e783f6aeef527cb1e8a44aeeb011c0af564187b25902b86c31301761a8c4178279057954763308738a81f015ca0749a582ee17041aa951d03f9268613d83bb2c7a0f5cb8640ad805e26844d28ac717fa02b45e0577380de03d2bb8d1bd06415dbe00b801f01355db60178c6aaed71c0430f57398b520ef4b9c92d6aed312142a15767804e00640695765820a3ab2bafc01302c15d7600e801301a95d662e383e103f9547e1f0951e9c8b011472255f187c257c2ba2c3c7290d5c8696a81cca90f053ca43954eadef1abc66256f588161e5c87056f38c7e1ad2b70d6f90ed553c6aa983e10b8e53c2b6ec06f24f5065632186b4831f06540c7802cad530f64b35434b87b6171ca94834b03f959a6026804f066959861f690dc915b004c07a4287816a0a1a1abc3ad07f100be1ab8c372eb200bc3c1975f04f622b466254af87d25aa292bc7050b5e495aa43d6cf290e0cba361c5c707c2459c46b94ae805f1b0c0178357192e59a4178967d01b64e5c33395fd0c26180cb30554587d65512b67c32f0c8e0ccab34c02f1959593e1f48362ac930f7c07586cb0b86133c24d881aaaeb0c0cb2446c386ae00bc3618c97acd2325c60b5513ae8a21ea92bc15b22d900be01783c72a2600bc1e3973f16a655d41ab802f078e2fcc61b84072e7e5d541f1925701ce09ec17281d303520eec647816f1c9a3db47ec807724f647b40f65575814a2a041ab82ef005e0f1c0a79549072a0cbcab4c26703990e2e3f8838a8edb170c3b652b584e209dc03991f0a4af4664b278c909ca73a940884cb9808e058264bc2e705ca2f4a5fac3d507f1091606b8f26805f2bd41228c3707de0d5cb34802f0b520bc4825975f2aea1d4c8aa487b87aa1e1c1fc46c986e20fca122c6c91959090e122824310f52fb603b819c8ecf0f5c46b88230ece20ba364cc37077e00bc1ab86c906060cc4199822102565d641de918f0fc6203c5f980c504f60a7a557c7910edd1b2661b83bf005e5d7c13d80c507720d5cbac81d12c7a1f743f1880f053e0884647833107ae5b82151c3e7027b1e44aa4402f95ea00bc1ab813d05460bc461b9759207a1b247b58bf3018a3c6c953804d008a3eac75681b7150127568c683f88d93037407393c316a50a8e01786ed06ae2abc5f68bf505451b0e17882ff8f2e102c82742a399a603141dc81d1061a58f41ef827b05ca1f743f187df22a6204c41787c7101e20f416e82d7042e0444151829f0d921b0c02f862f006a08a43fa86d526aa0bfc72989d50f352fd61ab86ed005e03ac5f6cc172de61e1c61c4aaf97a62ed45fa83af2cd20f443c383f90d5746348c0413d86ae0c3409e8c1717a616a4b1e82e50fba204c35596dd192e03acb7b46ab97a6305c172827b068f0f7c075956885fb129ca2b402f805e2bd2072c3e5041900be1a38aaf186e00bc07280c5077209ec1ab975903b60efc1f2874d0dda5b3cb1e87830fba1f8c20280db272e204c40782ef0d7e1b7c333829f044203acb9082dd05b6020c1eb824104e6323c31c83032d361a7c1d340e586ae29141f287050f2255e45f3855117d900be57a8347155e0f9461b975f018a0ee413d81d106ae5d641df86ed061a5b3cb1e878315021f743f184050e0a204c40782ef05460a7c5088a0d19a63324355822107be) (q (ReplayFast.packedGroup 6 0x5ebe024809aa53f138c94f8f72af5b34dc078c02901e15e9ebc4874aaf2f1dbc17f5791824a1b9a049c231012609ba373c6e7061526961ec89a4af1f0bbc05253c18b8603ac9e0578d8c7e1c1a449c89329a549561d8836d2a5646368c69254aeff1c14a804771831601bc0e543478ba21dc214fc1d1068e0a7c0f355c78b5e0f2406795c6aeab039c09f519987be4662b8dc3c11fe15c468fd97a0ae1b174497242ff85fe2e9ab7bc731033d5a1e17c96cc85ff0bfc669567d87560eb45e04c5daf2231aa17fcc5d07de468417f967d18ba02b4017968718d60fbc178840b23420f541d583f9107a232c8f5952b19915a1e017978f18d559f662e83ef081641823afc3b10ebd598e16183508dcb19b4372562f8fda209ca98562984f60b94b24559f84f60ecc3e053d987864f62a98c2f906de598a9e0c6cb2f4148b61db8760a353180432192b486430dbc190518f802a00940b246738da619ca62ec0ad102a32b42f68c5c99071cc43a24c5d96a602b41e18c372eaa2fcc13d83bb005e31ac0e98cd323321fac3e082f91fe2323a577d1a9245929b69248706902b32b43b3c3c32e7d0b66b7b8bf2849b5c44b35417d86da59da056cba715ea5db416c80ad049a05f453696290f060ea48d0876682fb05f4bcb82d914da320c8d0967d15de5c6a16cc02f18d605f42e982d922fa31743c180ad049a0ea4bcb8cad23425a1c3b3c3f9107a1f7c46580b1207a0aac1c7d01305b75dfc8c742d998ba1e0c126838d071e5e5c0be82d92f2e5e943b342d9a78603743c1872b2cca0d8c35f824105b6468416c42dbaf4a0b6a16cc2db05b258bc1b98a5085b7305c16d82d90162205262ec02f18d609340be97970ba60e343be820b02d61c241d4876f195a4684b438c8f158f0db4acf424d95ea29b4563824d234259f2563ca6d075e09340be80ad005e54c45fe8ac718ba0b9c9e05531986e5c343c19530ae1b0b9c1e883af2e1a0fe2a98c76f2a615c3641e88cb0fbe20ec0e892d7231e4604b8696e2aee3190c35956cd876a5dc4bbe5569804e008407853c1adea49d2915c025003e03d2126c24d15e931d639492e4849b00bc6358c752f2e09346568c83991e0db4b664c75805e31ac1de817d2f2e09341708a6d2c522bbc1fc883d01625b325aac72b24552bbe1de802f0f0630dc8e28b532cf6333cb6987eb01ee5b343ef978d231e04ac18b95691ecd29b6bcb8cac849b2bd40178c6b015a05f4bcb824d16aa0ed40e882e114da2bbc63a92d7231e02ec656968707f220ec41e88cb2dc6460435186ed062620bc13c82bf04d21d1a63ac7df107a32b4b4383f895df0ed4170870915de49d496b918f017604ac6418c9d2d0e0be41da81d105c20fe441d883d104620bc465888304f25b8c0b586a30392099c15f4aef876a1f7c41e8c75182e5a1c5774c75a06232b2536c2e10ecf5e5c3b387df107a29b463a9143195931d6606903118e92d563c183b503a20fb4170802f186e323c1eb82f916aa09e43e0881527812d569cb872107da1d340ed85d3074e2d54185424d805e09346355795af2a0d9a126c17d015a1cacb3297a7030a46cc1b3824d049e096cb4957a7af2e5e9c3c182e1005e5e3416c4a6d94a240c453642d98ece1f7c41e82d8af4f1dbc0be579b86de0d52bcbc17d2a1e02b2bb1c3c105d653f2b7fc6a3057553361eb94ccadeb1f8c3e3974eadc31cd497256df809a057a8dec3b52efa46f4ab046e98dd213ec18556b987c25b1aad0c30906c5544e1ea96e0a9db121404e51af85f246ba563cac7018e31729b3c5190a361c0421c51af86da56828aec6110c2e1b3270bc025002e034a657c02501a52d56092820a965b1be42d08137235d1d9e1da9797150105f65d3817d0ece58a45968c3916aa0fbc20596c72cbd2cb661b817d0ece58a401782e7195e2b1c59683af2a2532be3b3817d2c520eac17383ef08164d9a3b3ccd32eda05f40568c370ece32b457a8caf05d60f041da81d12eaa323c2d482f91c2e4b5c05d915d11b6232ca7687c0a2bb5d54a754caf85d6532a57bc6a30dda1d823b3ccad07820baca7b417d8ece2e9a0bcc3af2d71001e0be800702f11d9e3b38c36957b463c8c0812b2dfd1d9e55e979b005e1d9c57b8c9118da32bc1b68797075e5d8c17383f3107a1f7c8c788cb08165bd48c086ed063a1d2c13490ac8ecf2af4bb197a70ece1e0c8ae553185ce323c1b696de8ecf5e9c55e979b05ce5d8c0178af518d6102c1d783f9107a232c41d83af03a2323c17c836d0ece1c24a988744af4f5e6c656578baefa469ca954abdaf3600bcbc58abd15ee30e46368caf2deb0b9c20596f52f4e597ab2cc3bd2cb15eae1b99751293d385e70b87dca2bb4574b2f579581ba5e5255ed78b1579596646d88e301625962bd4c219043609c2b91c7310e912af6bcd802f08165c8c55e8bfd182e0ed48d0887b2dea5e9e058883cae475e6c205802f2f4a5bd4b918c6aaf4b4684656578baf3600bc170840b0f2e5e2c57b8c3918da32bc1db85a9206220f43ef88cb0162463ca4f918102562a0c18e81852f495e2ebcd879708165e2cbcd879708160b8401781852f522af45fe8c17076a0f541fc883d0fbe232c05897a6af5300bc635979b08160b84bd4972395ea32b40589722af530614bcd879708160b8457a8cad076a40c441e87df1196) (ReplayFast.packedGroup 6 0x117c938494f929a253c1b6894ab0231cc40ce568f84d20ab4b47486f90de14da99dc48f267549ce32e9272aacf1cfc8305271a25a116489a510ba21644bc8579001219206d41a0831906e9446e37d85f72865444e0219454a21349c411450b786323b5a770c04304553b0e03a92128ea70f542df956710f513563458689172a1d4c39f873d0c7a18ec34584d51d862e347708ba30e522eac3c390709dc3153c2a98ba730225c4c5d04edd8fbe594a761cec308421a2c5ce4ec38ea61a2c31d863d0e7a2e84b898a3d3022157c5d347538d162df4344868b0ea62e525b3c5b916ce54ba3a9d8210e7a18ec39f86890c6e1a2c26a8661171a3b747618b8706da1d4c3c594cf174d3b0e34584d5171a1cfc39e86890c6e18ec33087310e562eac3c38ec306321d4e885911b08b211c43a94ec38c7618dc31e90af216642dc238834d1d853b7634584d5171a18ec39e851d0e123b741b68373170e28f4398872b02a22e8c5d58aa30b7e1e1c8c091a52a5d3b7631d873d22121164238873d0d121984888844f1db91d4e3a98ee1089e444ac10c73d0c761a2c26a8ba10df22e345ce84212212153c1b68ba30e622e1ac0fc5ab0a2d3b0e76287531d8560762af8a7ab0372fa43578cbeb0335cfc052981787820bbac0ac4071fe20f9c39c58138b92541abafc5810bc54dee26d84d9196545de280937a89ab1a2c31d86890e7a1cfc26a4b05803e5d7a26ad4ff30262e742d28b9517422e9c26a855f0aa628f45d1961f0e5213d45828b031756145c3c2857722ed604e5ca8559174d604651e8ba10aae16ac28b84f51745603ebed9548a16742cc22c90ae868f0f941a355a58b5645b234dd5a50d661d4434d580daca64bec0fe580ba93e4bec9ee528b85f24a2ac04c75d0e121bb43a3550186065402c03c36d07e960163418490b00703bca7c5801876a078abffc07928215ff645d871caff721141fd55c3806a570ab40c3d92d0153ae1ef94eaa5370f1c94d55998b565742a31c3b52b3105d603681748fff01b43ff53b580ee4ed29adc04328c50d261ed83488a630f84298406780ce4d6a5c2c16b1709299ebfd8c950ab6299abfdc55f0ab229aa601c3db18050c161d78304aff30f541e883cf18215fde1dd875cafeb0ee40f257f3831a4c8a582c5b90b762c12bf8c7390e8d5b6e1d896da860b5d440f2414382860c12bf7c5b90b7616d45a857ed8c8a10f28d3d1a71fa95fae1e993dcafd301f49515163aa0a4b5c1ce9162afcf007400980d0a2ef57d48bb5777aeee1772bf2c6710c3d5efe2dd87dd0fbe459cbdcc88903fe041c2ee57a7af725e9c74981091df95d968f985408d435d94bdf8e93021e3dca142c2850d415f8e2dc882c96cf2d9c47057e185ca2f5abefc2e705d22ee2beec4ad207d5f6e1ca838d066152de06494b6afb3009400b80d4afaf12b4791412382460582be6c2192f995f561ea80f8816b02d41d3564d878e5932abac1db2ae95f4eb5e83fcafa31ebcaf857cf875e0792be6c21d05715f2e2cc8597184921ee1d8887aacd359a494b430589f60c127a3c297052a3d1abe4c6390c7a0cc2be3c3d513a95a161f191da9d1f3a3c77984ad1dc9055e1e3815700a207b2b39d6852ce557fe1e395ff06660cc410c96bcaf8b086410d8272af8705548a242598cde4a4c12c57bb84325eea544c0c7151150ae2dd87af03f5257e17482e712bd0c16182942aab7b1804ade57c187a60fe2bdfd7650206041c75a57bdacca0fb4985820aacff0f14b3f5581ab02445ab52c04d2d495eee10d826eaf5b190421a57a7820603fc743576baed65e9c79180fd1d695e9e08081051d0d5e9603a97978092027abbbc7e903f95dae7b98efd02163a4abb2cf6b2eca410a548c0c9018a2a429e6c74d06064f32b7fc0691a7d5b8e0e0820aad0b5a1479181091d695a16086810f1d0d59ce82196851d592c06b398b00ad330f1c0ec919f2d320e9ab60c2cd059240d25b3c8610bb92c065b382e516b927561d889d52e3d2bee58082e715f55a764658fd4ad2716ec1e9967b8bba1fa40ff567385d20b9c5ac562f9d9a06e47e3557d803a59caa5bc6af077652daa85c01f0026059a9ecc3dd03a64f6237ec6fd2ed552861de87df11964b5cb7180bb2dfd4f668b38823105e07e41678350a53f55f4359519d85f2567a86dc3d92c5d35b62d7950a98bb00dc6b64bed8b5e07ca4d0d5692f5a187a40ac06f233a0272056c077033d024e04980ac85ff49845f640ad81ee59ec94f4093974e02b4b4993d92f4a0bfc3a680ad0ba6036cb498a1327865e5ca5083ed041607644d088152a9e0f1c04980af233e203240ac0ad2d260bfcbcb85d301b64f0ca5083ed04164e5c0ec969d2d820f24bd3868b0e7a46c486d8c5d102a02b286dd69321b55b061f685d30e9a5b024d0c2ff07da55e43a680ad0ba65e5c105973703b2068c09289a107925b024d0c2ff2f2e02b4b4993d92eee0f1c81e89a115015a4ebdd82f32f760bfc05682f107925a4abdac0cf029a07b2b49c3ed0ba6082c06d93972f6a5a4cb4e579187da1dbcabc81a2ad3b0d6cbc849a193425a746264ac7879e2b1abddc76701595a4e9cb80db0cce174c1f6973727860f141169692af6b0fb40ed97b4af733c6c75680fd1ed55ede0229280915b005445657b5a70257f2bd9c015002603cabd8d76f27cd))))) (q (q (q (ReplayFast.packedGroup 6 0x198439c95a70c3d08ce12e8267046611541638549111e52f43e94c0580ca50923e9c39f07360d843a785850e9a162c2a187390cce29842318e191bfe363473183410fa529862318e2c911f1524163823304ba09ac447932908aa17ec231946b1c5a37fc6c68e670a5a4b2c6b585150e8d223e2a4823308aa16142c58545273915262a4823308aa223c9858419058e099c12e826b0ea21d3c10c87470c8e187c334846f07360e7c1b18e591bfa38ac70a8c051ca915261d1826704ba223cadc86690466115402486490a924c2c163826b072611d463d95e526320af45304c7b87360e7c1b18e731c3a380c7188e6f180b0d0c3e94a61a46e08fa447c233058e1d662318db68bf7118c2378e468acf579473f42c784d63702119c26b0466159c1638e5e8acf08cc13597090daa097470282671c3e494c3a6806d25ee49cc973833b180a148c8d58e76858f09ac12e82670466387c9ec84192e121b5471a8e05058e36443a8858f074a16142be82190ace39dc32b82cb048e17ec1a186e51cf517ee727857d0b16191c73c85170a0230ba2b3c0850bf50b1e3a8874d00d250cc973864b0dae39da119d7090daa099c12e875107361d341cf8da90cfe22848e9823306c20b1c329934f0ace1d3c2c2874d0b163624692806f0eb236644478d8d0a8601b439c92e70cce3652447c7510b1e0e942c2857d0432106433686e52b72190c3238d8b1b26365caa68d8f090a4b223acc5850b161c241a193170a8a091c6c682cb279236522b3c06928664b7c9738e3b235a390a163c25d073e0e6c119836104ce5c246d492530e9e16143a68d85058e4ca46ff806b111e110c70685230e72199c9388d31041603da163c23304ba36146fd839f07360d84b84867f1146481445c85850b160b1c3368e0d0a8a14b41a28a61013231ea163c56708321d443a782192b72187c6fe86471c160b1c70683450db21b6e296871c858f1d3c3a682c70e71159e20c87510e9e1d3410c864b0c9e56e430f8e0d1bfa191c39c8e0b058f148c28081b50acd08ce12e867f1142474c163864b0ca608cc99442c784ce5c246d486d50e9e1d34163875926aa0cec60286db18ff19b429f87388db7494c36a92e726aa0cec3a7874d0db61ce43338dc68db71d443a6852308861b6a602d7090daa4b9c9298c051c8638ec2fd92f31c593016b8486d524ee374a3acc25d1b4513260dd85668467097420c80490ea21d3c2be858b043256e430f8dfd0c8e08cc70593b327a63572163c2c7010a132236dd1ad1cc5132612e84c8858f097416384c99b6e01b46d142c784ba0b1c2648da28bf7106413587510e9e086433495330c3d13266d583431ba50b1e1cf839b04ba0d8c13397091b521b543a8874d058e13242fd934f059635f46a545fb8ea21d3469882cd1afa3822264c247180a34c424281071c050b1e12e97090daa0b1c1238da2858f09741338da90ea21d341638e0d059635f474142c784ba368c12e82672e1236a4165839f07360d8c03888b9058e026420c87510e9e1d3410c80f52afa148c222871d0c3e1b5c36c86471d010b1e135825d04ce5c246d482c3058e0b2c1cf839b06c6037421f867f114222a445c874d293631fc66b87490e8e1e0c37691d70b8653ac29188db11be1c7446587ab0bf617c436d84c90f8215bc24d83bb0d621d62b84c26b113e19fc6e053d38382047c9e955b98ea21d3c10c84170c92187aaa6c62b0a02129c21353d98832381471a87510b1e1d3c1d28585073615f41cf82190c921204372861f1cf60d8c33483431cee0b2c602534588321d443a78219268a187c3258669271e482c72a53458c86191c9ec8653268a382a9ecd2eb26ca39fa994c6510ca637fa983ce612bca3972938c6d5269e382425f8dfea2f3397c727845d19e5450631386251cad44ee8bc81cea25f0a5c927512d914e4d3a891c0650592359a88dc0730092097404f510b8c8a5692864d57d2ce942ce3c4952ea15f189cadc500d878607b2803c5010c621bea800c5290cb21c72193c32702413ff6134954c847318f413482af0471359e3298d669f2f0f4c1d582f907e64f6441d4ef787a616ec4164ef581d2134cb494eeb8fbe232c0b49180827b0fb409e4ec587ce5c22761c5cd07ca082a754c0370c5a10b245ac0370ca24b649c7482ba7021b42414c071008e4ca22fbc73f24e217dc4148265207520a6938873f304617dcc108ef5105211c47604829a1923bac8918263288e43a40818f968bef1cfcc1190710e7e608c22a85f72616138489645f78e7e49c423888290bee09ac76048298e7e1cf4ab39271304620a422c8471227645047618ef68bef1cfcab3982308b214042fb90b3200e0c6441545f78e7e1cf4ab39271304620a4280863108e222d4021831928aa20ac3fa87f9201a3aa436a88b7288e09b437d8f651ffa17dc0ea48b58e7e1154330844f1d8920a622a84cb1dea44b41358265069a4c2c29188b508d244bc857910b200220a41a08069036a1f54983828a916b11a4864482b836a0d041ba882910561b542fa482b905620a445a86d52235608e22a9825304611543308d74b04b135421c5823a75e608c39f846520fd608e39f8ec0a487490c97b527188aa44d626a86610d2144b6938913508d2448a77ad12d1dd611a477a512d88ee11c4896582188b211947755271887e) (ReplayFast.packedGroup 6 0x228445291d30f724c043aa889b89fe0cb438347d388e6189c01b8dff291e22943dc86728eab38346bd805f036e335a293c7510b1e0e942c2857d1cb2391c20c86e4848f36ac119867504ea091c29387550fa6226c3118625116a39fa44dc031037a23923aac7550a2a51c23e9cdab046619d413a8527113606f43e9489bab72188c3128d1b1cfe0ab4ade47d39b5608cc33a8275048e149c3aa87d308ce0184adc864b000e1d34459948f113e228c36a9205049203ac44d86670e96340c11682eb055a1e5c68d8d190baa1b2c2b586f918dd340ea4788a3242a4aa41868d0e913734746a6807725311f4eadc87d30062342c15692a92b26382c44d889f24a64c3c70686671c1212fcb348d308fa706f468188e5055e1894ac98e0a8eab1d546ae8033116a340a3aac1bd08ce56e402b875500661f4c1569317252e35ec6908667097e35da3aac46700c21d52687d36305e1340e70381bd119b188c47247d3806200cc680475780ee1ffa3aad2d90cfd149e12382330cea09d46d5800719ce01b41198cd52b72192c1c98585073615f4231931719f6199c67b84bf0cfe336c44f80770daa494c97b824908860cec19f833d05a2148c2938525097a4a6492f967503e64ed401281cd0fa633e445a8cf50eaa1d5c9b647d380ae57e2123d5b90c96192420b82330cea09d46d587510b1e0e942c2839b0afa1d341cf82190fa6339c67786e50cd20d8c67d8cf7068622d46498cf523ee227c36a86cb048d1f4e119867504ea1f4c46688b51cc123363e98dab046619d413a8649082e1d442c783a50b0a15f410c86e5116a1f56703909b00be11ec8a847d39b5608cc33a82750faa56e433485850c92086420b857d0ea2163c1d286e50c46192c46687d31b45233631195b90c963834741805f08f606f49758d67114a0b543dc8d4d27d251a46bd88cd1a391f563118dab046619d413a95b90c9637fc3e98e670cce398c3ea889f114a1b543dc94151a8211ec0de93e928d235ac68988cd855a02bc46647d5ab72192c8fb47d3914e4c0a339c47b2b810b1e233805f0e9a227c45292530f72110c29186d31c7612fc69c8077276a4a640d494691a1d001e11982c704d2001c6758dfb1c6a362402f86530ce6390c3e987d51c564e3c45287b90366335a3eac23319d609a471a87d30ca61d442c783a50b0a15f410c84170c921b9471689b7046633ac1348e350fa6194c3ec8e3f0faa0abc9758e368fb3194c9b247d58b0a086420b857d0ea2163c1d286490dca38b4ac98d650066578a3e9c47308ce38ac716866d2b7119ce119800719d637ec02f8d89058e09a471a92df100a1b543dc889f0ce611ecab78e3f2b26359401994648ce70b1c13480071c6a37ec6c492df0daa227c32982af23ee38da2f8c0310c4656d2226c4ad0855001e163826904661d443a782190fa61c242f887d51c0a364402f83430cb64c0c0d88803100a1f5c3dc86731c9e00dc045845522f21064458830d089a1f6411780070c3d1f66abd823f1cf21804a4587d8889b004c0298d71089a4b2a339c2691c0a4c0c40287b910061f5c0d883430e1256e400392a9061a22c2003c2690e9a0ab468a946908aa03f46a2867301ee01ec0fb91ff0a46001a3eac2c70fa617c445a8d031c0e188c23d87d49a07193c2f893030daa227c8fb88b51b891f5632786790faa017c45947d5914a1ee444f87d51b0a0d140d8852d25c122d63a888b498f71d4436dc74d1af917c6134823319e6339c66f92df0daa227c401887f0686194c33c85f10db522d615781948fa70b1c13482330fa622d46798ce719be33ec329931b0cda1b54adc889f248a33b245ac4190ea2163c1d285850afa086445a8e051b0a383402e81b10cda1b94adc86471bfa382c6818cd6916b017c63d864b0cda39ec6cc931b0362201436a87b9113e11ec45a4cd788e651ba63dc05f08321d443a782192b72187c310864718f6363c329805f1a7e19f46c58d9719ae22826c7cc7b1b22393c73c81b1006e4d02681c7b519af474c97c4c7b88f611c472747d3858e09a41cf839b06c208cc3e995b90a923a846818c7b19e6339c9f88cec98f7340c66b8c7a9a071d3c3a68d911b3236346c593290e72148c22192e9215d335e1a081b119ae223498d8e5e99af1d3c3a68803100a1f5c3dc92e10116148c01b87391cb131ee7028d851bfe37f40d8862729291f4e1198ea1058e09a432587d31c0a339c6c28dff08ce58740d8846728d2022c6858033055a3574ac98e0b13cb4d944dbd61b113d1f4e32582331d420b1c13487d30cce39ec67d8d991cce119c98d81b1100a1b543dc889f116b51a404593651a3a00cc74282ad2b2635ea3e9c2331d420b1c134839f07360d843e9834119be36446c68d9508ce12fc69289b71142227c45291d324a61ee493988b51b16015c0de94691a06277e05782ad01a922d62338627006e22d42a8842c8fa716142c585430c964d5436a889f04d21f4c1198e5f1cc6482c23d8cee8fa7192c9aa86d5113e09a411987d3136f337c6c88d9508ce482a447c7870ea51f4e2958c8c858f08cc13a868504320e7c1cd8361046609d431e82c70ea21d3cadc861f0832152434785850b1610642a5839f07360d843a689b713be279438a8e431c1a0d046cc45498a9233b42328e468a9311642388cee858f1d443a785850e9a)) (q (ReplayFast.packedGroup 6 0x1c11a8cfd1722109468e8d15249642ba68ec0072c0e371267ec70d087e12425c1ce3f000e254c3a8874f07360e7c10c863d0c3e199433083631c163a141a18b82974b001c3868953046a2e3c21f87510e9e0864248863d10f926de6b996071a012566386843f046a001c1c9839f04325d4c4ac86470c7a5b3c6bc84911a61256621f87510e9e16142c589b70a8235ec294895917262deec02861e936f35bc3a8874d096e46b46bb470d846a001c3a7874d1a9a19444db864728fa5d4c383830d1b62189c709924526fe227c4518d6519ba1b54929921500924d446a8870d1af647cc6ae806d04960924939833b0a4646ac6bb89578d962eaa386c65126a23544038843f08221d443a785850e9a162c38485291a3a15044ac8ba512ae3574937809b1aee06a4360870d06e926de6a6865119fa10fc11a80070e9e15f43a6858b0432145c8a089b71cae19f444f88a324a648549a88d8b16f614146b48d4b092a33b4698930f2b9a0c3472c85230aa238ac69a83750c024a925bdce570b1615f428b8235000e0e4c1cf8b91092a352c6b48b7b1c5526de6a68e130ca208d46b385010a0633e46bc8d4b248a26dc6cb4d678b1615f428b800717412dee199831b16f5353667e8dc090e706ec29491bf10e5352e038800703825eba6a1c1b5280134e619d85231b7d06de0308033036e022a69ac6d50ea21d3c3a68951172e187c33786671bfa395436594a29a632e4437c8b769a4b5dbc0b24d2186c6494268ec06d11653466702870907360e7c71a836306862e1a681c7510e9a4daa67ec4e119e318f400387510e9e086466ac68312ba187a63fc6cb19752da61658b68962b123c270487d8d06187a11ac23510fa36dc2328ce29137226c67784771cb9226e232845f19e114d62be858b28cd08d643e8007009208d427b940f0a6a17ec72f453590fa001c11a940f009213dc29a845b1b8114d62fd8e4e846b21f444d823500de1d3436985351cba350425d8e628a6b1d3436985351a86152e25b8d4a8a6b1d3436984bf097239ba11ac39b113601bc2c28071041e01cc011887d0ea21d3c1cf8219046a35046ff8d8d0a96397c31e85350c3e386433082c906d6399c1a780e91629152e44d807110fa36340398dff00de3504003858507360e7c2a5820f06820d840748afe846b118c11a454b90fa298211ac2350a6b1154003839307361394aae82f2846b226c037858500e201cc43e80070b1608d46e086610cbe152c29a8e23097e34d229ac39b073e0dac29a8d95097e349229ac5351a6234e463f8d4c8a6b33546fd8e0d1c1214d41a282cd1815335625f8e3b1d0631fe29a8b84846b0e6c44d8023000e1d443a782190c3e18f411a8e1f22be2c0244dc455000e5e5a43ec455000e21f4bd2889a93bf0b2c5b749c78a4e370243ec87d0a4e115423d921b1c9d226e43e8ced08aa486a119ccf719ce08cc674487d88de001c293847119e61154bd24527843218f4118423385962d92003c007046611548f48526846708cc293c5271b6d08ce43e8233000e097c10c87d30c8e226a4e0c05d0362335a472c67f2686335a44dcdc1080a373243ecdb10a4e001c10c86490fa636da419c671010212648fa4805806e4f423e9c7510e9e1064bf242338466338a293c23319c6149c003825f1b81149e233867f000e149cadc866f113e494c9878dd28eab0cb470d44f18e9e1d34337835f0e7110169e292f8848f11d46784007800e370434282190c7a08c413484f11b5608cc3a8874f2b72187c1238e47006e15243aa8e1907260e6c39f868f080a271c73447559bfe399c362d3030ce720143dc95c0848f091c22e868f13c117c69779272848f091c72c8e1507260e6c39f868f080a396c2a489c6848f091c6fe44f1800e36ac119821919e609a431e86852b7208c43a8874f0c3e13c467d854919d20e4c1cd873f0d1e10144e38cfc89e3339c123c39b073e1c241a18363138108c63a8874f08325e02003cdab000e08cc1cd839f048e08c46738ced0ca6189c2788cef0be200040328cdb010a0d8c67d83430cf208cc67d86270ca61d3c450889f23a622e433985230e3a1b64237937f19f210b466e8647113519ce03f862704660e4c2be91d7253207cc07a84552afe0054012957d085a073427f95ca809f013c4ef45f1846613c467786530e9e1d34a46889f0daa49dc9aa8cfb067631fa278c233215e189c22d806d116633ec2078653042633540b5874d1142227c45291d30daa494c124935508860cec19e85230b7a46ac67b84bf097a1b1466d930900ee4a6407a84f119b2029c01e87a5085a10ac2cf9369106604749d9887c8463091c11885279c2636c2118c247046619d413a8dab000e08641188dfd00be149c98186d5113e11ec32992eb116a3942293ce470e9e1d3472c85270a7e19b498586210e7211549df42319b56001c313847304621d542f891d3114219f4a479329010a38322f8cdab046211cc31386730f722294a4785f08ce700dc6d582310ce617c23aac4730c4e193c33e88a1113e474c36a93030be34be4705423188e6189c01b87510e9e191c3aa864f0cfa228444f88a523a61b543dc9301260613fc3838231045a0cb435d8d5d1c0e06dc2f8808b1a16016c94b8d308eab191c23986270ea2163c3a783a50b0a15f410c87d30832187c372864b0cfa) (q (ReplayFast.packedGroup 6 0x370436d8cf919de33dc67386251a8612fc66f875719b51b6e0de8a3c8253013c28f84891009028602780a12b72199c33681291a3a34d473040a18a6a028433a8805009d19861de919b2bdd152e240939c8a6b51c402745279cc614a474144059c3214a471342338db24bcc93e86fa814308cc02780a1091a3702050c233138e013cadc8007281e015c11a839b073e51ac0508e5f1c5a19843328e6706c637fc1a18c7c814314d40aa80a100de25542a54233880a013cadc8649082e001c3a8858f074a16141cd857d073e086429386db19de33ac3e986e50cd2339c1b18cfb068608ca36dc6db0a4f1014094804f0c92105c00387510b1e0e942c2857d0432583c7308cf51c6e149c3e986e50faa39d2202c1290996013cadc8007087e101490d960f1a6a197c24b4405887e132c02795b9080a199424b851e880b10143a686d3009e192400382350ea21d3c10c84b71cee33545ca4405880a20cc36dc129000e043c0858e212c0e3432202c405021e36a2202c04f2b72199c11a8ce719f601b48a88cea8253013cadc8649000e086420286db0252212c3868cee909733a43e9866919ce277c67b470d800e013c11a95b9080a21cc0948cf30c46192c3a6843f10fa339c42586670cf633ec386889e90fb1014094804f0c92105c3a8874f24de20ca094c955000e013ca0386a307460e4c36d82bd10fa152c003804f281e015c20b839f0b160864094487d92a221f47314951809e22d6240921a90fb1b6c3518007009e501c1d18393057a013c28f8481000e503c02b8417073e162c10c84bb1a8204a603780af24f6026c912880d2d4a04a2439c04f080a56e4293865f275e212a2a5c4b90a951b6e202804f2b72486c36d848d0a4e197c425ccef106712dc67b46db8db6001c027940f099651c490d95b900ae08d41c9839f092e5dfc91b872f0e5a4fdcbd88dab1afe37041588da2900b001c91b940e8db7013ca388007281e192420b87510b1e0e942c2857d04321b9491b4405809e132c003921b080a56e4324841704321a0c04187510b1e0e942c2857d092e1f4c3728d191cf51016202851fa436013a202c585009e105c10c86490afa1d442c783a50106132c33a84970dca001ca07923728e1013e20284cb0a3e020c5c185271066212c5c185270a3e101411a804f0db6188c4028e151bfa017c45f8b98900b101442582350a3e2e0c293804f0db620148e988a126891b6e0878e1e809f1b6c5c185270a3e1014082810b1a8a013c68a46db9096147c2028235000e1d443a6887d1bfa589444f86d50db612ac6889405009e180469e941510e521f611a851f109610149e288049097147c20286db1a3a39442548d17021e388402781051a8d1b6e28f80831706149c20284cb093208d40038b8e8a3f101428f800707460e4c10c86db0c7a149c7238cef0092127c27b884b1a3a398415e84a7116a398c43e8950916b1d443a7895290971b6c28f852719de127c1448e470c7a101411a8007043222d4a028e611a2618b4253844d109622ac3a8874f262a398c4a9c65f13ea187a36dc51f0db636da4a8c4bb1a811b6e5c88b6b0db6347467a46db92a234743a886db1cf92546202800712a23944b0388b51a22043470a49518c9a101411a80070c4e19dc45091d3271a211c4a8895328fa26da4a8c2350c9a101431386771142474c9c6807500921064003821924b200044a896070c8622d43e98d0d19c2342a4a8c3930afa345c4a884bb1a8d2dae5c88419080a001c3a8874f043239d472796070c8622d468a87d30c3e387c2548e050cd239dc1658b6a972336c420284a7000e2e724a8c0af2502026c016814107f91016202851f1722397c28f8cf10c7a08d400387510e9e08645d289510c3d2e96716839b073e19843328e671a4237fa5c8c5271b82101628f8b91080a391c5cccc7b1ca910165c88dbd080a2e625d0c0712c112e6628f8235000e15f42c58b990cfe22848e988471ad651f473285171a992e665cc8c7b19ed2e6624293731b8d101620280830cea08d40038495172910165c88c7b083208d400387510e9e0864202864728fa187c6bb864b236910162028e809723001c3a68bab000e539a5c1c51f1b6d2dee9db925892b31214bd249558e9a1b4a43ec06f0092001c2be928123165eba439c6d71ca9147e11a8007172a147c67e470da4a61b54208821325ee49cc38787150f361a945cf451f8a3e1c3411a8007043218f46788e4b0ea21d3c4a8861f0cbe12dc72a451f846a001c3a8874f043225545bd863d0a3e129c43e8b8e8a3f2dec31e895902561c3411a80070a3e5d4c3a787070e7a0c347398e310a0621ca28fc12b0afa162c28f8e710a0e2e825bdc70d087e08d4003849117292556386875112aa5dc4735495592b204ac386843f046a001c3a8874f04325d4c5c186470a062e444aa8b7a9707256409597530e1a10fc11a8007170619d4248850317212e0e4ac812b2ea61c3421f8235000e2e0c4a985071722124468e8d4a9707001c2548b990a0e2e0c73c4959800e15f42c5895928fa145c5d24953800e39fcb038d1a90fb254c43e4ba5974a2564386800728fa39c46a6c5011741113601e844c9a3b1d44bb84ba5800e2564a3e8751174a129c68e863d0d66352e31e80070ea21d3c10c8e7f2ba6187c32f8d35896e39f268ec4a9094e) (ReplayFast.packedGroup 6 0x387e81c909f05aa3df270ed6c12e61386e2dc86069c131e147ea441d88361072702c3e127b9380e794901f053a425a3bdc3e70ef5371e26985dc9b870f0ca7b4daf853a0a548794955803625545094da987be1b2c07594e49b33001c6f385011be535de1d18d769b2b1e24bea4d93877e4f926c8c3db01f1363e14b8d2a9b1b12a42538f269b170f441fc4d85878253726bed0652fae420a6bbc007057135c61dc829903c935be40881fe940f41cc2958fde92430f0c201490dafd645a4ad6441b9242106c4868555140d35a63c58ef49acf16741d78ef69abf166c1d88ef69a970f9c6a54d4d879e231a6a5c7912a79351e3c5971e9a8b0fb4abc4d418b3a230a69ec0eb2f4134d61f5872b27c64f92690c3dd301534769c4849b01de1334a7c4d1b87ba5d5268cc3e9030a514268ac7052c7d206613d80ef103134460748f769a17138c8414cfd82de3e82678c5c503a613acb2197ea99ab0efca924c7d87da562a2b8c30307d615c24ffc45d1d6d27868cb81e293b70ec4567495d8606250e1f18360925308b419a4921924231f44ae461daf42218c3ee4619919654aa30ac3eb2c59183e3cb87448c0f13642ee45318b7242ca20cc26b0479105e0748f7881e3126c26785308037187400d86150c32181c07889e10d1e335200dc41713b627d42d2849b0762006c3c187871436172ca9a841b298216b450389ff125216f427581d1279649d220bc6070c321e5420b85cd07ca179c20385ab077e25d220bc419082e248424a80830f2a183c2d680a505c227d44a18929018e5cea4bac7070e95183e3ca85e70bd61724265860f0c321d2c3a486ed302a0f044fa8975093652da490c0f113c1141e0748f5287e317242a140f199e20fc449080f10c1e181c283933b25a533c6490845509c9200e1f294808cb303ac7c643f193b633c4231880307e21e0c20b865920cd33c620b88030832418a401c3f10f06116440143f187e2106483f841708b241c25c1c5cd0db716b42f343f1924203c420c83f120a6105c22c905087e30fc45c1850799e2106436d850699e3105c22c8cf09707183c303841726762e0c22c903e9707106482049219242106422c846920e5248620c84171706419243ec297039d20162bb83fc8a0f106420b9062883b1e1450d441b8b9e21f2078c41701e2119422c8eb081e310647598417083211c483140298b760f64bbb40238b6e207200dc507003616b4494401b8052141c2f5801b0836201407886150c1e4a0c366841d00451d5e25b909e8047185430786cd083241e425d80231ee1107625c84b700463de2078c419082e41cc2f284910b921cfcaea90888047008c078441b8eae2782014c5070036185430789290b5a201450d86cd0052371c365898e8053185430788050d9a1064011841b083a00a467e859320fe42842e684bf01e63dfa00dc6150c0e006c20b802903b236bc06989210d663414679c4ad1b851d5e20c84170eae342c6af8cf29a1710646db845b0cb23702679ccf319fa106432c823299fb106c20e85df0bc2164a679c7570832116483f47578eae106420b8b8299e3118c83348038832196436dc46f20e9196622a860f0c0e106432c880320fe1a443a085f720f641f482986d908e23acc135901706321b6a401c4590cb3115430786070832105c83890630d221d042fb906d20de414436c865908ca3ac4132902b00da0d0c40193549707117c8314b6b8db21b6a401c80310fe40024fcc303078a549a4f6d1a72b5127ae66d973c9097085410b87c08fab3ecc0dd90548a0f2e0c3ea89ff1096141a4a9c3032a09141e2838b6a90fb106420e95e88a0f141c5c1887d11121f7c46592d7095a57ba43ec87d0b52452a283c87d0b52141c2ee85b313d9141e5c184171112141c4a989ea93db106420e85dd0b6a16e44f695e913f12e0e43e87570b52105c5c189531112452c5b54cdb818e531a5c1cb8313fd31f620c84170d1e026424a4b8390fa16a45c185b70bba22245c8c7df1196594c2829180970721f45b5875797061d5c20b85df0bc236c46d79192971f04acb294b83882e41924e3c3d507ed21f60f086150c0e006c01486b301a627d443e89c696d7185430786070c325a6a4e3c417138e277e2559068938f105c78f49b7877a1f7c4658ae925ad255626689f492a71f7c46596572ca52546347809a90fb12a425387d88a0f1f7c46596530a0e4602425c417083a16ac425851910e71bb409596d69097105c20e981e90671f9c9b448058e9a172c8c947d9a31257ba3eac5010a065b5a3abc41720e11c369c6846b236d1b96327937e8db718cc0219109200d14d609b8131153d017602e85348ccf1b5492993b126a914d601a81b10115147e254930c8a230aec5ed450b8c5a113226ec4dd1fba14b483e44dd8a5614a47f3433386663ebc2808fba86671414281906c858f12e47be42358c5e44ba119c2332102118c839423388ea117c83a41298c7e10d4288850b0d36177c26e40a1808610b2003c0a1000e36f2027c4ff28e1001e003804f281e04a438285348253013ca38804f2b72192c003940f061a08d427f851f0916122423e812919d638d471f8e2d0c4a01841198e430cde37ec3ec889f24a60b1c0a5d3511b1104a6027851f08fa12242458393000e503c1cf83330296055427f95b90c9608d409486670cde)))) (q (q (ReplayFast.packedGroup 6 0x396c6764129819619d46eb800707460e941c9839f06ea09cc4ca8247136628cc293847b19ca33e42378ced0c8a45ec0949319065e337467a8cd9057e0c5c14e8b5a946711ec67549b388f6339a293c007073e0e4c37683310cea09cc1cd847b19ca0c64231852719de4c2c1b08cdf06822dca4cac0cb0cea001c1ba82731729229e1b697788d0352f42a143758196375c3a686811a1218a44ca8e550e760dd47068dfb1aba193c92381bb26fe1fe490b94191bfa481445083ef0096191433e87970876118c2ea84ff1bfe229c2b243759b56265472a8d091aae194c314924703760c5c9bf87f9242e48544508375291e0d0c23a873b1ce63964af291f7213526566d18d091b5635fc31485850b160d04034931b277234fc4008463242e491c39d85451b6245ec9ce8d6a914f148c8eb4759914e4c6a340c0cb0cea1d6472a831b0e8e4c2c0658759000e0e7c1c9833118ae17ec025924d03821a02458d217114247da3acc0cb0eb201d433a93770e8d1d6606587591b6e36ac6d188af1afd226e23182308197375c6e0874101961b1668485499ab236aa118ce65063238b2065cdc104624ebc1cf8dc11bae1524118826d0e7e1d04065800707260cc42be858b0a2e31941cf839b06c6001c1c983310d8a140471f8e0b2b763a12362c39f07360d8c7158dfd2b763962065c007073e0e4c198826d0746163c2c2839b0afa162c3328e4504ae4e5434882bf06ca18ec4148517063648041498e511a2e032c2808e7e81972efc56280cb18b50a4e5e186af18bd08c66e08dd70a92001c1c9857d073e162c1188ceb19ca0a4c89a8741066233e418c85270cca1a4431d85172c2a33b2293ccfb19d60e6c1cf8ce706c656ea149c26305261d0467c429399ce001c6728ceb0ea21d3c1c9839b073e1bb418c833105261cfc67d429380361c241a18363132239da118cdc10a92375c1498263000e149c118889b0d8a37ca118c0071bb6378c1cd839f08ee11c423290191bce37aca238c7b0c761cfc1188d2d1be20d8c6fa82d5068625f2362c0071bb6017c6f1858f0b0a15f42c594971bce18ec3628de9262e1cfc6fa46c5800e376c6f1839b073e1cfc11883631bea0d0c4d945279b8215246eb829304c600d4293889b0e7e1b144588e4316be3832458c03514661cfc3628007073e0e4c1988dab037a265418c88b08d8b38fc70586c51d0926567058319042226546fe863b046128ce6d58035146639946ff8b5fa8aa1fdcae04a33806a0184ae187b50f66485c929945525e61cfc742489b9b821d046eb4527946637046eb82930d161d3c33187511a6d0a4e0038d9f226a00d444d863b05264cf43488527146711946db4527873e0e6c33283630b1616142a0874d172e2e945c98b810e2a149c7218e0d1cd206f4519489b8e82001c1cf839306622da46e6831916f915266e08bbd0e9e375c6258741000e1d441d183930afa162c70885490c7618dc28b82b9113638946868ce91c2a14042388c529137162c2be8517000e226c5b48b5f1be6379c2388d3096d3162c2be85171c7e377c6984b5f96be0a5c7288e7f08e208425afcb5f16b60c642388e569137001c6758ce51bda576c67c45498e9e1d4470885490c221a422a4c01b0e9e1d44708933d0e7e08c430f86650a923664aeb8d990e9e1d447088b69113651845eccc1d16c52da63a787511c221d346118ba518fe2f622a4d33d18961d043a885490d660e8c00383930572315c6868b5f16d239aa708c01b2f7639da6efce2b08e233aa625c00707260e7c6254bbd9b82375c0038393073e2ef4625c74106612ef66eb8dc1177a4ebc03887411bbe162c2be85171b6237342808c5308b248446db4bbd9bae1d046ef839b0726100c2c2857d0e9a162c39f85450f2e17947088517177a3114625854f18912ef61a68c690b161d042be8517000e0e8c1c984051c420ae41748bbd0a9e2efa710c7512bc13846a308d992bca30745e14ddf861a1d0418d80470afa162c39f8ddf0382047c0b293af0a2d377e3a0839b073e0d9473c80071bbe35646cf4ddf8b1616142a2839f07360d946c48dfb2c26390a6acc3191b9934360038e111bbe0c64712431b800e34346f18df306363562686d25d06320c746b24c1d800e30746ef8d0d053a388273cc66504ca095a73bc685266d39d60038df5062e35ea711c035249d091e23d82469c0f16a418246818afa162c3404ded800e339414b8cf4983b001c7038c1d1bd9381e14b82951a2d366600383a307260adc9b78d769a13001c6cf4cf78c5a010c14b9412983b0a646844b6996be307414b8b691c0d30762c5857d0a2e001c6ed8d99059630725ecc00707460e4c15c858b0b0a15047118cf70a4e39ac2328bd89cdf30cc3658cd09cd7001c6f882971cf939a63a686cb172d396e32287d29a6f34dc8fa4e55808e01c4727c1c10139392e269914a9c8f0f4c1d7859d03ca1f7cbdf9650921b0dcc4864e3bacbe45a48cc4391873a0e441974e3789aa1a4229ac5351f4e3eec18c8fac9c6b5f7478d41ab803606acad84e31802e4b3a70ed4eb22ca4e2250dc2e906ad284e269882c93eb235ca7549c787560dcc1fb498f8b961de24aac3af138d107606e8e1c883715dcb3a401b8036284c20d89550036284c20e8a1b0036284c2dc89f50b32177444388d729d6263a713c3e328a1) (q (ReplayFast.packedGroup 6 0x16844044ddf87a60b9cb5b90769ad731dc3c58d6b191d187630e92749ad71e3c3758ad11ad61f7cb9e8c849b3f0f4c1d788db11c2238c3ef87f1108a0794af880ff07f134de2cd8ef49a03166c72546eb9bda34dc3758a652a9e310cabb8c892a56234c4308ddf191e166c2db8d9f0bb91bae6f68d370dd631dc6f38c892c9a310c6fa83c9179234046f6883d11963f546424df59a6e379c5f68c889bcf377c2ad8c8e9a6f303c3758c7705ce32143758c7707a2379c59a80bb1bbe323c26c8d372786037408a87c710821e2c9184d379bbe1bac69b8c769be71e5c8274df1ad3a22226f6cddf191e1bac6f4c78b18ed379e6428ddf191e16643758d6918ed107e24d84cf0f8e217c3d58113095e130c041841f2bf5377e6db8c930dd631dc6968c0e9b831e1c6494db78f1e33aa3f4d7870fd2392a375c6eb191e134c6db8b350dd6323c2dd8dc11b32221c8b39077181d1bae3ca86ea9bb71abc84e4dc18f061bae1e184071b6e2cd41f38c93181e039c36980f70dd503c60e980f09b6f26f46c48db7191d36261e185ad294e36241fe4db79b6e29941f283c3137a37046448dd70ba215546464dd7841a5cdc5ad4dc19b6e156c5324db7878607c4b0f8c890a9a32326cfc4cd190936662cd85dc9b2f13ec0c885449b133b0c63d96229af70ec4a9183f89af30ebc062966d2fe935ce3c489c69ad732142f584cb10ca1fac6b58b3507da4f0c06d80dd0d7e126c26285bd2af232326b5d389181d1df62e5879307ce1df24f0c3af13c225526b2c12b1db9358628d95cf0a2d356634792369a7f1ca43a44619af0e18643f54d3799260f5464787890b321364698c6cb01f134b6173956493eb27d441d4d138f0e38ea686c3ab06e60fdc684c6191079340e8b391469a03271c1e88c0e99f70f541d585a90f0e5eaa67cc5cd25b6006c1054cf58b921b6a677c7df1196594c8c8875c99db600c9c44ceb8b5a5542674c03500be57dc9aa4ce7971a1e1c5d54ce5a5ee5294a514cdfa8aa1b643fa88b90e3933762e586d299b30d141a090bc996f3fec1a18fec91670254047802c8563188c15888b304963f4c811833b00e2047c6df87ff0a7e405a63fc62700be524466b4c7b815e013400d4c59841a0e340f94c55974e1e2c5c64c4b8e56548261fc07b23fd307e34c86690c3d2efe924923b0e0d2ef68448f7d020a3afa088c111229a07925d2c72b0e9102a6b2980a925ad2e662e49382972f49a4a6046f38c62103c0e782290de61ab200dc01b22dd0d1e00d8346972b006cbe94b81803657fa5bbc01b2cfd2da600d969896bf006cb5e46fd80361bf20c7c01b031d203600d880c96b7006cae44ac58036517a530c01b2c6928ce00d95969367006c8f34995803649e24acc01b24dd187e00d861e805b006c01642fd88da0bf2458c65300be18a401a88b126aa2564045836f285e523a4acc629254122c6329862926bd226e15992968a7b47d48ff860b0a7a10e4bd68015094648ea310c5cf0e521de22b3c07526f9152612d95aa889b099c4ac441980921062128d26b2911093e32e924b27d5091e025843682534f7c1b28250814304a48f480a0829715246cf40cb9b2e0c646c440a18036028412381290436032c33a80070ea2163c3a785850afa162c0a58de90ca2093c337861f0c424abc44f925326a24a4c6c1424f8036162c2c780070b0a15f46f4824f0ea21d3c3a68541196e1d1c322926f1c9237c21bad2930a85093e00385230a5214ac6fa84f11b05052e00d80cb02520284123821b000e1d443a783930b0a1d341cf858b0c52052c322917b0c3e0cbc325866f0cfa1504450921706ea2ddc62c8c550452093c01f8c3f0e2a35ea1bac01b019618a409482470e9e1d4410d80a10296191430f864b0cfa228c902889f24a6228490b8007073e0e4c8bd832f0e0e13fc2c585850cde1504376874d06ea11349798529000232dc2b087810b365fdc60f89f51191113671683171ad50dd673a8e428297032c31481290142091c0a58231063619449578055113e229492987b926a236ac18c95c31b2e33e403e8e4e8297001c1cf83930662091c62b40a1848e04a40658dd70ace34246d880a11c5a19443148e13255e4dfc67588a1113e35942fd925302950286314821106ea226c7098e65089a010c314874f23a6485c0509457039e08a427f830d0e0e18fc3578e60913718a43a78cef19f250c4957830d1142474c90b80a128ae073c27f87070c7e1abc67a437586ea36da226c8a12b8a1cec7334375a83a0844314874f0ca250c4957830d1142227c8e9925301424d4427f889b1af21cec22687071c8a18fc1ba489b8bf635fa226c74f1af23404383844d0c7e35ca2fdc11f0382011c7004567a3d204a21bacd731ac235ec3278cf6848f04a406583750196091c09445278c9a22c2123c2470dda001c312847b08c611d48f48deb113633bc72e95e51cc2340c731864d23ee228490b8227044a344c14b8e451c31091e10d824714c238fc23787d30c8a38aa123c47b048e086c231847508de2654293856713661f4c98385fa9367191431f8e508acf39c42b38e56932b11bc231821b132a1f4c5cc864518f63a024cac01b0ea21d3c2fd8e651cc61914937452788c6001c32691e90bf639946f5917b1ad647dc90e924686eb47a42fd4247843633e4231846f19de) (ReplayFast.packedGroup 6 0x25ec4af8937122e26a249bc3b1124a16b4716953505c235441fc4917907a232ca95895f126e245c8f58986926f25ec4af8e21124a16b48f59535126e344c500497b92be53d47108219076227ec71994a1107a597c4be897b1b970db46e54e339c4227ec2d483b129ea184430d82e1137a0f3c1fc89d5107a1bb43ef9653025607340e3826d030e1d2c3a3878f0e7127ee710895f29ea38cc170892523d626f44d4898b24aa27ea719c95f124a38b630b8609079237e635997cc92bf38844af8df92f52378c005c21b0432002c827903d204e40443a0873f209656fc82649838032009c06a86170c22086c4af95690d9e411cb988e35130538a64b88a172a12262a6fccdf905e138864eb8df98c22182430d879525a617b46fc826d0e961d243838ded2a7e172c00587389bf31e542f680210056072c0e68df92ba2532400581a69bf3006401585ab0b5a059a6f1c783123233ac62589a90b9626f4a6082f906da46f44fd4de1ac8e5d626ecc5ab2a6937364b88fd513e133ae3c1891919d624924a1c21b004200ac10f83e31c5a250a14ec29d11e9372ea50977a9b0f039c4c54d81a6c207226aec8cb0fbe0edc6ae4d638e2a26926aec0b105b642b24a1c21b043e250a6adc92319f628024d6c78f1a89264e2e480210056541cc088b989313184401092289273264c49c8a091a2626224c9c3ab121a24fa497c993125e26b4689897a9aab1c5470a4d5187a60f544a24d4f99f6285a6a4c2f923790dae10d821f07d20664398836a99fb1a3c3a349198f0e285a480c5ab0bc523e647988e711f21be4bc58e110f061e1c47a8c4b121d23a60b597588693063499543058b3e0b3e24d945c853b23a410e821913ce240467e89191a9e264c1e782cf233e1d346f189ad0f0e16a433083050d4602ec14e82bf12c50b3e6a48cfd13ce353c4c983cf12320ebc4798901005600640af821b07da25ec4d690292576080c7b682c9059e0b541f9883b0f0e0d226a4c9e719fa23cc480802b004235226a7c9e719fa23cc480802b11d20874010821f1b560e9c1f28d49833a24bc0b78fd899fb24944848131005600644f3815f12023eb263ac3b52f5525362e78c74920300ac4f388e9004225340ce897f07ca467c67e8d49120133f6015801902be355a4bfc97f06de0db447c497f91e60dc44c9494d805600644f3815f11d2086c10e821f129a353c1d3897f11e60dc44c983e519fa24ba4bfc02b0032057c7d0836f06da23e41f2834112fd353e6ae83411aa125364a68d4986de24224a6c9e7120306ec47948e98032008401581db03b2279c0af8dcb033a25346aa88e911e6352449748e9805600840ed8dcb033a161c2c6821b003208646a78df91bc2361c6b1834f063a390471e873d2f8a38cc32981af26fe23a471481771202150c240809c9a9f086c10c8d4f062e36041a08dd89a9f356c1a08d4e9aab00ac6e5801903b2279c0af88f5123626440988d54929b00ac00c81d902be23b4489894b129a04c41b78d629b970e640ed826e93cf0064015821f04320cc4197870502c109be10d80210056087c71f424b8c52092ca47400b8c2e182400c8021043e086401389e700161bb4137833117020efc0688f170d6a3c9c4b8829705e23c6a125c24b114200049fa426f9352002c4f380190432009c06a826e922b086c10f873106c509be78b83191e39002e4ad821b0432002c1f1826f12b6245400583e3043637341b3873d1b9537366e68019004202740d4833b13ce002c1f4838d0c22087c10c81c1031a0cbc228897f1c8a3c747848f211e2e0c5c921497faad2086c10c9029201e3da44bf8fa89b9b002c1f1895b0d1e372e17897a884df0bc413742b184360864809900f20363d9c80e8065056125fe18b897e801724544ad89e70436006410e821f004e0cec1b18361001603446838d05074e3c7410c8f1700321cf4be28f2516d23c2419581c125712da618b9247037648ba005c21b043e0d841b1895b13ce182400c821d0042186c013833b03b21cf4be28dcb16d20e9c38385af001603540f74a15928a451c50a400b89fe086c00c802103d2070428a8f191e4a027478f865308aa002c9dc4dcb804e15f41c9968c922b279c00c821d0042087c10c80271e56372c82e8dcd204203447108b811c92412c48a83a703d23eec18b896305d2264a48ac21b206e0fa4ab489151ef53926013801913ce3cac0688dcd1c420bc24bfc92f01ce25ea48ac95f059225fa477c96311de04c448a4e458032009c06a4e2183b23882721c0fd1d8138fe1b08e2dadee0d8a715c099284538960da8e9e93cf25c419d89e71c5638947164e3b8532407414a904685330a7414c90109c5b008410c80271c5a0a7407a8f669c5b008401380f51eed38ae30b86090d69389608080fd01fe185c30486b512b6086c00c80210432389414e9011201e3aac80c8065013a09b4245901b27724052712c21b0032008475c90472066420c04e826d00ca122c84693b920d1279e06289251c4a02ecabb954f019226664cc86f913cd389605d954f0c12186cabb87070c2e0864810829d0d6a4262710c3e30786467a70cc8e7018a23ba70ac2f92f3538461b696869c1b1754a3d8a769c17007400980d29c0357b40fe4dff9a2a486cb894dfd84ba095a6fdc1552b4937d62d380c7060937b6a6887069bcf))) (q (ReplayFast.packedGroup 6 0x1844368490587de03cc3c785cb2a8a0e3410c821f065e04acb2987dd22ce26f449f9641140523ce2fb86110f1e036c30b86d091df1e1c2d497c710f61bb441e8d65066917de50b85f712491b3ea75898a8bef1e1c1f780f304320d841e285f70dda0cd409596530fbe20f436b887a8bef0fbc079878706c20f142d486d72f8d0d8610f821901b30cc4439832e81a323fc1fc400b81f6182410d80190042087c10c802701b206a4bd497bb0d1e1b5c005830d2e2610ec3678b812fb60cd40e0836101a223cc39f95670bee42a487f821121d1034600c802701a2246cb8789648d9f086c10c87410e7a42fc85490e1220243a41a186350086513a0a5c741209d002e07d97a90dae002a06cc905003200ac10c80271286057c0a59025209e3efc477829501b23cba0a5c9051286052c36749698e825ea2367c0fb11ea1b5c81e414b81f600ac00c815f0c2e184410d821906765ea43a0873f06ce252c36b86cf02963eac8248523207a4044825904d007e195466f4943920a086c4f397a9071a250c81e904f0e7e48d44de83711211250e07d86d6920b03ec00c8021004e2414bd489431701258e2cd88fe920b03ec079821912c624144b789a306e640f480982970c2e5ea4aeb905892c726a44b1890885330a644b4496386e6185c30486b512c65ea24b4cf17052e3c6a4b1c2190d1e416481e9013052e157c4b443839a1a0e0c596494f85f22cb24a5c21b043e25261f5836292871d0436b904e9273166c6a346ab8d560fda489c1db122524be1d797512e91248e09595a4859b0b5416690ba922f166c4ea49138e9a0fb48cf48ff9086218472548f981ce3e3a47ac97f132226c41b988f48daf262c4b882e313ad03ee10f821901f60e3436b833112b64794bd448f391e623e465b8ff291f30d3c66c90b891e7437c66c8ffa91db1b2c077954691cf16ec83b46d7814a03ec1f2893f12e226a407d83e7142e03ec1f189bd03a603ec3c1898b05f20f34acf88db29d503ee07d839308051aee14e897081f725c407d829d8d5e27c207dc0fb053a467a29ac46b28750a761e183bf0a6a25244a589130c2e182410c86b520b2407471d829c8a6b0f0c1df8019004e5ea406886172bae08647939059014a407471d874112c60c6484c429d86325ce2137c02b122e0064079829d0786057c29a87950c2e182430d86d70b9a37b4a6885e7251a1aec47688f311ce23fc09c826e91db0ccc4ce8923026209ba36bc0f3122e250c29a8019004e03cc14e83c301a200ac48b815f004208640ce92bb11e6386478b8f09062e3c7214ec0f30f2a245c00c821d004200ac10f8ff10dae057c476857d0afe0e9c1f2819d25760a72476c5350032009c36b80d10056245c0af86170c121ad407987951fe21844010861b04325324a9a81a30e7247848ae88ed1f72380c47746d78a6a009c2d6968c8a6b03cc3ca8917004200ac1e08ff10a6a16b4a6489870346172c010861123c2185c36b861b0e72086ca7f845511da40d47f19079115e416a476c4dd1cdd14d607982b18782185c304821d04325d9c35982be84df3edc7dd86f913321abc4b6414b84360084015821f033e593c0d140f381e61734158878f04de179427080f30b9a0ac448b80210056009c0a5853503460fa4b3a45358042009c28ec0f52741052e3c7826f0b9a076cac8814a84df182400c928d0b5616b428e414b8f1e185c01385e50946052c29a94e109ea09bc3a08593090a5f144a78daa8a6b245c00c802b004e05944e6897c84df538439d8b98829717943048019043226242458489087a2e6427a873b0b265f140a5894a81e70ac43c78783122e182400c890901e64a344eb8535258a26244c9843c81e7275c48b82b10f061e3c48480f30a6a172448b861700320084015802701a6035493f85ad07920ff40b294e109ea1cec2a291ed04de0e6ca5c4535927224ba28ec02b122e00640af86090c3623e2079c53501e6455c17840f38a6a008401380f305621e3c48b86110c120064015861b02be1474476976b013609b49bc92c711f31c1c47c833312f523b648b802b0032057c158878f004217844be9595033e4aec484451d922e00ac00c815f00420ac43c78611013a47d44be851d13261d040cf92bb2f8a23b229ac6170c12086429a86b3057514d6158878f0f0638a2158c9170c2e182401080270a6a261c2e585cd01e617ac15891570d6a0bc44eb8a0113f6260a500c01900420274bd349fb89165e9a158c5eb0a6a006401380d507920ac4a3092890e950ac629a85ad0032009c48b94c9130e172c2e689fb01aa0f241fe82890bd6138422a86170c121acc27f915d004218448f080f314021a3c24a82b125ea41ac83184bf1edd28064eb89a9123224e451e49fb8a6a16b40138917003200ac0b289cd918a0ff41e480d4930f16b4a6481d9122e0064015861b2982059446284fd07fa0e4c1e483770b2514d648b89090a6a24944d48d4f13ad25f601589170032057c304861b0e0e23e44bd843d066525ee4e68d5b133914d629a85ea92bf03ccbb548f9922e23e447f47798c2e18443bc4535922e172ca6086090c361c1c29a96fb09c114d6015801902be0864476853512951de63688778926f24644eb491792b6245c6f18e20922f388410c83b1122e26a41c7883d2cbe262a1c7c7df119602c41c749179c42) (q (ReplayFast.packedGroup 6 0x426a14dc06f04da4fca14cc2991e5a0a6ca1c8ebe85370a647968175209a02bc3df909b0c5203746e7803508f25894450889f242e1b543c0822905360a3c9c884b720fa01ec94c42998532042c75f42998ca618a4037851f20fa118414c905f115e4ff47f38fbd023e1ffa14cd07d08c2417c32988af27fa0a62299c1c11f79147e025806f0ca618a4240809d20be11d49fe96ff05333ef40e08fe682eb0a6475f817520fa147c8378def2126194c3148533225a3df2299c2991d7e05d483e851f20de37bc025848105c2088412082710f61147e28f887d2111147e4008f7d05323afc0ba907d0a66427ca4d8455090e147c84994171e5914ce4008f7d05323afc0ba907d0cae338428f8f2d008a4fbc84984870a6533860ba907d05323afc03a845508d64844849487d90023df402182991d7e05d483e94471346424c84f887d2bbe1e0243ec289052a4b54796480182ea41f414c8ebf00ea019408390891346427c9098ce1212514464d1909e8533144414c90928a231444837863500be05d483e865308e633dc45f909b2bd6427a288c05f02ea41f414c90930ca61444973934f213e3df4a4d81d588fa0752288c03510021b5490b8d4f28e608d422a8f2d26de426a14cc299060b040c7be429982ea41f4a2381d5821e42220bac1d502ea119475f417583aa05d422c906e82eb4ebc0ba41d582ea0b8411081d51d7e1444844848f060a41bcaf2946121360aec14c8bda860b075475f843f060a21f482f41d5821e42240ea889782123cb20eac03502ea5184837863503aa1fd411a924f0ccf379484d41d58cba01b436a92e703aa427c7be86d3015e03dc07a8077259905d684986670cba4fec0ba466788c6424a0bad09308c63cb4314865d00da373c69c8ebf006a353c36a88971efa02bc07a80771fce199c0ba808a9a9f18a49784d398c524ef45c9c6d528724d3c7be45118cba12e47be851121264fec5c9451189723df42888b93a8723cb2288c4b7213e0b8411080bb0a3e0a54837848d27aa144243ecd4f0be3197403685fb100221549aa8d3924e514ce44a830500e202740e08d4f20bd0c16182907c8a5f151c26e8b92860b3f9c31a8dcf20be22341a088010be2474c90b852f0a663774a2b887d286e133c1824d4fa83a3ef26a3c4bb1ef934d665b8d0d8ca242bc9bf889f1f7a494c66fca0919b34d447f34cb78c4e099c130905f204640e4b7f941d291a3f9c7de85fb11410d9603b807b09b90c26392830906c9310626a8c409897169424d8574974300dc23893408347005c00981a282f7046c1a281ad02f52b1e2e78ac6933b36bc79b494389a6250a486c3ab121908c6118899c972b0efcb9f4b858f2234d2596c4692a992b461b7928a958f0634b704abd8c9a47da50ac5bb1d95252e395894a8bd316ac2f44a09808e2e82501c5d11b2d28061f1923493f718d477049e78dd62b424e6c78f1895106631e841893630e4c6bb47d384361f4a4d1c48526e526760038dea8773001c6c1429f87720a7a4ccc3bd1579090e109824293270f5c7264127ae6e049a1bec37d1cd926461208b8493130f1c5ca49878f0e5f1a4c1c3ab158d25fe1d591ae8c6f18dc8d4497d877a55824bdc5bd2de125be1dd96328edb0f7c3b6496d8ba65ef24b2c3d92a6121a641d89c690370f9c3c895788adb4374abb44c587a215b42b784c5103621a41bf964a92935c4ca038d14923b5aac443477392e21dcc30b860905c20f046fc491b843a087c3a683e7074d1dfe3ec89248ee7275c173898a86c35b6c41e42db924a0864170877f13520d842fb8a0f05b626f21b0c3af1b95092e48d824b21420d8449b83eb214226f430b86110c12186c4eb878b2d36416c13785f706e255ac484436192360f941b0424b871a092c1ff894901f50d86ab489231ef1092e48d838d04961dcc84f83eb043640d482d83431379092e3c1879704de092c2fb83611239092e13785ad07fa0c3410c901f043640d410f905b06621d0439d908f213e0d0c125845508de45ec83549498c2e18246fc441d883a5cc47bc82cb1ed105f61e9817d2c8125164918f6a82030ebc1e985bb1ace0fe408096b292870b940758d409247361c49f491587aa245248cc3b524e924563c497e2921f5c1cb81490589b227c22ffc8e701ce2042298c5f713ad0e3e10d821d043e368481d8da329090dae37b86f10bfd0b6e49289a9003200ac16d81a906e604c40af8fac85b70dac3c589a9124a0ebc10d821905b624146a88349121e0e3c41e8530920b0fac48a42db8436087c16d872b12910b6e1b5878b124a16744d485f7075e3544bf78905121e251416d83f707f202c43f597b885b72514bf78d510f1616741d78219107620f442191670fbe232c4308a1503fe452416d85dd02d6037409584cb1b0124163c589a9124a0dac6a885f707de0864298883d0f2e3572298c78b2cb214c438483af04360fdc05883670fd605ac8a3893e86d71e2c4d48925120a0fa41b5891912461c244a1890f07aa5964298494399f6155450449238436087c1b1491987d2086c10f94e8920b086c10f931091df1bb44914779aab2178a2fbc5f7124a0fbc07985c90ef20fbc48283c50dae23ba482c91906c123be10c88ef142d1de63c787290ef123ce3c795788eff0f141b045f78bee1e3c2e5892511e624143bf891b8c2e) (ReplayFast.packedGroup 6 0x122c844806720fa01c4102903904ba09543358756840b013c75f82030066047c0e0820521461894038845500ce1ffc83e42058a2a4832033c04f1d7e37bc2408066809f013c84983651fce081483e807f24450816019804f212608ec811905f1ba201541b28fe72b1240e408f81bd0432374c23282231efa01dc63d801b1e5a02dc018946927361ecc29186d525ee0cec0d382050a1a51c2111c23b2046013c84984bf213e197c081904d04d2088a1b2c04f212608ec811905f037a020c0b581cb06ca41f42a384dd2bce40e412f8a3a86cb00cc027909300aa5102111d41b044508ee019804f21260154a20907d1bee428c82f81d58c6600d4ae183192905013e11d903903aa41f402790230516383a027c23b009e40e211dc20308aa417c11d88b1209a408c1b2844d1e5a0ab4954947129b6035a1b2c653040611541b28032889b00c422a95c08477225c1018455006611340ea823a889b0b8433a808320be40e413a88b120460864a3e90a30c4a5bfc89182c79fce31ec7be423b809e41f482f821b058e427c1708675010609dc9338304809f08ec82681d50436417c027889686f337dc851404fa0fa1944101845506f23f9c0278d4286f300cc63d830486cb1ee46fb88a526ca428a163c6510406115401981bd2416227c45292530f724d4425f94691fce0b1c7be423b83aa41f411d905e84b712fc7be423b806606f470790230c92096ca0296111e5a426c01888cc83ab086c1018455006611f4844823b213e19340ea904d0a92408c9f588a50f7204147be905f037a0174a348fe7058f31ec79641d583aa080a145c1bd20bd08ee82f820308fa422422a8033037a043c82685492046476c01a833b0516428cb06909b2b6651fc79642038cea019e019917b0e8d00ce82f823b20fa00cc84980671d7e11ec7de8203204622c45b490390676476a101c0332126019c75f823b20fa11ec101904d1f7a152481c93bb27d108ee7de80671d7e00cc849847b20be4eec0db406780ce408c163907d0066424c328823b1f7a4ff482f42c780ce408c7de8033212608ec82f93fd0c96159a14dd1e9207108ee01990931f7a118c23a907d211257944d1909b213e417c293924680cf080c82680332126019c231847520fa1134844406780ce22d483e406784064134717909b0c92099ca028f2d0536012c11e830d04760a2401990931f7a019c844905f0ca2188c6e781bb0cee228444f88a311521b5490a86b1262a12e434b909f1efa499c81c92f706f20cf41d88ce480cf00cc84986510c92080c8268267280a3cb40258fbd09161ec488d809f1efa40e4038821300ce3f9a14dc4ab08f1080e019909305363df4163902306ca12dc83e82030a4619e424590890f7e14f481c92670ead14f6231853c8f7f118c12e90390a7b4ea49394203858e408c29e9470816b03d410180b48a7b00cc1b28679096e41f414d8f7d058e408c324805709fe424c231865120be350c33f8fe7113e14f412e8099276a40e233cc2c72436408a29ed237047912de1b282c7116a408a1b2cebf0066424c163902306ca1ee445295b724350d9616390231f7a043c8449617243641f422a806126a50b1e14d8f7d0066424c7de803f058e19e484d83651142485ca3987811e5a0a24028929686cb3afc84984b706ca41f225bc1752072424c338853d096e19c497f46799d7e05d481c9093007e08841708235242e22841b2907d0ce214f49f5864d213e09dc933453d88aa4b221b2c46728e90b1e0ba903921260b1c90b88a10a7a0d9483e453d80f25082163d4730f024fb4796429b858e040c75f848109160a6a25bd347213d0d9631486510cf10b1e16390230066424c7de803f02ea40e407f8f2d06ca47a483e43658ca218a49b7909b27f208d2163c1031d7e0d9412e80732b560b1c12a436582063afc019909320720b249a786d5113e0d9483e84b908f34224245921a86cb00cc84990390ca619246e88dd30ace01d42408669213e0d9433c8abd0c4a426c29e90a286cb417c81c8fbd1fce0d9c0d68341038e292a163d07d0cd611e2019c0331efa0d9482682c720fa37bc0818ebe858f0d9482682c72112518479693af02123afa163c033058d0d960198f7d0c760d9475f8def091a226425b451f81fa3cb225bd09f097e41f223cc4bf213d0d960198f7d010603f4796946117790a6e83e822389724222019cfbd044601bc03d80791d7e41f481c803306ca119414d926324e5088e911822320f90a6eae0905e8447088c811829b1d7e516c81c8fbd037200ccaf1939b08ca3f9c291805f01161ecc0e693b48537015c135848d0f61088e7de822320724e1c826829b211251842448f2d02123afc132804b0f610a6e7de822320724e1c826829b021e3afc132804b013d0a6e9c3904d091a043c75f422382ea413414d8ebf044641f423f9183288e422482f8477096d088e0ba904d05363afc111908928c23cb40dc84652b66426c07a80151a3d088e0ba904d0532424c14d8ebf08ee0a648498175209a0a6c75f905f037a00d402f808b0f6a485ca2a90a304463ef48bd847f20fa03d4057847884470a648498175209a417c14d8ebf006a017c0de808b0f6e48543da9217062e088c1448d0e896f05d4826829b1d7e00d402f81bd01161ecc929852324e6488c83e4479896e3cb484f95b327aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x974811905f283a42bc7de88a1113e17ec9298cd88207013c84980ed20fa1944019906f0a5e20a49bf8fbc81db0a6c02ec103213601748118e2f209a042483e80ed009e424c329803320de189ca1f889f256e2e4c796410980ba408c081909b1c5e413408581091ef9042e019906f009e424c313939300ca422445f8510821301d402e90230206426c717904d0092013c849803320de189ca4d909f117e4d2403488a11fce474c97685330139040e02e90230432013c8498653006641bc313867b1142227c8e986d50a163cb4081907d2f4a099c826905f269e4c6c7be8fe718f6211c7de4103806641bc02790930ca6189c33d88a123a6142c796889f0daa528ca1c80eb1ef90176027909300ba2284081405d80ba41f403a8175209a00cc8378043009e424c8e992170f020a24084889f0daa043c84d95bd021642249c68f2d008a32dc04f410b8482268c9648f7d00ca042a087c04f212600cc83786270086485c114878123a63774b0c81750ca6084c041840f27a21ab425686f309da0bec36e87cb023104260279093020700cc6ce906e80bb0174076c4e121110176019906f0086013c1279092809f043c7de81092046040c02e8ebf009e40e4019906f20be03b4243907d115e17c47f340ed809e40e482f810f1f7a040c076805d1d7e20a4a248fe6821f04248118103006641bca0e905e8213017475f80ed265a04247de810f1412151a084c1090cbe427c02e8ebf01da4cb483e8049040606c424787b104b5080e02e8ebf01da4cb483e8103006641bc281804f20721974a018fe720be01c402490a30c621e842918203013d0426084805d1d7e03b4996907d0206013c81c803320de417c10185230a8e49cc42b9205040a28247de42058a061322101d05f00ba3afc2479089020600cc837810f1f7a01040dd81b12146134c8bb41b1a0be06ec84480ed036241343a090a5014a17acaec41b1806641bc281804100ba3afc081968f1c5e363421485db0e824292087d05f009e40e402e8ebf01da4cb483e865d093e10641e28103006641bc6e9947d214614046a18fe71b7e1f349c29574821303b4a4c410380ba3afc019906f08aa116444a907c81db017475f804f040a40e202ed05f009e40e4019906f006e0174339804f207200cc837803701da043c42840ed8206408c027903900be00cc837803701da41f40d88fe700fe484c97c9089214606dc2f7862d0492426c9ea8109213e0cb4ad78fbd209a4f3cb4784a91e5906de019906f08564bb425384a91f7a426c3aa8f2c836303b483e81032046013c81c803320de00dca1985f50cae10ac84f93d52136142c2538f2d21125a3ca238305209903b60279039006641bc01b80ed10b6043e3dd95c0816b01dc05a82fe81db013c81c92f7067a0ceca51888d1fce040c81192730a4603b484d93d5213e387cad786cb24be4134b328269175503b602f803320de00dc109862d1d5210ac07687b52b810426027903904724f54b97904c81db16f47f38219006641bc2078dcf08464bb47de810f00a61e7405380ed00363df2081c04f2072017c019906f006e373c31a805d18ba3ef408187b50f66474c90b86d524a6515c6ee81cf045251542cf830f062a042484481b1288e41f4a5192f724e609ec19f84eb0b7a126c9b641b1a14618e4144803320de515c6ee92530daa013c81c86350426103c6e78f7d021646c484d850b051e1a9c796975d242641f432e94a324e61e6c16984eb106e1b72087c4ef023a4da2085d039213e387ca254109806641bc027903902ea413408582fd1e5a426c026889b020a3df2081c04f207200cc837805d006e570202ec03308e241ba027c03320de013c1328ebf08e2043c7de804f04be408c1328ebf20be098c826821b02123cb402e87b5242e06c202ec10300ba0b1a0d8c03320de013c12f902304c641341328ebf006e08d433381ce821f00cc837804f04ca3afc82f8263209a097c8118d330ff61ee40818f7d036241f4a23810e836311740db404f806641bc0278fbd28523afc1019023036241349c38f7d00b6417c2388c5c8363080c81181b128523afc019906f009e3ef40818f7d288e41f422e806118ba417a101d4291d7e081c826810304063df2103d4291d7e4e1cb47851f1ef9080e03c945a836350a4087d0891d7e043c5de93872099019e9d2909e809f013ca148ebe809f013c04180672046516c03c8bbc80cf510c7f3804f2112417c019906f0c6a11b401b805d02161ed479691d3242e0bf4927909b05124cd484f84bb006641bc026935b1ef9013e02786650362120c03341b1809e148c8c2866500cf5b1426e404f809e56ac83e404fa8523afc82f8665087e5ffca0896c504a63df47f382070362072c2a38a4f01de28ba019c04f1d7e080c84980332072199403995dc8067019c01982032126013c75f848d044620a426e85471fce264482f42238406424c0278ebf040b09b4135904d02ea408a101c20300ce41f4102902304462164452862908aa4aba111c223009e3afc101845500ce41f43288cdf0065088e1029023009e3afc101848b21121154033907d0ca200cc111889f24a64d4425c8fe71efa0a6481c821b04c231ec82693fb1e59088e10290230c52080c22a8067255e41f2102c03306f2080c22a806720fa194410289e51fcd08160278ebf0406) (ReplayFast.packedGroup 6 0x2d2a068c78b01a109861ef84d31a61097e1e882e71059096e064827b05ca1eb44b742558056057c0b280cd17d9014e02984f684a70f240f942518f221dea127c78f131d092e125824f144604e4538424f826204dc56f424b9586295c0998c528017002c63d4249801622ca11dc00b183d08e60058cf8846b002c6eb42238016362200dc00b0035087e0058346843b002c4c4421b80162d7a10cc00b0df9063e005818e840f002c406420580162d6a101c00b14c106c60058a3282fb002c4d9414b80162b12016c00b0c3d00ae005802c804306bc0dd8ff280331ca4b32400b8056256c00c80210baa002a015c02b003104161ef9170805700ac4eb402182fa256c00c81050056008410f821904de0f1c198891312d2052a082c02b13a6002e01580211c5a0414005417d803200ac010817d1c5a1b5a0bec0212ad225120a5c6090c2e008471686b5126e1aec36b90fc81f716b4962402b804238b407d40198042006407d81b1078202ecbe686a30efe0084a654019924a05f44eb895b0042086400c802b209e409410187728057008410f896928a6002a00cc17d13ae256c0a5853100420064015815f135208143cb800b12960a2447a8773207908167df8131121105f629881048297052c0be89d6829704144eb895b0042086c10c8271043e002c16d9011207a052c8259453063226a2101c295052e1f620dbd7db2dc60cd20d8c021043a086499380fa82fb09bcab585f682eb0eac0be410f9b1a3c7a082c6170c22182430d81052d35042e9e18796821335f46c689de820f0eec7ea86af054104163c589d681f31e2c6af40f382de0dc4b5d40d18b76377a013c4d321150086170802106fe0ec41de89d7124a041c50b898b2c9227c2010c2e101a2283c07c89d70bee27c42d285ad03c2275c00c8021004e03ccab58909020a26f44e68a1717021bb44c34105879e0dc41f9883b11ae33aca9a86cf142d03e60688a0f01f20efc13740f98c2e1844304861b01f2076c1cc89a11246041207cc0d1141e246c50b955d05c2185c30886090436186c1f183e5049626f44d0893f1246262c0e991991ed23db4168899281a303444eb86170c121acc4f880f90f0a285c08389252ece031c6828f2712360a741e08970820f07641e1891a81f3241430486170d66166c170821d0432041c0ec83c312360e3c50b85b90bba222444588cb0f8e373415f898b017604541ef82d501f1041e4f8892513da0ac44b840d18b360b843c580d107a2262a082cd271a52467a081c59b0f1635ea033cf7f1c863cba02fd1d12ec901761ae8359074d015e31296fe809f017c02b9065265a3ad4b478f230062013c238805d210e4964033902e80af015ca20405fa65a3ad482a81bd0206488c832804f210e2e8402f945b205d040e03d86a0809f4194027826b04be3ad4817905508e200dcae087b30daa4c0c39e8032809f013c02e902e809f41949968eb508e251f47d9805f009e410c9a982510f6618b436a90832b5e4f54842404fa65a3ad4832947d1f66140c01b8471009e019e42887bb2b82415202ec08128b5013e7548e39210500ce0279093006641bc2378067020600cc027849500b9040e019906f00ce3afc02790930206192c329903920be02040de91db23c2564407b8f7d00b62392081c0671d7e040c7be807b020a4a64796828b28d10416019906f009e51dc8494103809e424c019906f0c4e4a840338ebf009e424c019906f00b60a2c66b40ed900a082a033c04f212600cc83780ed207252340829089009e424c07690390ca6019c826803320de227c0818b93007a3cb2082c1052136019c82680ed207205d4811804f2126194c019906f256e4e4c7968f7d056a4b52082c04f212603b481c865300ce4134019906f0c4e19ec89188a11efa474c037850b25323cb2076c067209a01740279093006641bc03980ed0c96194483e84852112041484d84a71b1e408c12e8254820b013c849805d01da194483e84852112193484f803320de1a6433f88a123a6485c9c68f2d020a408c02181cf24b20a24b7990a2820b0974b0340ed806641bc027909301da189c33d810321124adc79688a123a6019c8268b7b214606dc81193ef020e3df2081c03320de013c84986271142474c21684ff113e494c02e848520fa2dec976935121463ef47f381c10bf6047c906902281db01740279093006641bc01e80431e5a408c12e9607213603b42539089090a343483e40ed806641bc02790930c4e010c811825d0cf622848e980411f7a51f48518501084d019e019906f009e424c31380ed2136040c84484a700ce19ec29a92b7114201040218f2d23a63ef481182ad084e564c28090a280cf013c84986530c9a019c81c40ed809e424c019906f020a427c0849089134603b2084ce2f2046041484f93a52072013c8498653006641bc021810916f6428a084c6990c7e00cc837804f21264adc79682b30d6d0416019906f1c5e408c02790930c9a040c84492b71e5a4fbc6a3410380ba013c849803320de1214076cd3520f9017602e8ebf009e424c019906f020603b4709907c8207013c9dd909281db1384844905f006641bc02e8ebf006e013c8498627020a27047be8fe72936427c326867d0e1a228479691d3291257047de9039043631ea02ec04f212603b483e865100ba40e4019906f0206)) (q (ReplayFast.packedGroup 6 0x1fac8dc43338786244440d8791120637543b38ff10b6a0a5447588f70fd659020abc4f702ad003e007890b0abe15540ab8a050ba614f439484f50457114c2a0415793c614f4505400fa9b6166c20a8413001e251c48889dd135e074c2dd83d3103a21a2007d4db001e166c20a84130456074c2dd881d052a20ec3f5815711f6240c8a396410a5a23dc3958032845723ac2aa893a82af15544e8899f06e60cf2007c59b129a05ac2db8941060a0f4c4ec4005800a27cc4fe91eb2c4255dc05d89d90b361e2c19f86af12e5001618e8005001e286209dc0512511003e6a589d8800b166c3c580050256053c4d5840f082a1be4a95925b0a11001618e89f30f160ec42a6855909fe06a42cd840f001e001420a85f9082608ac46488cf11a22354436885f108a0ccc2848157027611746e4906d07022074a3885d7204212bc18b93fb07f5117622e8645087a10d423fc095039911762cd840f082a104c6d6881d038e28142dd81871281055e2fe840f0bf217cc3e787d11172228438c867700660e0436f81570e7641c20abc645087a055c3834381881e104483d906d07024242199c5590b36103c20a841108261bb437c85050666354c7d8881d0bae12bc7d980bb08fa553c4cb422b89fe00142fc85f308223f543ae952b0dda14141998fb128e23e9c1159217114219dc7da838188fe01621a3c2492ada00aa18ec40f0f0a0d1c50285550a9a144425989e908ba536c8f5815113920e044cd896b07aa36b46a982e92552245c18e8d9a8967166c50285110ec614cc8f596212aee02ec2594533940a15344fe45118aaa242a1d4c24903950e063c285b90b361054209881d110e34021a3c3810f0a16e42cd841508261444b1081f123d655dcb73838d075202ec376958b0eba232440e81d3068d14461c087850b7227f429981872b1656341c683cd0a9201ec07a80af03e615e496187090ed2144447045498f0a16e420a84110826151c384876911b636cc6f345338f0a16e42cd8533110e371a299c415082620740e989408a3f1b2ca8943819216157c2ad838113f912de2ad89fc87031e142dc859b082a104c1c081d307c22074404888711b61fac25b85dc87030e041ed83df125a564429e89b487030e0428f8940870313d42d787850b72166c20a84130a6620ec41e884311ae207446588610ed20e043ae87090dda146c0ac85490c0e24d22a4c4f50ba25c3429a959b036114cea6d85330a7a265c6b989c48a7b1744a6d84f50b5e076429e916d07fa14640f78701071a0e4c2198bbf041602cc0d8453d8ba213d40a481590a6a566c0d8802b088e0aca29ac5d109ea16bc0ec8209041a31640d8839b269914ce4988d73126512de25b876a820b09ec0824531830e14be0a781c68a4f3f54171918c8a3f174411a451190c2340219fc40f08260cfc3af450d899e12ba285c40f110a27da259c40f0966259c4b089770f162214a6c94ea8967103c20986af0966217c4688fd51c121e2c4ee4347881e104c499892b126a1e2c1a3437d85d20f4cb63835686ab0df41aa44f78ba608d20bec17d263d13be3cb8092846b0f0c1f2823489db1e241fb44c9810a41fa262c2d3142113060b592cc897f1e5416344bba3f6130225bc4bb2be111e63ca86da88db594c2d493ca88bb27a4b1088fc88a74f0ca4d896c889b232c3ef965311de4602215c5c925c9109e050859288471e1c4e34359882a104c1ac438fa586150c39692c8824f4b34093957d08a50bf63c780da85b70ebc1b99359293d0b4e17e82d309960b6c50c84130f0e36a44c6436586ca082a16dc2d305fa132c4f982db1b6e249a1bfc17313050d962d683c922ae002c1fe42d385a60d9417e878707aa27cc0bc82e713190d961b285ea86f30c0ca5743658f1e2862169c2d3124e4e2c4a0435d860655521acd4eb0b86535a1a3cfd50d5e0cfe468885f09650c563ef973c85fb0bf416984cb13b227cc207841312820c542d389ea862b088c49342db881e104cb8185a719b50b4e4f982d3099617142d281d3082a104c18a82da85a70b4c2f5430583a6105420985750fe607f2169c5c50f2a0b4c3c78305124e074c4ec8347052a169420984151bce27a40e989d9068e0a542d283d307621e0c19f81b52d8e0cf219fc3d30f0638041b88373067d0d1e1e987830fd620f40fe81b506790cfe4d5929b13710cf61d895ac860b1e0c0e98415082616a41de881d10121f7441d88c90fd6594cba3949f0eba46e409586ed060a0cf40b881ad2b5a273cad289d0867b5d640fe83d313b90c1609581af2eb226bc66a89c285f70b9c0bc42d58f0e14b43a942d3860a171416984cf13e50b4e0e9841508260b6c4e488fd05f60b541698de710c90b6e0e9840f082a104c2d2881d10ba12bc05d89d929560b6a182c1d3082a0f4c4f985c5060a312a18ac57507a60c163f9966a85fb4a444ec42fbac420b6e16d85a90b4a247a16dc1d3082a104c41887ab05ab104420980e909850b4e0e984150822104c4f485a50b8a03a4a568830858f132c2f542b38ba2541a158c0eb01d22c7a150c34f19d10a7607583d109a616dc262882d1c960dfca9d8886853709842b78da8853316943c28e1a852f527cb538e14852b104c20a880885170ec4b2d971e821f3d1c4ce41098212043a0b0c04d195e05820c7c5cd031e082a137c5b90b76) (q (ReplayFast.packedGroup 6 0xf24bda461187621e2c30886ee8de71e2c1d886ef92c60fe235bc6b706151b7e8d2952a8daf166c6f885dc8d9f1f7c8b146338f7a18ca35dd2fb2b1d0a9e15382ab074d17fe2ff80c9018e2ab22ffcbdf018a2b8a130cccf195630cc66184d904c22d3c47385ff22ce031c4438af10532352c6684261999e30cc35d826117dd1aee26c956304b65b4427b426187ca166c1e084070f061e4413046b78c1a184c35ac6d12cc91ac60a680cf2019157e1aa81f90e121fbc8b3898f102e20ec35f855e86ab0f4c1b8816f03f21fbc3f69167102e209c41d83548d5b46643f787ab278103ce0798a7e8d4f0f4c1d896b907f119f606385748cf30ec433e867907f11a661e289528cff170ca8946798cf220ea30fc62b0df622dc30f4679a2ce19e433ec3d507a62d4233dc6d90e3a21fc30f4679acd62d3a33bc6b1115618ca339c3c5230d199e17982bc86d71e1c6684005800a0daa054c0050151199600286ee8c9b00143cf4243800a090a008c005002118fe0028798801b00140064633800a20d2311c0052611187e00288788c3700143cd4617800a1e9220bc839155903ce20b825f01e6330c619883917dd18461e983d11635063e1e4818e81e703cc1d88cc318665c0c1e882e705661f7c3c3883d19a20fcc4e68371191903ce30883b1169e30cc1ee80e71a260b9c66889cd01e6279a308caf10b9a16b41e481f321ba0fb46618c3319a217de3c38510882f29fc20b85f719551826982819e8bfb459c18245fb836a3d022fbcaf104be17dc2fd8315969e334418a8c328bf7330c2e5975b2e7a1f748b38b4f0b8a41dc8dc8c0a8bef17dc3c18af104be17341f28b95298217ec0638cc28bf7058c8ec86b901ae3c9c7848131052504260848d7c8bf31714074861c8bef2bc412f8c330bf20c542fb8b4e862b46643f58315198517e6578825f18661e542fb8b4f01ce33443be83390b965d6c07b8f6502de32322fbc5cd0f2a2e54a6081631f7e04c40998c628beb168437c922c8be70b9413d896e8be30f640b785ef826660322bad14f25ad105e2ba8cab04be555c5a780f70da639bc20b45db85d6370a2ecc8112be1175e248866d26f1167e1e3818e8aeb097c1118caa8adf16a4a4f425f84be333a2b3d65f10f630d225bc3cf1815097e26984b70f160ec42cd8c330b6e097a25bc4b71955157eb8b82dc8a93222444880b12ff514ce3c58caa896f12dc6674511a782219ca7544b7896e14442598a7f155e30cc6468af1077a04f457881d107ae14cc63487dd05f220bc13d8ba32ec62fba29ac4d9198514ce634946315e1144627b859b186609861308cd08a1730cca848cd089ef1e1466844c189a60a6a25bc4b7098229f46548b4d005e0f4c63380930f061326b6389c68983166c5a78d69098113161b89678898312dc65544bb8f16258cb2f40d187620342080ce47020203fc0869692896f333c25b8b4f186612ecbb18ba289772fbc50a8cc2896f2d3c66887851c3a30ca259c7910ecd11b671397e91401063e2d694a707fa01341f4818f015e4b6a22ec6cb099a53ba229c7eb0fda1f044139662882b126c9c480ef0d9653e2209d0db237103661e2822d06060362208c22d2941103e1ea83ad29d60b8c8ad43618b360d82206c4cd0d9636521b0cfd5239a181a1a5c3e103a6459c46b834b105d0d661df8169860654140b443058b521f744648d712bdd0a562cc860684a30e3436141698fd6236ca9497590e1205ac71341578f2a3fc2011c66d04a100161ac802302ae0014262859d03a2105420983bd06c205a2011c40d00460a54207894d03320c140ab89d913b626fa207c40d098a1554502440d82ae0014262859d03a2105420983bd081a27cc50285b5103a1f7444388c925ae2ba42ee440d852a0bec485402390760014262859d03a210542098022852b0a544a04305852a25041ac83e70ba6082c0ab84110f22132476241698aea202c3f388d3230205a44fe4295860a0a52199c16b12990c1626285bb02560cca14ac005077a0014262859d0b76104c20a81d102ae202c46995ef000a13142ce85bb082610540e885750fce07940ab829511121774255830507ba2612182c005098a16742dd8413082a07442ba87e703c60c140b581af038e23f21acc157000a13142ce81d114320d644c643818e0a33520abc4c50f0a055c50c43618b6e1312128d1e1010a081603d91b282af0e041b084c513b2206c50285b504a21c240ab8941098208120abc4c50b6a1054208815684a313141b089d9103628142da83810f061044209939704a2250435f96410bb612ea1c0c783000a13142ce81d1082a104c4df95450ede16cc2ba87f312824e244c643618f16131219fc72d0e4600b2199c00503a21054209846c863b13d42e9854485f7061c4a642b387a20bea102c0050b52074420a8411082621ba0f4c1e902b214d4005820500f60aca107c5d10362083a169c361138d001616980051421055e0bb9641081a14da002c005124d003e0f8838d2b15001618e8005001e12dc485400f8b36003c3c1878b0bb227641e18ff112161054209855f0aaa055c19f881b12760ccc4dd433f882a104c4a389c30667074c9d191b8801f16bc2cd84150826003c1e191cb01760ccc2af855502ae0cfc4a381d30b76207442e850a867f206c3c8893b1baa3fc42dd82951376) (ReplayFast.packedGroup 6 0x1dd437d879b07aa02c4276479b99161cc43ec4775ab22297a38dc59b0926392c44888450f3256444f344938e36002c24946fba786037437d44938b3a392c44487df11222114b2f84928e37002c56446fb830e1ca4b3284c78a8e1afc21f84c68dcb2cf4591977d151d08ae269822a8cb71fa459e422b8456196a333c5450a82062c9b8465b8baa137e27284db81ee064a1c7cca718a25df456e423b830e17441c7422b89a6175427285d1047608ac845424b85ce30ba11dc4d30baa1394005823b0f2e422a11dd59118fa08ec0b18fb304961564c0e449397f65c0c55944879942314448c8adc88cf1fac8b3883b096d111e0259338845713d43cb872904550d3e1a7844708b627fa223d07508e63aca1a7d06320ce119c75843299fbe148c01982a18a8e476c81780690cb60d3c38d88c1100e4d5212ac36d1a91094e39487ce8477136c62b8cb5266232641c18a72842322b43df84928277124c24b86890879009e3ba882a8017009c1e4800b0b5e571c4a6813b02a215cc06681f48277253439485cf09ea150403f85af24ae571c1e4807b0292095203dc3c907f900562dd967a80271e6c59e400b804e0f240058013031604ea009c0270e52002c2a3801500f601d4009821123d21f442ea828909ce00cc12986a109a610dc1568fdf205e3ad483290190cb618d41504211804e1ca41e496e5002a04ee0c08535027607b20cbd1db04e60bca09dc18118fa05342b9899501ee1c3200ac7290b9e1f442a284fb0fad002e01387290b9e0f242ea8197002a134c26f813b001607b41fe8fb3019e51e42bc90650a8234bc03f809d1d69002e2e78e550f464194005807f26e25c748f6400b9d6a00cc144854120e615e43d6930f04a60c3442a800b242e1a844fd881082771ca401985cf0fa215142a38fdf04a613ec3d691e928f214d42b8902f20ca01d41a78eb5036611c452d4015804e1ca42e783c9244e00540f683fd019e15e42a0804f027620a20c9c2b11ee5013e39485cf0a82115401984d3211641940c98741009e415484382112031064e8328fb30dca420200ac5cf0e5208ec08f8015246601540c9843d23da1a242238071092d00562e787290476047c3a683c903b2199c03f819d0a6a0fac0c9832902ca121c00a895e8ccf124c248868f141108ee2a286fb0f59065e01387290b9e599411d87cf0362065c9b886668f9f20742a3423b804e0f2496681b103da009c39485cf0baa4b343e784e3032e06c41e481d9047637dc02a8829a8821d1a11dc729140659941f6874d06521a3c34484870476184c27c86b300a658da194c499008e26540b283a706521d1a3e7c1b10ccf1f3c2a0423b8932471c34487bb04760a0c333481dacca526c8d94811855a4062406c2e714a5128e34e80b70945202e13994710929064e1f5873507920764b9a93cd28a20a040cd81930055201626c8c9e90031a0c3a347ffafe647a41a447d9ae3e1bb430746fb8a8e1f4422386fb04a51f5e29a82528fa315e4a1647cf8af2094a3e5c39d2c711cde181873716ed1efe21e94710c761904af947bd87aa0f7c60141b1819a06c23ddc6830d1200b20d8c0cf03611ed601284fb29711ece1b689e68f330eac453457383161e6229ac0cd0a6912be2b984ae8f5f062c2a1807503891eb61e4857909f6094c1fe80cf02c90cf603a94ec801b235ca949167228e24e43af833d0db218aca8f800c804f175427180268f4b0ec448a47a1872e5cdc4ca479f85ce2c7a3cec18b2a211e6e2ac8b388f330604015477f819a0ada3b9c78516ad11761ee80ef08b91dae0c08141038d050eb9a81428eaf26541d34143829e050caa780cd0056062c0e347558f0a2a123a9d61f0ba20f94105819110060f94b9b83c901ea437400a825520191c8eb0f871994a6144453b41e9879216bc12981e907f91c3606680b90af6094a37ec36f129d1bee066821c815f1bbcac681870a8e280c961807b0af200ac05782528de716ec3d788e68cf346ec2704611803e004c0b245ff808e34922f9c59d1de914d6067802a8a17138c07480c71e465d347b9441780121932008c7d700210986079826105c24b4c20b410d8b521e1c6cf952881e709840798c3305ca2fba079cccf01e6105c1e0826105c253f427b40f381e6105c130850b07820b845788b4f021a53f4668410d8b76166c1f097bf25ae043407f97d081e7333c20b826105c2532c20b80f3082e0984285c2e1234503ce07996210a1614d45a785bb0bba221c8b39077186512de1d880b12b590a66b9e91cf053103b60bf814101d9105e20b8260804f1e5c013441798660b9c6554315876a0792130c4b704c2105c2f983150be607841f385cb22e65574a6880f70782035c2ff86111dfa039c619461196822d1c595954b161917ce3ca80f325220ef42d481e12e7e60641e085ff198617cc0f3812b228a13822f9c7e3101e30cc2f98bee882f098425b84170f2a330c6688c332c522fbc2f68ba2882f0f9caab8abb15c655741e084168acf0e3486e450b8b42169465e44b7896e2bc46198cc3018e5bd4b9e44b7896e142c1b5c36b1955142e25b826101e6159c2858bee8acf32ac2b388410f8e19e42d682530176052c941818309965d2c9d044b79b6e098625b83ef04c112de6678cab01e6184425b878b12c6159a25bc5d322fa1bcc1e884b68ddf)))) (q (q (ReplayFast.packedGroup 6 0x25c04883c105d60d24347832104e208b411781ab01ee48ac2e883e5132a0ca4251854480f30f0417583490d1e09d403c94f70641050e00a800b05d6050c1e085d529ee136c04880970c1e09748f886010c164a12307c00b10361b4c00a85d505d61a3c22a84d309c640bc7b99085208622f484044df8c024f6a26dc3c105d653dc347827523b61a3c1d0c4e3092d0e762c684a2871f18343484349880653dc1f282fe802b005400582998286206c14c42bda88a151a15bd055037a3ad214ccaa3173a0a645d5421f8dc61b9c3a3421b8ae6072a00ac00b05d6050c1e080150d16086c135821f2f6e0a86a5a82ba843f005410d86850e7e002c9bd85d50286166c17587831036087cb0f808d23ea0e3c2a38b1f02d60e8210fc4e7043d086e2ea800b09ce0bac0a1821b2c3e0a84ba696728543175400584e70739086e2ea800b09ce0bac0a183c10436100cb3983e52e99086e175821e802b002c9bd85d509ce050c2cd82eb0f06206c1e082a12c3e086c06e974d24c2369c26d9241232a0adc15e84df04ba2bbc35983490c260c2c9c083cd002a410c817908505962c7a26dc2eb2ce5086e00582eb0baa4dec27383c1073a100c821908129ee3dcc1cb84db04360ae226dd21b04ba4194602902e873b0bac3504321a3b64a542a342a189ce0bacbcc821f2e9a2054b39421f8d4248fc705972a84374ad431b93da83274dd44ba414382861e0c00587670baa134c27180f71006064a0a1c4d30642166c005881b04360f040a194f708060f941c78a53073a2c7a10dc5d509a6138c84585d509c6134c00583212e6a0ffc175821b019a087c26d421b80160f040f9900d0af215dc10d82a101ed086e140976b043601c42d8c0750a850a86005900d078207cc2bb90550416282475a81bd054113e62bc87d129f6150226fc2bd0c860ada261c0712e65128e2c586e9074d0c8619082fb8baa134c17d40b9805614d405c43a181d250aa1cec5bb0bba221c8b391b90fd230421c7c4d3071e166c379438f89822d5a140c2810e190d7626c8c2886530cfc373938086431d4c00542a18016587c40d8723147d0a0e17c8131064108463c28ca083cb11ec2378ee48203126c077920e81a71e2c069400b8202175427184d30016034c00587831a8a009a080c78b0015034e3c28cb0816b13d49eb4029877a00a2027d1cf2e79002e00585d502022014b3840299dd6236a013c0f71ee6004e07480eb162d002e2ea8797020220142cd800b18fa2cfc2dd85dd110e459c4738c188017004c39485cf020220140f283c50016175401484f50e0a02d44a6839d0a82138c07b84451b76013c18180272e39013e1e292d123de06748f68337004a08b406982f3247d00a639485cf0e9a040440281e509f20f1400585d50b62138c1088dbb00525c749e696a1050500a62ea84e31b7603dc39480330ec6148c01482a11fbd00a62e7874d071e121c968819d09f61ed402786030879004e2cd87290ec6040440281e50baa139c1d08c7d06ba37fc194816b002600a463b43a1820220140f285d514ce02d426f4283872e0e84141873712b24e12243d2d123f10d761ae8796816b02d43cb42118ba2076c9e192cd2cca01dc45684a30b621efc2c9853904222544248439d89ea150403f92e4871f382c038976a84970b9c5b741018496040217dc0f709c6064a125c1e504960de400580b52ff20bec1d7860f1a010bee2cd838f15f216e424385dc816b0de42e881db0e0a13d41e2874d05f6253439493c307da59942a08669016a437497f839d0f9619ca14ec3d5079e2cda125c24b0203130c2ce8101075e0a74208c4c7163d0a76261859d11fd092e261859d1c9622244488845075e07941bc824b2ff20fe417082e708222dba125c59d1c96224442288890fbe221c43185b709a60ebc39486fb2cca1afc1259749101a0fe414e83cf1495092e12583f9053a0f3c604460f911222443ef88452e060fe4276c2e71851130e005859b1c96121e4488845090d124e1738abe890f597c55f438f89b22b9214dc5b709361334261422b81de5a4a0f2c00b045613b40f2829b071e167472588871112459c3ef891928c62cec53487e92d5232845638c70871f2a3c07485b71a02221c8b3978703f60ccc56e429b83ca13d4276822b0016134c2db871b0b3a392c443888911ae218c3ef891928c629a496187092b461bec6389539090d0796276822b001607942db84d30536167472588871112459c43187df2efa1b9432d80e92d52329ca158c730b9e05ac249429b8b6e134c56b8a8f0b2e03a43f48e4b002a50ac56e888707b205ac2e7886309262b2a0f2c00b045613b42db84d30512175438d81d10b3a0ed472588871112218c3ef88cb30025df4a3181e5139629ac05e86fb071e0a6c3ae86ed0de21bdc189863318e61cc4307463387b6364441786c10d8e18ca38dc00b04562b6a276c22b189d131e1738d8a89271cd4263971c8457134c115800b092613b438d859d0202392c44488910fbe2114b81914928c61e640958a2d2c162cca38dc59b0b6e3bd42ee88891122232c422971f0f321bb4546873119fa2a1a276c4930e3616742db8e4b110e222444888630fbe2114b8194630f3213b427a95a314ba02c437d8955190d13b62ce8e4b11121f7c44888450f32518cbbe88cb110e218c2db83ab0baa) (q (ReplayFast.packedGroup 6 0x4f0a1bdc37b24e91d7e2dd83608eaf16ec48e82948e3b002c38e475385ce30ea39ac3ad07562f12399c3b12f061d72391c5550c2d1c762aa826086af3f8c0da905a860b20ec1828356898b0f4c262471b8f0a331a386ca472b52289a37acbf70f122f522adc78517ed13363578b1084b7156c5a4400b8016206c12d84cd0d571e1461d425b8016206c37a8cc7002a1bd400584d90d562d5c2e8825b17ed1aae50a8bf684b71aac12d46fb8b76347237bc1d10fca560a37ac78509991bc636590848b330f7c8ce44cd899a30a42cd84cd0016134c391881b198d133626686f10b3200545db459980161664ab1881b002a2fda374c0c9151119963658b56859b3f5458841a5877a0692165c665059a3e1c1658f8086eb0dd42a046ab81ba03922ccc5990e451aa655f86cb15f119ee2db82948ccb43d486882c91f3902e64ca80b887070dcc1c146558dd21bda321c3c90c850a0e1da82828c470f143e5422b87b608aa205c0d308150a761e9829c8c2f005413046078c8a2efa206c36d1f2d0c761d786aa86030f4c700422b82e635520d6c5ab172d05ee2378b7a82db0f441e98b1e8017134c00540c187a20f54615402786e21bea008c9b711b50036098980c8017002c3c58c1900161e2c00580d3004e002c3c185cf0e522cfc0808c9e8017009c291840d04560c742cd8011001a002c2dd83d30bba221c444889122ce232c42291b9138e03046ca8b670caa05b44bc8bfb0ebe5c7c35286a90cf505b62cd8b671b2a19542dd85dd110e459c8dc88891196148c92b816d130230943af971f0d2a1bd436c86652ff905b62cd8b671b2a19541e985bb0bba221c8b381fd02da224442289c72372222446581d30a460ec43af971f0d4a1aa436c871d11760c043118215105d03061e9859b0b7617744488845138e221c8b391b91112232c6158c1118020c0c36b971f17721bb4a298b7080172c6459085b90dae002c583400d94aa28a41ea85b91b2a5a4c2ee8887111222448b388cb108a07f4031800c8023166c00880c10b760f4c2ee8887111222448b387df119621140fe89c7035a2adc559870d0dae5c7c1818aa70dda514c54c40c18b362c645908a8b07aa16e436b871b18ea177458382e116261a2c444401194aa28a41e985bb149a23c450f859916ce1774b498887111222448b387df108a07f48a497cf12aa046c031817b0072030400841ad875e45240d695ac881b0c7420685bb07a608ac2cd85dd110e22244489167119621140fe816b14a651344e380f907621d7c3ae82e10d461bb43038c070ae22fea303c9c70dae181c2b88bfe8c0f1d5c5d792e316c908ae206831d0b3608aa206c027168a009c58f831d004e1032081c3d1020510361e88a31081a040c588440d8b3210348a587fd206110361e882e116060ec48a588891122232c422875f0eba271c35186ed25c62cba18ecc19004e327c2db85990bba221c8b39389167d009e01380d30e6a009e013840d063a181c615859b149a0f542dc85dd112221146b989db17f60de460346078b6e002c6cc88871122235c42294eb0e6e2f9218ec40d004e181c2cd8a4d0b6e1774448884513b6301c18e855b1849181e2068027001616dc2cd83b107a220b41718be2881b009c0058617081a1db42cc85b70c0e224442286d713b62ee45d783d516ce35cc1f481990e1251445d646178016009c399876d0b3216dc30388871122218c42286170dae1d4a3b6c6f114811cce0058733004d040e17186af02051d5e4e389db17f11a2e1e2868a8ea7276c5d7473387621ccc1e885990b6e181c416888711220b8c43188450c2e0fdc1b88bc88e670f441d885990b6e20b41718a468e1b276c55a440d87a216642db840d0c0e222c44887c7108a1ccc4e38737178a0b9c1bc870c8e6f0f4439b47338e66292239bc2e306ad1bee1d79778804f009c00580d30df5009e0138d448e6b1e0c6a2473381920b94ba7472387be34c230bc5d12e3a0c4435f86168a4f0ec4293461781ba185a38dc59b0f49009e26980268def30641728bd4804f1e0c00a8733004e1c8c38d86f705ca306237dc10b09821bea013c733004e03dc06e87830032166c35f8e4b110e218c30b8c9e8e6700543748723802a175417897428e375f8460d470d9492450c5e546fb97621bc460946f789822ec2378c5b70dad0a1625082848217306c5eb95631941009e00a810b0baa138c17884d3004e410c374c2e705d22eda085c5d502151b961db92be88e711cc63f431d83321cd418e468b91961a2a367d78515c11a86025843c8d17543436746858dce1d5a339c7332b41185e2db950281c73e2476a80fd1e71037e07180df0c2d196e2bc85770a85190e9438534872308b41c89194813b13d431b8633013918de02580470a3118ce03880752a0d136e9688e0b09b5183e07480eb1641083e01280172456083a28ac7851975136e657819c89471e1466643a1839a0d266fb84948653124414c8496802b005417d43218f0a2eaa184c72d1c6d0a6602597ec839303ac3b6401580160f9400a91d8835751642a041a5876e2b2200ac00b002a0a620a1c1a51d3606ec7574079ac5e06f40dd8e9c802b005400585d500f20bac347809904ee08bc13a96270742476cb428731031a33f418481c90e0e145427191c680f3002c17580150782050ca7b800b00f2) (ReplayFast.packedGroup 6 0x58840e18c08827b2c7c2c38c3b176e0d741de81e10b761aac2cd85dd110e222409e87df1196303c96b95ef05220d2a30ac4d32b09161e3558abf1876053c1ae85bb0b36177444391671bc10b2615182c480bb15c4bad86150cd6161c02e42c590b60b1430b854d185e0554382892916dd0b160148b1f183219541ae80f883c72b04b568ab48387462c2be814f03b20efc1f183031b860a9c9f040a983fe018e03180a903c504f64448887077e0f8c18189530d862b02094c65505e237ca027c12912b900a6162804f05922ffc60c83e52c3e55241308783027a070c01488250b3616d41ae88550bb900a655f83e522be0bbc37a813d2a921e0cb0f8261077e134c2ce85b52b0a17745dc8bb3111200a44a994d3175d1ade1e087a48593013c42d425f97863f5462f404f90ce013c162825f0f065e8c627425f90ce097c02782c50592313c1e096c3259a05fc1f685d32e6e4f0c3a681db0eda22b41d386850d6d21a63c8973e8f43174c1f6874d0243076c37783c901da45f4b9b96610f421a140f683a72cca4ccc09042c9809e0b22433c04f0d720a4c2ea84d31a15097e02782c510ce29642ea855504be206c6274867809e0b243c2c78518dd14c6a1c93aa8047008c9e49664809f013c09e8867058a013c29883c510de07c40aa8c7d04c216d42ea8705125231542698adb0b3a21a42ee486f98fa08441304869a43e2222433c04f027a14c402782c50ba60fb4b658adb12862f52298c04f058a0a8c39144c18a9a3332108c54d1949013e162804f042214c4433979909822eaa433c4c112862fda260c3e52a921e0c2604531858a32c406984c0842308440e18af903860f94aa487830a625e642888a9c8a63070c1f295490f06587c130915f05de14c437ad71304ce45fa298c54d2a122aaa0e1d18b029e553c0e185772e420392108c53115b6070c10888390de914c62988add10ce00544128ad91596534c46f87ab27822b52433d509155114c60a7962b0aee0f1c0f8853104c2070cb658395290e15342a9914519291c8e38e8a6e809f013c3918783172a013c06987238e3a2a14513800b29b60984288854d14e9013e027875512861c8c2ad404f8e3a16742608e4b009e29e2430c71d0ea921762a68a7a8cef18ac33b485b8e3a294a42ac88710a3235c3e4cc3b29a6303a103c3c5040d1c961718ab08d6b01149534613915a4a5a27ec0eb0f9112ee05b859309fa183430987210d690b1616284bb17fe1e2c39288250386005430b8851144a2afc60783cf10aa0b845b796eb0aa61a3c611485582f230a2428c3c507de175455f8c3b0f2e303c10394d3005230ba412c3c503b60fa41818d19263a4e041014725976e1e2cb448c28870b1c941c242078e0a5dfca80874b0e8a0c1ca8e41c3829e553cb1580cf019a15dc10382092ee6070a229c4d3118d056e382815b12510b262608c6e858b0b142ea871d14b2294c1bc880d07a2097c70688c6858b0b1425d8a52858b1e2c2cd82c513ce303c8aa872317910b163c5859b11fe276a0fcc1d302de114c0fc82c9058a2092420ca6315061c5453e428d83a60f64b2087eb0fbe1f0414692d685b716a416d4837839a564c3a541e5a5fe18048d840c3906e0794061483788d211d423b8ee6881b05bc20648359f4206cc74d48339de2118c776483180fe067a416d33323921c1a415c1a3257119362de864c90534184019876520b510562e38414903b13d46b0481181ba527211dc23b2b191ab624d86ac90130f5444943eb87d62d5211bc3032e89085e11b93ff0399085610a8217105d1ff62e484788e330edc1de8a208e1b126c35688c88da3173496683ed139a26b486446ad8b7a55c2093c9cd024d19360e894c509d620ca31ec5cd29a1146e51a8a36881316ac28d43658b7a1872122c3bd19dd0666b7c952e827f0c440cc9794824b4114237903e818744942388ef0817f2a0453b80bf024a1ae452386af0192030c518813f0b5a0f0cb458d10827f035c79380c9018e2872092ca77024a088caab8a31150a1ab45294125827e1e0c1e08a27018e049451883e52c46037420482e1058e15d2092ca272e7a1f748b38124827f04fc11195570ff904fe513973d0fba459c0928a3107ca294c09f8511150904fe1e08793080d04969c48a528237031c06e85748187088c12240bf8e32046c5408a6f0f0602fc51889cd024e29dc51381d1272e1c843938d4514fe036c1f681db0b961d34368820b2e6e5304301979114f604942de84eb18961f9c386977d16ee296205fc9cd14ca29dc2d285cb101a294c07381d3079e241c53b92b109365a8c2e281011ade1fac3f7813f0e52030c05f88090f56002453f897b09e6193219bc63d066d046e1b28a808153046c05443658e3229bc1b28a76824f1e3c06d89ad0b5a049a1b2d689148e172c4088a3107da294c1598365144d2046529880d2d5d0d961b292da849f1ca41274719950a204438c401181ba126ca7586cb0022539240ac16b08552046542878714dd1ff65188a851c3a294a093c5d307da1d3409347e58f16327a335c791247a1a7c33547d9afb25d740cf47cf826204cc62d47cba9d630a23dfd4eb18251ed634a861e8f5b0dcc1d583f28f4b0bac9f247a38f0a2be23cdc17302e22cc23c4c7050e951dd61e889c68cd757f4368866b14011db62e983ed2d7e))) (q (ReplayFast.packedGroup 6 0x2cbcbc58a9487eb0be44f3434b87ea0d2c5ea43f587ea0d2c085875f167d0fd664f834b9a6e0d2c1e3439d82a213d41ce931e86970d2c17483f48697042c412834a881f0f3cc0343f589a603e21efc3e107ba306a1e5d13d224a12b47a243c782162c421c5c2f9071659021d6c36d0df50d662998abe869719ec5a2412982ce0774289410b8252042c2ea84e309a61e44845410b82520fb42e9810b0ada134c06b81290baa138c17886551e6e4f0c06e834b241235045f1412986b204a4b0f8260873b05442d792c10a321c0498c43598b6a042c2ea83592c4205443cb839d09c60eb41e38be2875b0eb41e3c4d921150eb664f83d505d2231c827937b228a0bd21cecbf706c2331a1acc4d30baa138c2da805d0b361ae41a585dd20aa420c44480b105250d2e57296d515610cae336934a85c70264347827323b61252094c5d5025108ee805852b2265055627a823a827b0eac0aa410b827a042c63e82e32d8609842da84b309a60cac36b8be886572f746408c9b05d23532171c10b18fa053a143d2550dd5042e08582e3050e2eccb6a8c2485c72fac660956318610a1e288950917b9042e085854d04c204f4ac6958b071a5a2c2bc95912c3e1ef401485b925861c2436f876882170a1c0a7961f02150a1e02e87350a9a0984ac583cd00525f7c68483f884a71b7ca69413d827a017414385b504a60982143c13d050e00a419582e3179e2aac3c8859d20c202c44448dc6865704f402e832b04a7094c9e1432b80520eac14382610b6a0b545558bb30b3a0bde1e882e714250b8e14382d5ab0e2baa143c14f027a4f0c02e8253830e587c1f687290032094c1e592c3050e20b41ce8cfd28690b3602e8bc2829f1534130413d829e04f4ac38be8846f0be41eb86f684230f441ea8ac083c70a1c999830b07960e9a0e1d4d322b21e620a7caeb027b00a4bc5813d2c3e053c2a68aba827b153409e8ad915762bcc2078aac82ab0db4404415391ae041a09ed5910279053e5758af929d6236c465952b005104f656d80292ff22be408388e3108a04f43928abe827b0eac3d983f4820f53ac55f41038d5e2b92031c15308fd01762cd805d061a0a94014854d16920c34081813d00c609ec02e802905c65c4c11081c3020e1cdc166883c820f041c59d410385460efc186813d00c609ec02e802905c6040cb10977f152a0bdc1dd8b5707be1bda081c30d054a153402e80291691018e02e830d00522c4202ec10300c60c3402e82a50a46053c18682a5027a16d410883ad1bbd040e031830d054a0174291813d0206053e94d885a820703443d24063861a0b8c02e814f054a148c01481cd00c60cac2974063829e0f1c6e193e104ce08da02ec30d054a15342a9806300ba16d409e82e3060a040c0aa8949228a0344569410386962b5a031c2a300ba0c3409e82a50b6a0d6403181e305aa040c57341e3861a078c09e4063861a0a942a6813d05c606a41de89ed00c60c3409e8e1d1941018e39b919700c50d6602e830d054a0d642a683bf061a0b8c181977f027a0a941828aea86b30c34152854d077e0174171813d06b25dfc17b827b07ba074c1dd87c10fd65b4a1acc3050d850176186813d07ba0b8c15285b50a461aec1ac85710e5605ac0fe85530fd6232c02e880f12722d8c5ed86ed19f9203e3d28bcd1ab225221acc6bb061a0a941ac85530a9a0c3417185d50f2e2fa438289492df62f6a128c25112a50d66181830d05c60a9429183bf2efe1534407835915551aee35d830d027a0a942da82a306962f5235dc30d054a2fdcb568bc8860b1aecb6942159192234c8b391530429018e2cd83d30b760c140318d02842b07f4031d16703a607fc10a806290b716ec2698d9904c2221c8b396410dd52156be18dfe904b2224166c8cb059a2d12407cbeb0a9a2fc23d2cbcf0a9a2f423abc09903951d563f48af884ff0a741fc40df81be09fa374c6e915222c2a39cc715111d1bee0bb83008657553cbec975d034d0b0619582c08d872bb4b568acc8cdf474412b866f0a8d02b693080ac89ef1c7427b468d861a0b8a343c6870d1a00b22c3c07f00450b8e17186c30eaa0a8c2c346f58c0a180439c46c3805205a415282e3146216d447391670b36221c2f9ce0d0bb901761df874d00b90b8e2aa82a485ab0f44171873705aa5bb22c3c2a500521c7427b8a6f0b0e28c42f98a268cd71a3c13b4587a9b6217227bc78b14dd12d6b208a6485930d0c4f342a58c2e05a401482c9096a2d3c1ee81d3077e161c33584f717de09ec4f68af1029e553c05d82a48cd71c7453f4587896a330a27bc7832a920f9c27b42a59faa0eec35782a4896b0b2425a81690b0e19ac00a881b142a156a335c1690b0e1d5c25a4587859200a42c3881b0ee5161e25a81690052161a25ac2c9096a206c38d44b5859212d40b4881b1c3a331a299ce1d15f112d60148b44854b2324468882f101e0bdc25a82a4859305a401482c90a661e0c1ae80d30fca188435f86fa86bb1e2c59f42c984c200a40b482c906ba2d142c3c0152ac62c421aec5bb06970f4417380ef03fe459c41d903085932cfc64f8015142a2f52162d7c90e8d078e70e8adc83872cfc1718b1082d32ffc09ec85b00520b141648b1f18761aac09e83bf0c2e070c0b486ab2d5a303a0e1c6172d5a0efc2a681c303c62ae4181977e8387) (q (ReplayFast.packedGroup 6 0x1674018810b0c2e16d400a84d30bba22242a487df05ce056a0fdc0310216185c2cd83ab0b6a005417b8abe81f3017400a80310216185c2da80f88243005451340d382ea00c42cd81210c2e3bd4069412182ea16d42cd8031042604840a78b448243005454a40f98b3600c456d814f193d005614a8015024203e40fd8031148e5a2453b40f9802a04840fd8617052a166c2da83ab00624ac42ee8891108a131c52940eda3d6042a00ac20703f600c400a80ed01a60dcc07c896307f503e61748b1081db00c408581fb0b76089c0768e0d01f1089e1d58373121a0c041998260802b07ec1d58031002a09842da84d30b361774448884504261042103c207002a07ec109825b01a5084e2cd8d68840f09842da81fb0062134c2cd85dd110e459c2a696a3169107ee0ba812100ba1c8a090c3ed0ba60c343a680310242042a0bac05d0b3600c459f8c19100a1bca0adcabf2e0630a209bc2e917d103b61748a46801700c400580150215017614a950f01da12cc0ad80ed005200c4085805d0e32291c51381d104f6563c3ee94cd0f221dbc53240ed8f22206c2db803102160174069815b03f609ec09b83bb14fe550c0768a58826f00c4085805d14b200c40858a2701a6056c0fd81370d7e05d20fdc0310216291a0bad3890bfa206209bc15b10361dec91e8709026d056e018810b14a504de018810b144e0ed406985b714fe12d407687eb070e09ec05889a5148503b61ee838b0c29034e018810b146100c607680d3006200a41ae40ed89a61e2c07680d30fca04dc06980310baa05a41528a150ada1534652815b18a904de06987e503ee1754285852481db034c018866681a7034c3c180ed026e2e543b9413781a604dc076868d0f06005410385890c2d04de076855b01da00c40b48a150e3503b615180d381a600c420b40d380621e14069976316f9034e06980310f0a206c1308d4b15920c140b440d3978600c601880ed01a5047609b8aea81db03b4018886081db00c43c180ed2c4254f4052876709460f343b986ab11ce039c3f788170ab2145408e855b0bda0c8208ec2e1051209ec17782d7228a5bec12095931c5503b601887830f461aac076973f0782250c2ad40ed80621dcc2dd86ab20ee1fac3ef89190e35029e9048ae5018a2f8a01dd209193d00c601884f7061a1d3401d80a70ba61e0c9cb83ed0ede04740ed83c92e6e1bbc0768684823b00c429283b70f1600c460c8783014e036c35f803b0c2e16d4075861d0fc9029e018803b0c2e0d743c58c1905361f9201dc78300761dbc0188de905f2036c35f856d07660bc432a878b18320f5c13d93c31b4a204201dc03106ba00ec6f480310ada1e0c32a80a704c2188435f8570814f0f6417c81d3006259040ba87eb2b3e306201dc0310f0648f435f835d0ada19542b84031807600c430b97630aaa28f2018c03b0f0600c43b784b3103609840fd85970aaa289c1938a4680771e0c01893970e121dbc06d85d310360f9c18685d510d20984c0c83c1259a4f0cb9b8a2503ca05ac2c39299115a03d4b3380a70d26180c11f8e2b09ca4dec8179083203241548398f23042618bc1138317007601b432e87f50c7e186c187831909e6047436e41fb9792279c4a18c0e8063352c01840bd822a3a940fd4031846e185cbb180310b72165a018c237078253f4bb18aa32ec62c0cbb186170562134c0d482e10aea2dbc05e83b50b3a074417085b51a36239c1ee87eb0aa61f7cc00812f109600c2146d14f062908de40d82610b360edc353828d166a2a545888237163d0a361db859b05620fd455f8bb709a6303c46182f905190fd61db83dd07ea2ac41268be287eb239c3f583dd03a60c141fa959e8d4f206c13080f705621cac3c1923d103617545d2865f0d4e46ec272937b08963e7c2948f988d4f0bbc5c296c5192d1816038819e8717074c1c54327876a0744ac7827b299a1f7211bc27b046d0a6e0e993890fde1fcc3d5829a847b0f240ec82ad054e08f40f68605064d19ee1a08b868ccf1e2c6274615966a29944f383dd02e200322dccaa30b3a28f46908b028b2f155452945898a9a128a14dc5b501de0a6a2b8c78b103230622b6c78b17a914963c58ada8537312c292829a8a6715dc0f9452f907a25521f5c5d307d5144e3468029145513e63328b1e89b31a2c3f5438f83260e3c383447f8f7a306c1eb8c7888bb1b2c60c441780522cba207c7bf19410f7e39486670c410d661ac8a94878f171467643618756103a153c007054d0d2e1e983de85ab05a45fe42cd83521a32152c30d05490a560d4871c806300c420b426f8f0e1a9a0a9c57709f1053e26c85892e79042e08581530696053cb108b110b7609bc14a88890fbe5cf4558426f97c6054e13781530b7618520a9c34b029e588435c81530f22376c5724153859a0d2c0a7962105aa3f540a988c885ab0d2c0a7962115c90b360a7834b2c422be2087c10f203109be1a5814f2c42042c54a89ed1689062612481890055037e8b381d307c257c406f882e829f053c5f4814f04de0b341a58d4b17c62fdc22e8bb6859b053c166978b156109be1e3814f8216053c1a582d51a9609bc1b08cbe85ab0b540a7c47f0b760d2c0a785971a960d843f48cc688ff0d2c0a7810b1a962d5ca848b1e829f0d2c0a7958708fe165c3aa414f9036053a23fc05d0216) (ReplayFast.packedGroup 6 0x4f60b483d30016052a049c00b0dda024c16c878302d204f43ad414b827a5a8c8b3883b14362f04a958be6824b002cb3e40af80162e2a050c01504c200743fe800b01260054130801d02965e143b586b1079207643c1814d07fe08f409280a1015e472c2bc857703c6062c2d881ca83c7265434283a7057e150437196010e8d02be3b581d9019a0aa437380ae824b0054130801d0ed61ac4b0f8125068d0536005801d002a09840a586cf0ed6206c35883c912420e5c0f184e7029a033429a85730ee21b4c05781cb0e7e01d4119841d1841078e3b586b1068e078c06695152819052e00a8261003a1dac0a541e38d620f243b58921068e0e5c3bf414daa2e50320a5c6b12c3e1e74015812581ee0a0202bd03d204e3f5c822812500ae412a057c57300560d1c2a381cb0892113a00ec01504c202bc39486ef017216b4962814b003a007c1a384e08173002c27740af802a098405780f7002a098437783c9050215cc2a385830fa20ff405c80750dde005413082810435050600591a0817305340a080b883230b9c47c41898016024a0bac00b17e505a60058b0f2daa2d0a09ed6fd1191005609e956b002a2ffc09e956b002a05d411183c32aba0f8c0b48b2f030723b46214175827a16b4ab5801502d2060cae881750f0654245e1418382d204f4ab580150312060c0c88b230bee2c9a0c8cd1311da30f20c4c169027a55ac00a81890f0e344ca848b08831355ac5dd8839188d060e0b4813d2ad600540a591570dde47ac066801f0312060c594854f1649060e6898c490a9e31120b4c13d1b6e55ac00a8c6e827b002c00a976c8063002c635402f801600ba00ac031002a53d411185ad02d2060cae88db702ea1e0c32a819102a23054618813d1811060e0b480150b5a00c4a7a95d11b6e1e0ca958851119105a600a85ad0062088ca7a852302d2060c0f181fb2ba21e0c32a819102a2333409e8c8883f7078c0c18031002a16b411194f52ba21e0c32a828683c700c400a822303c606440a88ca483c700542d680312ba21e0c0c1852302d2088ca9588c911ae2f54ab1840e83930e34b4541918b5a1734936856707f9060e0188175002b002c0c18015182e064460681c918721e1c09e94d305d2236c5da88cb23d654ac61641c98016060c00a8c17061a00c49e187a1176a072461686132aed072600582e90df216846138b1d2a6e0e243864191801600c400a96c309dd00560058183006258841f28c2d1a9630e400a8c0d2a7a1e0c1294015802a00c20c2c2e504f607220c1c00b0062060c1f784ef00160f44b6192cd278605ac06e809305ce1bac3c1925506c220ec409882311061c24b3286bf255633248f58bf28307002c01881e1030613bc04996210f0600544f380d329a6236c465952b01d9060e0058d4b195905d69c5814b22ae0334270801f03060ea20b4d2cd02fe0fb49e1874d0b5a17340ec90dd2cea55dc25d414f80162e9a078c455011500c60788031029e03e458f8db702b647ac58895631689053e078803101f236dc0ad814f163d056e3c38b56829f00c417380f101f236dc1f7814f06c2056c17880f70cca1b4c32c415b82962c0c8ba8b34829f20f4465952b169103e60058b5281e30edc01880f901e236dc0a787871875053e1db803101f203c41e985c1075a5b641f7865516de1bac8ba814a81e30f4c2e083ef01ce0b9c07880bb22ae5bba07cc10b006217041db80f881e3039c6ef82e71ade1e0c163403180622c7c018814f03a6170407883c32c42555c61d8c2f09d61e547f882b10dd6551c0bb87152d021fac3f68de70f5212f429b40f1983200c60a7803101e258840ad8b1116920b9413d86f9163a2d120add2d305d62c0a078cb3f0063053c0e980e707ba00c41e195570f2a3fc407886eb05f25a043f5959f11da2fda078c3c31fe253540a0812b2956555cb1083dd01ce17040e98289019a53fc22a8249039605ac10087eb0dd603c44768ccc81e30be4465886b103e0edc27586f90b42379c2fa850906461294695403181ce053c6db80f10caa0bc40ad957717aa1ae40188c9e82b719545ea8ca504f61be458e8c9e81e347ac6588ca5193e1684078414f80162d4c0058c370016053cb108cac829f0174076800b1a960f7407385c101261e0ca9588c922ce235c100852d2a52334a090c2e707a259dcb69410b801630da07cc00b01261e0c6ef40ed80163322069c00b19a501760058cac80631abcb648f8a8053191c1394015830a45f42bb91cb0a62072a005c295001600a400a8a52805300c430b810a8017034c00584d30b6a0bec01480310baa138c02e9055110e222446b80b1020d034e00a80ed01a6294a076c0152f9600c42da84d30bba221c2ea84e31b7230bc3568c28802b0054369800b0baa138c26986f080170a540768031002a002c13085b50b3603e40a78cc681db048406980ec8243005400584c104c103e600a8af881db005454240d3806203b2068c3ab098d017601884d31b31005600a802900ba0b340688b2e80bb00540b4805d07a200a401880d10a26042c30b879f08a5034602e801501a205a202ec015005205d200ac29502b603e406983ed03b60054186805d0e9a00c496693c3024220342a481fb04c2185c00c95910322078a0fdc0310b3a16d42f9412181f204820adc0f900ba29ba07cc0f903f6))))) (q (q (q (ReplayFast.packedGroup 6 0x68a0d2c22307ca098400a818303d255f4b3a85d301a5068ea848248819f2b4416a94db0aa20b1a00dc18304c200541f283c30036068c06785330415006e1308015030607a4abe8223078606c408f801b034a14ca0d8c1b12019089e11b8511048907a611183e504160f0c9d585772d16472c91581a48307088c07285db029d039611180e50d720b640c1908281cb088c271401b87ca039400d820a836303341f2841b275906961f285352e6e174c0c184e30da60ccc8424183899e07f20a8c48d009610ea088c1bb064d036e90c8300815311bc8e18846806314ac83a400f8062060c59780db0c7a313c0888c430062036c2d580a918d2003c52c8183165e1734a6095350f0631bca69915913b504465ff803101b6060c59785cd29a2313c1d894c10f0627340a88c6e81b702a46348c65001e154452c40a9806202a41aa84ff001e296406d8ac9034a058c09981b1189e00c40c18b2f2c460374054800f14b23eb40de8c5f014a0b8408841b181b62b240c18b2f2b22310c0078a5900620f3c1b8892f0f0e26b463740db846602a6018878f001e29640188183165e17340548ac90b5a088c06d8c650a7a07a462b809d05e219540448eac81b700c40c18b2f01522b241118c4f001e2964ac88c430b5a1e0c27f89db107a232c12f83c922ae0ff40d880cd0c221472054cc6f0f06060c59780312b22310c1ed8253001e29640188371004e24bc113883c801f060c597803106c2069406d87830152313c0078c6918fa31bc5ff815193ea131a007c03103062cbc1b08ac901b61e0c0078c6529ea310c3c78c6f29a62e4446d40a98152036e0078c6503062cbc0a88c4f2c3e31a427580312c460f941b08ac903a216842f584cb18be031c12080db18de16fcaae83c105260b3a120c0dd0d7e16f424d94932f4105460188183165e0d84564815118d231f46378bff0f0e09020a8c03103062cbc1b08ac903a2003c63285a118be5c0c0a887dc86c3088c103400f83062cbc018800f2b310d762e081710bdd0d56a9f8c648307060c627809315920d543f587df2e06317a1aac1832d46313a1a3c7870295002e00588408667002cbcf40bf801602fa16cc00b05b10c9e00588488643002c21443198016475218bc00b14890c560058a50861f002c50643058016158a180c00b0ac90bee005856885ef002c3c642e980161582172c00b0ad50b5e0058c0c859b002c64842c7801630b2154c00b19950a960058bc08537002c636429580162a0a143c00b15010a060058bc684b7002c5f0424980162f9a122c00b16d908f60058ba8846f002c5cd41fd801633120c5c00b191d060e0058c6b030631bc0498ac903fa2f0c6c282e117fe039c0058c6b18be031c2ba84cb031507f60498ac90b52560c3f1885f2cba317a0c1c3e101262b24b3587eb0fbe5cf462f4093801608dc63585ad299207f46378c690126060c3c38c4e830707f46378c69046e0f0c0c14093846e07f463796ad1886024caa18c4e846f02a4627809383fa024a119c00b19ea31aa10ac37102de0f4c17380e70abd07f60058c6b2aae313c2e581fd14b216b43c794c12992317c6328cf118d107f60fe801518d107f60058c6b0b9211e411941839fe2060c5ff414b87c2171c22688db0fd654a40fe87091029024e6378d1317fd003e00584ff03521e0c63589a7001e2cbc04982610b82005456480a9189e0f4c1d7878f029631bc2d4810d042a367c388870b23021ed4aa940a980161e5463540938016003c5978c6b0b5613fc0d48783134e172427a8093189e1e4cb108c6f159206942d485c707c20914afa87eb0fba02a40fe4093801613d463585c9001e2cbc2d584ff03521e0c1f783d301262b241d7878f18de16a42e38236801f1e0c124961f001e313c11e8ac88493002c6358261002a2b2412482538f2a313a124c783047909061598c5e847b317c1598bfe846f0854afa87dd133108ce005820718d5089e2268c6484371e1c652421387aa1e1c70342078b5a462c05741118b4e031c088402d8e9e1d440164191aace1cca080c0370d1e1e3c0809819171904060c88b1f0322040401b8c190fb6206c35f8261185203a42e097112d01064601b868f16062e745c684cf09361f6c35f83c682031a3c01b89cd0f1e31dc4f38c850fb60ef435f98190bf22cd2064c101152e032454e4101818a031c5b04037939a1e3c2e5868f08aa2e745c38b6f2566132c247848901d600dc5c189ad01b62a8c13086bf075e0d9201bc00b16de03ac12583ef05e603dc5818f831d2a040401b87090e7a0d548bb819084030e34a0541fb80ea11420f8c00b1d5e3f640e581b3017d078e34784e0839316b4b15418b8f2617aa0b4c00b15e905463568c64829b5ad4bac414b875e2cbc2d482152bdd04f63c38af8826f4c4c24297f2815f005413080af0b9216b42f387830142024c64f96d517a902be0058093014200541308bd3189a327409b8ca302a20e748a280ae826f1abca5d85f4824b005409b82608127005413080930b5a02840928137ab1a0724ac541258142005413080930b9216b42f38783258a36dc270813d024a04da09ec0a1002a09840ec96e703e255dc6b6843307260ddc303413796225a245a2412587620f4c1be96c707f204dc5fb86191785024e050801504c202e463e81890f06049409e80932dcd) (ReplayFast.packedGroup 6 0x4a44969955d139a055c26582e10782331c572823717c61ae406b83e10b5200e40c280c51e4e0a7c10b828f1e2d04e666181f9168a002c57285a9076a07441f282f903fa4b4c31e955d197e0f0409c86f917c603140f387dd0fc21f9c41088d5064648b41478b9d299a06120fcc1fd25224b4c26582e1002a2b945ce82370309064600781fd0322037ea7a80df16890646642836d007104be0318c8481bf07f44e680ab998e024e6898c2880c707f40c687312fe61f4498992c5090a1ffa01cc1fd0072018c0d28ae480c707f401c92d305c24a44265879500c6024c31e953f168a330c11b8c28812707f43ca800f076e32fc09c977d0df23eb43f087e70022208446a8c85064a17d47f882210d460f0438f970b17c500e6031800f03fa327c01c89cd1b6e321457281f904aa32fa01cc063007202bc5724039993e331c3c38063001e0f541db83f7107a232ca958cbf1076459c4f781fd03a216a410989e1063a1984049844d007204bc1898c8519861f04a7a85bf01560a4434b8b4520ee037a031c063030707f4ab58ae522e64b4c3ca9291198e0b845ca84cb168a30a42e381832331018e0fe956b15ca327c11e8cc70f0e25540c88227197e07e464294f500c62d1211ecc9f03fa55ac57285a9077a273464283cf03f232fc27683f3107a1f7c465965325ae04ac282850301761d8406286a317c658eca38822d05e6434a0c8c5a907aa1e1c4aa831d107a1bb44658190844f07f43c1878f172214bc6634223a992330a0fccc9f15ca024c1b6800f10aa2e72049c1f903fa0f3c1d78dff0e0a37ec661809310760fdc3c196fb173907e600782f903f2088c5a2409391ae459c0fe9641168a1734acc80930f06534c663422383fa16aca9a8cc71ac60d1c66141f9879e07f42e6959901261e0c66396590f32534c41e844d198506460c8874a823b0474007419987aa06620abc3c302ad059627a84fb02c904660fc840c81171c14ad2401185f204e41da977d0fc220841918283067621b43f1885f0f8e168c27f81e1061a00440638223017e4b4c94882e109960a3408c80dd00b6020c01a96230116072c0e687b72a16047c90281a70a460bea008c2f92d9a5df43f08821050638443ee91670b46089c96982e1173a17b40c2801107ae031413d829e844f02fc0c48b9d193e587c40d80a5168a331c8cc81848447168c26b8421018e12bc28441f7af160fbc12a87871ad6324a0a5c5a918e9024e3c794c080c70c0c41d8251107900460ba80931622173403189cd29ea0fa45fb8a4702962f541ea81f70f0e167c558820d176e00445f141f782ea53d4523814b17aa003c1b982f10caa40f20a5c1750f2a002c5ca8223001d018e5e4809316222fbc0ba80631562002c5c18bd50f061e3c5fb83b10386534c00788e32ad621145678a4680c705d40498b1100c62f54b1187950bd603742658be3018e556c2ba40639792024c5888bef02ea07dc3ee88d700c61e0c3c794d317ed018e5e481750b9a53045f48255001e089c5238b6302961734a6096fb00c61a3c04c8703087a20dc17141f7ae7a2f8a0a5c54f17b5024e0a5809303ee2edc32a974082970bc4049c09315622fbc0ba814b148e4a4496984cb05c22edc11bc5c12da6060e68d87eb01061f7c5c781cc8297052c1ee8bb6829705d4049814b001e2fbc0b881a915621e542e081f7301a0d740958be907021c140d083350e96127c0c1409397de17040ba823d17aa1e541e19557046e3fc45fb8a471792154438a8be90826536c049423d97de05d400a8a47047a1e3c5fb8d13176d08f60ba823d17ee27345e48215176d08f611383d327ba459c41d878713b62434375929b012508de00a8bee846b13d42e485ab0f1e1ca41279579129a2e6433483991ac2567410c414b956204c41118175162208d42d5953517ee0f842e3814b17de05c4c06414b8b5654d45fb953f0f06052a11acab102ea088c5888131061a06a40b18be92efa15442ae87dd0fc22fbc5ed9167104208d45e482f906de25f211ac9cd0e622fdcbac816b264620d4119c7d1090a4b12111c175156208d411985ab044508ce1198ab0846b173455894d10467089c130959117d22f2437c82f906de5b32113c55117d1088ea9a8bf719f62f520f6c795172907a63c880d283cb1cfcb0141b1830a042a0d2c0150ffa09820d1cf0d03763d0207eceb91e4e03f47bb418585d60b840c28bb70346588c00580dd157e16a446184cf1851068e3ed8c3b163e0ac4bc387eb0fbe58f455f94ab017612fc2ec4185834630ec66e975b181e0bac0d281a3187607941f38bb7157e031466e963d0fba459cb548b1f21ba061479341a5aaae1b4a0d1c7630da506161758bb70d5e30a20c1c183037a06ec74c41839d4606e47d2410597ee1abc6634103899a2d12072c1031561033e0b881731669006e1cf8007065d002e005881b044603940c4878307ca002c2e8801b2c3e02fc11a9591059a0aa437e829b218608f200dc01b0446042a00dc00b100603741f285d1041608d4b0f82230786170c36588ad21ba07b494e8403080e0b843c181050a22096c861822680170f941118261002a060c00d81e92afa59d42e980cf062a0a540058185062d033e0d282610306088c3b387830346033c16b41a38ece1e0c0d2801b03060984111950905022b442a882a529b6)) (q (ReplayFast.packedGroup 6 0x1fac3f68827076e0d443e082d1021500660c482270f220016085802f00ba0eac09f818b006e0a1c1b7801901f20014069840b066619fa00cc02f075604fc0c583cf006e0a1c1b782f90231001602e82e700ba02bc00283ed03b61d34017818901d6083c3c180d11076204c00c813f03160f3c017830d006e0a1c35f933305ba0c2c13c83a7079202e2002c289005e0eac09f818b079e00dc143836f05f20c3c079817303121e0c068837f12fe20f441f88430e1e1c5c40f808705b615440b480ed079216bc00685a505a60a2c31586a5000a1e9c062812b025a04d40fa8243017609f424e80e103ad031618f8e23037d02e616d8168815f003402e813f031600bc01b828702ea0dbc1118526805f00bc0074037817206243c8802f03121e0c09f818b00ba0f3c00780af06da05a46fa80368173042c06980ef01e600540a7813f031606243c194d311b605a40e880b9018a04fc0c591192eae0f040a0414f83121e0c09f818b2d5a03e2062c1890f0603bc079801502d216a41de813f0316034ca6988db11961d7437680b907fe1004062817523be053a062c7df03a20f6c13d80c50b321f040f39631001d03be085821701ba563407780f8842f034c19980b92c3e03e40c4878329e10506007859902e904fe017800f044604fc07c814100ba085c057816908ce5a8a10bc13f01f2050402e83d3044600bc00784c9050d050609f80f903121e440698223042d04fe1138aaf00ba089c1f586bf0282042c017800f044608ac14387751076204c113872b027e098443185bd1a7a00da115d6c3044f042c113816901a6088c017800f0da60ccca75905b0162236a113c00b0171088e3c18188844306cc7ec42179c3a042a10ad0d50a563fca109c49b0a1907f60fb80be83f353040b141f782c6050a0f8c00d0d5e2d8a0f0cf1303663a2a098c65726ad00860108fa3036a3f1a08ec00f026204720d6c1bb20a5064642985e68153140c05441859936031c56b41839ffe06cc76d4127824e1b4a0bbc3c5060e1bfc1984139a9522c0a099c13308ee11d422f8eee826720cc23d8465226104be4ab8b6e821304240064127a392040499e412188ba32c206fc579283d02ae1c697048127441c88b84a91e81022e0f881b5037a3a7a031c835037206bc74f40398af64e9a008c7d1258900360fe8037193e018c663800d077e00446618039168a1e547f88c8511da30a201cc00d006e327c0f681fc8023003401b8c9f03fa00440f68b448023018c6638011190a0f6c0fe85c9001a00dc64f8039017e171c0b787950db62b942f8808b301900460068063198e00dc64f8039017e07f4ac88b4507c2171c3ca81570e622b94713874502d61c14c068133197d00360fe8039017e003401b8c9f02d63b0c5a28171198617240b78c8500221cc43a4842b0fa215142c187450c7216345364011806e327c3ca81fc801b00dc64f81fd0f2a018c6638011168a171c1f0800f006e327c01c80bf03fa024c0068ae507865d643f688270446018c6638037193e00e405f822b1fe23212049c063198e171c1f08039017e07f42d685ab15ca1f3cc064011801e07f401b8c9f00162b942e68039017e534465f86f90aa2004466195911909018e031800f006e327c0fe955715ca0c642e58039017e15bc3f088210126321414186f92985024e01b8c9f155e07f401b8c9f2aae2b943be8709007202fc5a28063001e15bc3ee882312ca27346424063806e0a8c64f40378126003c0138ae5006e536c65f4037807202fc01b8062812730a401b8cc303fa009c5728039017e0dcc1d58121168a049c66385bf0f0e147a01bcc290126331c0fe878f03fa009c57280370126331c0558b45007202fc8e28215190902ae27a85c907da4b6cb9b959b01e9024e01b802715ca00e405f83d50f0e536c0078c2913ea271a01bccbf03fa00e405f80370f061e3c1c18cc7001e024c64289db1076235c3e5409386f2024a01bc1fd004e2b945c18b45015607f40138ae517062d1401c80bf139a321410a8c28804f00dc0f08039017e07f4013800f19f6331c4e6823503ee32fa013c0df0fba459c01396a31689009e06f87df107a00dc01c80bf03fa0de44d68c85198e1e1c01340df806e00e405f81fd2ca65d24045c12b011632fa01bc039017e07f466180df006e2d141e985c12fd605c43f587df06ba15bcc068cbf001e04ac38281ac81bf07f43c780de806f00dc06fccc709da00e405f8cfb001e0f543c385a91af22f8c1e28cc3075e0fe4447883d0e2a254c6424037998600e405f81fd139a4e5c6428709079e05cc01b800f0b520a5a01bc039017e07f46618551197e155c65980370f11018e2a88cc28073018c01c8183001d018e0fe8c9f00c6037c642406383fa00e400780631986327c5ce8139168a04bc6148cc705ce1ce209cc1fd0072003cab58ae5173a0f3c2d483af2c8217040bb87eb301a1f7c465812b2b064b5c5f180bb045a24a457b963a825f1e3c3a681db07da17ac270876d228a0b04b7d4063993e07f42e48063198e1e3c69f810109c20f7c2bc951880c707f401c800f2ad62b940318c85173a0f3c2d487871af22f8c116812f0127024c5a2412fab165c5443997da80730c340c881fd193e00e42e4879508f253445728cbf0df20044097403983fa327c1868cc302723214a7a83e3168a) (q (ReplayFast.packedGroup 6 0x1f42128c7051905081612a820520ce094483a420584fa097c83140238b0e08140114255a0e6419412a908085374604af7963d0ced0a5e14d8283052d091604c96fb0e92072c04283a0847756dc17b8881114508be11d852d0a52400a0f1ce17034d070e1de824c82ff06d477d4177847a2dfc1b78b7482ab3e642958f5e821b2e345d58aa3021a2c0a0a6c2e3049504a67a182831e89005600a826080a3014494040b1800a17341b082e105c61954125812904c202c41f693c3259a05fc45690dd0eda46540a68dd902cd05361718655000a0b841b0824b025209840588dd9000a173417182e106c21954125812904c202c41f690dd29ea28940a6827105764f5417e414d85c6092c00282e10caa0d840948261016207343b685cd07da43748ca822f08321e3c0c94129ab1a22b4915958b07360e5cac681870b9a1dc4b8a81cb00564a6404c80b7232a0b140aa812881630b8c32a800529ea0d8417081770f0602c40e182e7029a1f2434588da83870b8c05881770f060014a7a836115b631dc65894d311b61954170868a816305dc3c1800529ea02c4173800f181e070c61d40b1800a05dc3c194f505c609141b08adb03a2306463b800f19620be4a6983bd0e2a236c46e87c1104e0b0c058835282ef148c171824b0caa001417094f503c617ac11681770cf25e4c764424b84962e320f1c5eb2b3253d417286f503c6064a172c6790bd50b8eaad8004840f081c00242df900e21da16ed32505210b3e16790668443088475742db895212b477942d9894e3a3216bce312fce182216ac5ad002a532413042338466151a089cafd16f2044c54d42d3872e0b7c100421381ae084a076c0ed1fc90b1e163907504a6419a168c28304924192167c22721010b3683882832129034602580d0858f098c1419062858b15e43e894bd07e10aa62958f52854f14b47f04113818e03a426781130f861f148b387df06f659aa152c5c90bd6179c24297008547012c21b85ab26cd037e2e480df0d02004214fcf110a563cd214dd0e704a643b214bc26321c5056e0ad8b3e852b1ae40f88f3a806300c47f0429388aa0c12148c45505f50a3e22a842c851b1154174428b88aa0b92143c455088503be23880ee850711bc077428189ae03ba13ec46b01dd09ee23b80ee84f3155c077427788ca03ba131c46301dd097e23080ee84b7117c077425588b603ba129c45901dd094622b80ee849f11ec077424988ea03ba098c6530eb101960328130848b5fe423f401b8726006a0a8c63b02a1090e0168b7684830dcc1b88b72847b146c51c42378b5a49b402388c4846b38c495c4153800a093c3c781530e5254fca6492b303221f4403f9213105a1d0a113c46901dd054e0a9800483af1c0c162418383ae060a0d5d2e509ea06aa0a9c5cf0e521e3c4e689ad044e1d2408082350bc6042c1ef8152846b1ca43c7874902021382113c7290f1e23cc1ca838d049e089c3a481010cbe1a443818336844f1ca43c788f3072a0e343a4832f04d60712111c5eb0009075629585291ff506767fb852d21dd05362498ada816b04140a6810280cf047c0ce87312545014e08f879500a6019c0e082352eea1e2465c406780ce0d243ca80850e91019e3ca874a80a711543478a0900ce02d494884890906069439e8795299e4b4cc0c873d03522824029980f2f1e0abcb4780f701fa07547438ebd1d6200f428084ad064107561588f7b1dfa3dbc0048ba080a71cf4504811f00a6059cbd981391eda3dec7b88f6703aa3a4a05ac6890d1e1cf40808795046a02d4398835b0406088c1138e3084470f8c08f815f077e364c198969f055e0a9c36985912c8902d611a8795044607b40d084870b5617a424480b4846b002c3fe81570341088e0b1882b0b562072033c6830d1e5b143ca8a090202047c22a85eb014a120c17086d305de0f047f8840707ca03dc0c88261034e019c0268223002a382a0c8c5c90321019e2f584cb294e019c11a860f173e19f4552423580661d944149079262e40d2115c6b903e2032479342238f2a088c0058227972a18f40fe4223823e06840ab846d02bd022604480ee842f134407742138d721ba40818f268103001433880810b9247820d7cf4d035e3d62107c07127ce4b740cf41f5a3fe475c0e58b04838b07340a180be81f3071407c41d7837a075a0f4c4f902e239ba0f3c68704ed030e061849901dd076e255958083af06d475341bf837606f47df87cd1d81066622080ee83171bd4b4a4133892e04cc077418980fe4f220bac0931e7a129c79f4173869e03ba0b4c42101df04fc077414f8e620c0c6c9874914025f2413193988283385cb6f413f800a138494841198f2a0012077cc99023203bc00241359bb2001208cc119197504b6ab98004823334b4611403786e21e1c1ea83b1029600da013c0c7004d042e2bc975e81f717243bc40f980c602fa079cf010a563bea077c78f29fd03b6295907a81d703ec00240e1a58a0012069d4bf0425034621c910b086d031606f80048173179400240af8b920012043d2b30009013e18183e3009d01761d7971f2bde1bb4351892928a604aca6f8622806f0c7449795130332198436c86950e26187a017d2cd00ee4f0a00cc4e926d100160c4800503d200dc0c48783027e062c143801901f205bc1ec81d3005e0dbc17c96832eb2) (ReplayFast.packedGroup 6 0x34400242d585aa00121a3d813000908ce119800486870fc400242a38546001219dd3c70009063e0c7800480a7014c0024237846e001206fc0df00090cde204800483230644002410b821600120fcc1f9000903ee07d800480230044002433392020012198c63d000907b60f68004865f167c00242fd85fa001201cc0390009040608080048393072400243258da20012191c47900090c8636d8004863f263c002431d9732001218dccdd00090c3e761800485c7588c00242bfa992001215cd4c1000909eea7f8004847353d40024231a7420012115d2d30009089e9368004843b4b1c002420f8d7a00120f9d2910009079e2d5800483b7172c00241d78b9a00120dcc78f0009069e2f3800482fb178c00241138bc20012066c5df0009032e2d680048077089c881402d805a41cc1299064805b096c1139062803754d4002400780360e6c016800500760e6c3a787510b0a15f42f3858f074a162c171801b0f760ff40f9804d000e044c05080cd017e43740d3809102fa032c10e929c81970014041857d0b0a0e942c7858b0bce0b8c3a680cb017d069e139808b023e01f429a411385e2044a0a2d2071dbd044e00285850afa179c1d2858f0b160b8c01d874f0ea2006c1fe8007073e079c04c848509160244089968d034e463c0a28330834f16142be858b0a2e051639d854104c219542024113800a163c1d2858b0b0a15f42f380bf0106006c1fe81f3009a0b8c3a680cd0c860c3c10e929d01975da4130831d041d00ee002839b0b0a15f41d2858b00360ff40f9804d000e0e8c01682f30076032c05082b9017e1a6c94e85ff0115032e35c81f11b8900ee002857d003607cc0038751073e55ac1988703017e1acc11c89b1257900b60058920803700140dc8585074a163c2c5857d0bce0b8c00d802d090a122cba9827b0a2d00b6002803b0e9e1d443dd85850afa179c3ca858b074a1a6c003839b073e072c0e6814501961cec1d08219005a01fc2228363034e4b6c86e82f3251e2f62065c0072e261b14007403b8e9e1d443dd80070afa162c04c8e2b039600b428b874708620cfc278402d874219c410c401b800a06e42c283a50b1e162c2be85e705c61e0c00387510e9e0e6c1cf87950f76006c0e581cd02d6047c065807f010a1d1c01d81d7005a1acc3e984451c560d8c0d392db21ba0bcc9478c1d16b22ac45ae82b316c100ee3a7800707460e6c0b3978d0e0e013415f86010dca4784989958b2f6608ac33582e10e9a03f408181050b8e0f840ed803b1a0d032e0e681cb023e05cc1d080550662059a00dc0050b0a0e942c7858b0afa179c171874f0ea21eec0dc839b01060264242848b00360c7c06582612b16150c504831b0225032e007831b0462070429580cb07710c7e00285850afa179c2c5873b0a82098418f8e5f0a5239ea18fc5850b16150413081a909ba28246ab83271b61006e00285850afa179c003839f0b16006c198827b83820c820dcc0050b0a0e942c7858b0afa179c1718007073e06e413d848500360cc4023831f23f20c862a18320863f001c1cf8705066109ee11c80be8483194c76f423984f6338a0dcc3a50b1616142be80bf000e0e8c11c81b91aae05040b1869b057e029c68341b98372338a11cc0050b1e0e942c585850afa179c05f82e3090a122c11c9753063d08e600280bf0b0a15f400383a3074a0e6c2c5814102c65dd4023869b004a047c12082bf0472098418e86e90206345a190c73b09ba098218fc11d1aad0c760b88d7e847b14d4177417782ee08f218ccfd90a56414a18ac0050792546a181c52d1fdd05ce24a817285df455c002424f849e11440b9424fa3c212520bec17d008a190c06a41a5849e43b20abd21d1dbd02f60638f0e801700140d280bf2aae0c0c1e1800b02ae0bac05e86d309f20d5c2618eba817b0014a5581a5017e02ec170800b0f2a1ff494886db04c2132c2d98171056202f20abc00502ae0bba107c6d301ee13e41ab811f041e3aea177c31504c200140d280bf295602ecaab82e10606002c0d082ef03620c5c36984f906ad0c5e0738e532da50c563fe8004834b0694002430583825da2181c0050606069405f43038ffa055c0d4800b034209a213dc1bd1b5509a604181bd044109463fb80f08493190435042459ca657c2120c4fb07e104f609e8ada8407093c1248ed283bb077c0ee802a82bb09ec12d82271dc5049e1c283e30c7a1e541df87050606364c1c0825102ba11b43a583310e5e31047fe8269284e09041018591024e5912121c68f048908963148224814355ac0504241a63a090a0ead5ab06e90676287946c824b07540ce401d80160904002801d0b5a0492120c005017e0904005824b060a0c4e81e81bd1d59090600582f282ef09040bb42f584960bd435c81f1208d0c3e2d6839b072608e41fe430ba4ca2af2183cb8300090c16182807114125cb493643058b9a4e84105806f071a5cca0cfce0b1c2e067a17dc5fb1e290be64e6800485ef431c89480651f2903be83680ef1d790ba61a1803285cf010c21742e585ca3b9413b911c85cb03bc1298eec85c71e0c2f08426859f54fc00242cda65a414a162c07f2546050a0d6c1ad1f610b0e04291dd06c509fe2e491d100be0fc20edd6ed04fd05d639f85408127024c0ed817484fb0b342f082d1059d097e0c682558e62)))) (q (q (ReplayFast.packedGroup 6 0xa3202fcfd9063214b4996854b00bd07ae110803b03ca121418c834704c10796070905480bf175c019403b844209e40d4803b00be098201dc221048e138411081a9007601d499792ba836f047478441a587c64582003c393000d066610d8ccc831b49dc181418180261e6c7b2823b1ec105d67a881bb1f2505a67c881bb1e9d059e1e786c882bb0a348e0828e81a70bb4580829e8187169c06380d32e05012602480c3039601fc8c1415189560b62087c41d16dd031602582470872180410e81fb04c2031415182171caa281a077c217045d035603d80d5044d039e0678c8d02de2d3a06dc0db06d5028e13680a281b702fc0b8815a8153032c705409f869a137204ec4f50245025604a82770349025676882631da9023e2e2819923fa5a02046c07b0d7101ce718924c80d3195417882968023138400884df089e0044223802c8023137c0e294b309c2030c024873f089651640084065871a0b4a02cc059086a091c21b86011aea04ca02fc0af03ce0272024c15d05c9010613d80af000610fc12382c70e7e150427080c4807302640578323023208ac17581b10e921cb402092c90072039c109404181320b1a01ccf6f05063dd2001c00300720264270403980060874032800c800700e429181a900060a4443a88a52b6d000e01c80490006017c168403980be00e4833932d015e01240018223018a05d201cc0af0092000c02f8223018a01a40f280392e2a03dc1588f748073010401c8523035251f40f982f3049643e487880db21ed010605780b904be00e424880c504fe010429f8073222a433c33d900880e70034253908c808300e403980af0172148c0d487d103823ed42818041051e2134902829280e718d431690b480d30124001805f00d24cb410b908080d3088c06280af0a821cfc163404980be02bc0388075011e0d0c2bc81a7011a0b1a001c05f0352000c04a8047009201a47e78fcd265a0a0c7e840698a4601a4054905080d30b3482b40498006011c0e380950ffe012402f8523035201a48e8853f265a01cc04f810f01dd04c608c8748821f34cc3fc92050a060c02077c09f20ce2da4174902a813f3ed41418fae80e701cc7e082831f8501ce80a80a9203501a60249017008e3ec402f8073008a011c8318635044e3c842818d33153e1fec063884f05cd000e04f8485091e000c83a805f20c606a429181c1031a027c31380a9052221d4452948d1f8a095c3258ede8007017c04f848f090a06a40e3810f28fa01a4077800320a503be077809e80d301a488f8631227101a631386252241000e291902d0262447c802913900d20d04280829105ba21c400191d3051d04c63298144821f027c15284850a8e123c29181a9026205448879005021e03bc865410f821e50cc32b92fd226d054615284850a8e017c0d480ef02a2440c86080430ca605ec39d911082a318a42a385230e760514148865310e243148669217222505365c48aff16fe092c1374131890a123c29181a9216242ac7f58129214e03be09b866e80e702bc0f3821d09ea18cc31b833b060a027a02fc0af00be0874319940880bf51c4077901700be03bc829405f82a203bc83a8151015e03bc0258523035218a403996e92c16071c2458291018a21d402f88a504820532039c62901de07041a180c5281201cc7ee8131205905368658fc5214e491c90c8290828b05141484129a636043e16f829081df012c03a8481013d03ae18481270579036e0778b2c811b1cfc2a340658132091c0d4828100ca09ac80c906502d2023414481cf0ff248142918300811b02640758039048e0a04032826d04d641940b490190a4606a406b810f01b6073a032c0990502091c046806502524dc40a641298132091c1408065011a449412993712261019604c8281048e1ffc01c80eb00ca5edc09483cb018e053414191e9297a431c89582c92209019604c8281048e059c80c818100ca47a40a682532261019614183cb227e433c7cd80d700ca0a2489d4181a252449c892814d23d20c2c17b416781320a04123825d04ce0b2c61781691f2a439405882b0829b098c141911c81df470414840e1899e003202bc3af2f8100e6075821d0492038412d80390186088c0e080110e76015c0778255010e07cc3c1800d04fa1d5c5c68aa304960a740bc40ef838202bc0238209036e48ac0b3405781c2092410e825b0072030c0e082550446137c6fe8e2f00221cec111878301c209f402b8757029900e611186b904921cfc00881c100720abc15a96728073088c39f8011030209240e080c5015e0384961821d0afa00e407580ef03d6059cbd9976a81df088c39f8011031a09240e080c501c24b0c0f9830d043a096c2ca82230e821cfc3518033066a085c077906516d6406219ac08704461e0c8e3824b171a0a746bd424984460cd43a0821d066a1bb40e68249010e088c0f997152c161e0c070859504fa02645c6829d0496275219ac34f039a071c10e8249015e03143d78223066a0d4402487470d7214fc116960486a302bc1a8434f839a02bc11180c5069e0d4639f932d0a810d3e10e80e104460734124878304fa07340e3821d0492124429f87472d2e4a7a12dc055244100ee1a7825b00750d3e88282532219049e31c84d50e890016093800481430284002427f84fe001213ec27d00090a96152800481a3) (q (ReplayFast.packedGroup 6 0x75c9ce932d0a9612142eb93790066192c15392bb00be0cb465c926126c218a476f88a1113e485c36a82290002010c0c64017817e005c0b192bb004a0044057807f0129005e05f809d028602742bb807b004a0044040932d00ea005c04d82f12f1102760128011015e184404ad1e10c1a18043834025802202bc01280950c2247848f1880123fd025600880bf015e15dc03d81ef013e018c018d39d265a152c24285d70e8d009600880bf015e075c0b192bb010a475c67e806f0285004604a80af04c2009406680d30022028405f4025812a02bc0128260802302540578261002200960708a068023025405f80af04c215dc2c0826903d6389400893d7091609e2008c0bf012a4aec00880af04c203340699775004a5e7404e4011819a02bc130809509ba310405f82692576034c0eb81db0aee1604a71814902b2036c74f8fdd04f2122c2478fdb0062339c13c809100221f5c11f939e813b02bc0eb81db027a003406d80bc812b025404e80ab019a075c05f80af04c215dc2c080b3046a1c149eb874b091209e2059c0af03ae160419d8143091601ca055c09d03ae02540578e31017e02cc38292b9015502ce05781d70b020cdc3e680e1056d02760eb8095015e38c405f91f9013a02ae0eb80af015a06b43ea80ab037612e47b640ab89723d2a04ec0af019a02fc130809d014315440ed8198813f02bc0eb87d8812b02bc04a80bf04f2098204ac095017e050c07080bf056e03340ed809d19ce1a3c1a496fa813b02bc0eb81bf20c1025605781d70aee38c43e68605004a0352037d76f0c09019674781511d220b6c774406185721c1a02dcff70f9a3f2202bc09d0685015601c80be8023010c3288627248a50c4450830d23a6004414780458aa2098200bc017008a08da028c1af037606d47a440138072004a025c30f056100fe582932e806b0efc0a7401182ca0d0a004c039001a081c0048b8d01862a8a004c003001200d400881a908e6409a01ad1d126264772008c0030022038476940118072081c0068003002200240d4847d1d9e189c1938e9d006a3b7c32786531db23b1c8e8873123b900d645088a3242e4814148828b0a02109476b947d2022073c114864d1545004600184e10405002600480030cea02540998011022604cc00380af02e607140e583a100aa1d1c2b9853b03be164c05980b709420cfc3248641057607c407e4011800619d40a280948013000c33a81730012503c07c94708013404400a80030cea02540b981a900220a2401f8ed1006a1e043fd87b901e2002402d8f3500a23e1201fc629000619d404a81a90096015c1128781007e3a741a490b71d99015e3288156809700d403082510f01004600a9011000606a406b80c91d12383c79a400381c201bc008800303ca01bc00880030352015a001c0030916410a001c06f0022000c27090f100ca098c025843921d618040fd400380de004400180d1087e0a5a037c0e1162a410a034d0e30a563fd2032d0e521e2435c0888fca802307040084057a1a643641938fc6808f072c008c011008d01061d7805717ea2d5a008c709013e06e402080990022019400a80390219019604f81b900820264008808300721cc40708b8d053a2c0c1258aa0808f0044020809f046602640dc803904c2137424291dd01c20d9c0a680331fbe0d1482a4041808210fc001939c8083138404f80410e7e0314102404181be03bc13040118462075c105838d0022032c050968a802308c4bdb92cd0472027c3c180390352004404c82f32cde0384006824b0082148c119873f0252031c24d8abf1b522be2020c2312f6e004496681c703ae082c11c80648023027c01c81c7008e075c118820b0f620044020826100d20bc413380aa80d3027c00881c7008e08c43d8806f03ae082c11c80390402195403491db04b20492020c221008101a601c86550a4601a439f834d024901a601c82712436564c03483690e8d0196087806482533ce47998f1102523cc2032c09900720bcc032818b03260e3410082a12962137ca3e97f080cb026401c82f300ca064e32a8216821f098404f834d0e7e1372069d07f0a563fa204fc0d303ce15fc2be81cd0436098411181c7013e268c26e821d0da64724afe87770d3e1d2c160819281a7069c18d809f8436073406980f700720bcc130809f1b6a043a10ec48f2269034e118806f03ae082c1c681cd04724b3401c82f30436098416a97b70446071caaf8485091e137437a874b28fa0a8406480d28437000c15f843f0cb5027e04f8748839b026413d403983e608ac0e684e10132605c08c81cd09c2123c242848b013200e4130973f01ee086c0e0813905523dc210dd73f01ee0ac40d48f751e960c9c7b7414587421d2a01cc21b039a087400181192c3e08843a582990072148c0d480f7028908760e6821d0443000c21f80af03ce13d41679383068e0704956414582723dbc7ba86270ca2051210ec041039b072c0e681f300a6138210dc1f309c22c540e680530395085e064829483cb3eac8228111207d03e66ff81e7267e34548bf848b017101ae2458df701f100ee110803b03524aec023821b00d6148c18c833d00bd01ae7ec81e5091e121482b905300d6194410b421b9fb2088401d855103ca123c245848520ae4144829806b0ca20a1c42c88a52489085e1438857240a) (ReplayFast.packedGroup 6 0x83c02c8048802b00546968abe802b001456d4011802200543b18358802b00440128005002a2cfa012c1d107c25e1c07483bd0fd653c4a79884b0fbe232c36386c123021b6402a4011800a004456d8af9152a171409a815303a65a8c57582610fe65ac4006401180220014012801b0372054c17c8047001a031c79780a903c500966588b5707a659ac1be916717ee20ec01982e10081004600280bf004a00446588af916ae16a41de83d30b8a59ac1be8c75098a1fac5fb800f0d32324a012c76306b21d8c05f8005004a2cfc49e83d50b5233ec2e18d79001e00dc58883c5166a254c06c883d15f60102012c3bd07c20092008c1b902a60be413081a100210176000805c80cb000403283cd0422046c106406582f22be2031c3d505665c0c0bc87dd0fce0b8432a824b22ce23548c086ed25c6003c0a580bf0162011c4748b1e80bf1a74366405d987e475c1044057830e011a02ad73d05350046291801080a7032c46c404f87aa108a025c1b92f21010e065808c807304dc3ff40358dc20672003c0071b7900c601c8206802f16a402e401181ce3fa2002c00102320ae4002400b8002079c0288d230a1e5672002c00501ba0b8c15840058002005c0988031252600d400881190e9604fc02a8005064200e4042880b0532010c1f281ed014a4374175800a8087021419c84db05fe1b4c0ba86a9001a031c7808ef91e0a4c8477f40318062046409f8055006a0a940314031800204640088321006217b406b40318002004402a803502320c3c190803105d603dc0108391008603fc0284031800200d402a8119061e00c201ac0010022046400b81310e9604fc00283210072014c0b18b0502c20c3c19692951d9209cc17580971972048c930800100a60c3c08c8321006a09848f1804b001a4824079403580020384bb482b1014e3c0a008c001002e04c408c874b027e01541908039006a014c5828df7061e14840b9866d23c2054c09c80f70da604bc008403580aa050c0028039006a5c949ae82e2806b00e402a830f2e520ac40284017827e015400b8143091e07ca00bc001027e1a3c08c8055064200e40298b050a42038400b84830305005e000813f00a60c3c00b811900aa00e43478321160a1484006816100ae5ecc03282b102fe078200bc001023204fc029805500721a3c1908b050a420c3c0028261019e3a7c09f805304d20152002c039017e000408c80050e6204c400b91bb0356005c01a8119000a1cc48dd81310072028c13281a4806b000401c8119064200143988017237600d40fb4017823200143988131024e1d1400b80350d22198c18e838e802f000400281190e6204c400b819b024e1d141f1805f0666042c027870703aa19ca02fc119000a1cc409884830321013e6c992391401005e2a380fb090603aa002c05f0002005c002805502320c8401c80d71c161adc027972d0282018a02fc1192e36017a032c0c71545017e0008017000a015417c81190642017c09582610d72029c17d810501ca040c7028edd0fd5017e0008017000a015408c8031864200c2021c11d1e1606d4783403184c21ae405381a3020605c478381bb1e25005e000805507c60464190803905c60cc40f6840703fa07e41e086b50017029c0db400580aa00140a18017023200c401c800505f2020c037848f0d6e46ecb7d835f00160b840008119064200e405680550d721b4c00682b102ea05a427c81052412091200bc001023200c401c8333002e01bc03891bb0d1e5bec8f18328802f000408c8333006200e4718813b002e01fc26f91e0802f000408c83210072067c7188055002e10f40068093037a0192018c03900e601540028142802f0f8c08c81270e9604c4322835b058605ca002c001007238c408c8321046a00148fc400b8d6e364cbc44001815e0984000805504f2005c066800100aa00e40eb85770b020294170800b0062010c95d826903d63894245863727ae057c006976f05d606c41099209062d010e00080550072014c05940318002005c06680a5001602bc02a803903ae00c40d08053033e3fc4aa0800d078248240db40318002005c06680a500160b8426580550072075c2d992bb04d2058c1df84070aa20f34b488b48802f07cc000c1d700022cfc0ed8b57002b34b458f4001802e076c1a580af0002005413081d7056259548b387f110762384018810729e2048402082e100661952018c031002f076c0eb860f015e000400a86d301ee005c3548f78802f010c0ed81d70c1e1b4c07b80168087075c0ed834b0b66183c0ff87eb0fbe5c0c0064033a2ce20ec3f584b709b2003a018c3e10002076c0578015027a0ef4012c24d0019005e0908f7880233a5c0d98f628003005c0008011010202fc05781d70aee1604018939d0a9612142eb85190f9a0d9c05781d7004900c600880bf015e075c162808a802f004405f80af0cc64cb48f0807f0115000600880010062005c0008033002202fc057814303ea2c148f091e3100100ce00880bf015e075c0e481471062022c018c0af0061000600b8011010202fc05781d7000207240a3883101164e74996854b090a175c1b3802581c2039c7ef4001802e004404080bf015e09840eb80011c62068403f8831010a475c8fc923523c2050c1c6860b0a961214037972713f2065416b81088003022c1868081015e))) (q (ReplayFast.packedGroup 5 0x54c003802502b600c409e8783044600e400683bd00220a74126402580ae098200ec3af02cd006e3c3875280331a3cb91401782a60be40d040018002018200ac001034d004e000817c802300342d380c7167e0384009801119620f840e14011893617140a982f904c231dcb40808f0fde040420f40078002004406580310172138405f8007002e004400c8007006202fc00a800500362cfc37583710075006e0008011006202fc00382692576032c05c84e1002a006c74f8fdd091e3f8428386510002032c05c848f1fc2122c7ed862700624984b6e916b1e1e08dcacd803d09fe0d1c01a817b01da057200dc019006202fc0b786ea8033001c01880bf0196005400d80f70da60064991835709f207a428340198002032c05c84e1006202fc0038017890a022a003c001019602e42708015003600140b58007090a01c400e811f0f9a08f400c86b9002d00760008015000e00c406580b909c212140b5801b000a0c5411380430fb2006400bc2f10caa411a003c0010062032c05c84e1002a006c0028007002e007417a40198002041405a81030b861c240e99759001a0c742a087f30032606a00ec6b902d602fc3478173028637dc67e870900ce02d4bae807701f9005e0008031017e032c05c84e1000a0bbc18a811f047a01f400b868f04e60ab4bb0401784960bcc189400780fe001c18a811f0479001e00086b900fe021406580b909c2120c01880bf002a006c0ec80e1000e00140a18747023e4a8c22285390b26480c02f8017009a0bc4bd34017806200ac1bb82850432014a00ac031017e005400280330002032c05c84e1002a0ec400b8acf009e1bac197800e802f00341ea85a507620074347883b107a235c46598092e310056065801b0062038400280bf19620034b448bf705de063c05d86eb0ea630ec1b884fc802300140088015002e32c4002813502a64b34017802704c202c405f802d0aa2061200bc0150022005c0128af9004f001404381b902a60be4966802f2786413c17980f509c2090cabe4025816202fc57c813502a601145754017802a004401281a9004e005a016c1b90096385c7974027864a1d4a00bc1a9075e03840028027064a0bcc1788065018216a41fc8c75107a31843ef88cb002d009e0708026804b004400a802501c202fc058802d004f009c827402d816200141798243004f06e4032800c804b009c05f805700ba009401b81e709c2091c01640378002138405c402781c206a401f4015802a009c01b403f89c20004044820f0faa00fc75a4027800a009c00685a72e061f8c42f84b10d46018a01bc005006700342888c18804b000405f84e100ae) (q (ReplayFast.packedGroup 4 0x2fcbd8834900f1002e00c800500020bcc12580110202000c1d04001800e1e0c008824300020c9400b4001a59a0ac407b80010022040417c874d000e1e0c3a487772bfa1a7c00d80990122025c05f81dd00a2004c160800b1059006e00080070f06004408087492bfa1a7c3bb872701ee0014158801b2a5a003417c874d001e148c13a827305e20ab4155822d044601ac127801f043e0e9c67f8cf31a75006e008810105f20384007852323ba227400d40018022040417c80e1001e148c0038783063e0bf407b82b100024774549801b82aa01ac0b94001800a0bf415880f7000e1e0c18f87270022040417c8763001e148c0008099012202fc11191e1002601ac7b08f5b1eba3d547ac806d03020dc49dc4001800a001c3c1831f0e420044080802904ea09cc178822d000100660078523000e1e0c0c48085063d004e067800e802313840968006801f03840128011000a09840a980070f06006c00e813d01960c1c009815b056205b4270966b0fde459c3e3883b022a045c3d680bb0106003ca1e8ce70d1e0064b7d874906920cb40cb8ec8803b001c13081530036003407080112e06243c3ef80dd056220f4188801d1b810096002826102a6001c3c18cb10b8603840068c19024234f420a886502b61f7c183973d0279004605f800504c2) (ReplayFast.packedGroup 3 0xe1e0c00a8001000a003c00380cb0b2a079c006813d03320744001973d0019000e35687dc8003004408080070f061d2c0088101000a003c291800104960bcc00580130062000c0048ff90a5614b487690fb0656478c70580e28027002c002800105e6092c0038783002202fc00980f70446005c24281391eae06cc74a4017800e1e0c0028223017e0be412580110202003c2918021042a01ac095834928fa05dc0da806900b6404418694311ff1004e05f800b000a0004179824b002204040078523004646cc9ae83490041002e002800105e60be412580110202003c29180190016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37098 : (runProg 6 (evenMask 217) (s37098,get4 s37098 0) p37098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h39 h44 h56 h62 h72 h80 h87 h92 h102 h103 h108 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37098 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7361,(R u1 Z3 1)⟩,⟨Z750,Z4670,Z750,Z750⟩,⟨Z1647,(R Z5520 u87 87),Z1647,Z1647⟩,⟨(R u113 Z2506 113),Z6418,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3739,(R (R Z7462 u16 16) u80 80),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R (R Z5047 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z5673 u102 102),Z1848,Z1848⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z6692,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z357 8),Z4098,Z7687,(R u8 Z357 8)⟩,⟨Z1278,(R Z5197 u20 20),Z1278,Z1278⟩,⟨(R u44 Z2150 44),Z6036,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u124 Z2986 124),Z6892,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z542,(R (R Z4385 u87 87) u102 102),Z542,Z542⟩,⟨(R u29 Z1471 29),(R Z5353 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2318 109),Z6238,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,Z7099,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R (R Z7408 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z883,Z4908,Z883,Z883⟩,⟨Z1723,(R Z5546 u87 87),Z1723,Z1723⟩,⟨Z2522,Z6476,Z2522,Z2522⟩⟩,⟨⟨Z191,Z3794,(R (R Z7485 u16 16) u80 80),Z191⟩,⟨Z1117,(R Z5083 u20 20),Z1117,Z1117⟩,⟨(R u109 Z1917 109),(R Z5724 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,Z6766,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R Z4156 u102 102),Z7738,(R u65 Z440 65)⟩,⟨Z1330,(R Z5234 u87 87),Z1330,Z1330⟩,⟨(R Z2188 u108 108),Z6104,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3026 124),(R (R Z6937 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z561,Z4449,Z561,Z561⟩,⟨(R u93 Z1496 93),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6298 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3323,(R (R Z7173 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R Z7425 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z936,(R Z4952 u87 87),Z936,Z936⟩,⟨(R u39 Z1770 39),Z5593,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2554 113),(R Z6526 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,Z3857,(R Z7579 u92 92),Z256⟩,⟨Z1147,(R Z5114 u87 87),Z1147,Z1147⟩,⟨(R u39 Z1998 39),(R Z5801 u102 102),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u39 Z2801 39),(R (R Z6792 u16 16) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z486,(R (R Z4239 u56 56) u120 120),Z7816,Z486⟩,⟨Z1368,(R Z5279 u102 102),Z1368,Z1368⟩,⟨(R Z2236 u108 108),Z6136,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3089 124),(R Z6987 u92 92),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z593,(R (R Z4500 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1528 93),Z5438,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3368,Z7205,Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3677,(R (R (R Z7443 u16 16) u80 80) u92 92),(R u1 Z92 1)⟩,⟨Z1021,Z4996,Z1021,Z1021⟩,⟨Z1824,(R Z5624 u102 102),Z1824,Z1824⟩,⟨(R u113 Z2603 113),Z6584,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z303 8),Z3885,(R Z7642 u92 92),(R u8 Z303 8)⟩,⟨Z1201,Z5152,Z1201,Z1201⟩,⟨(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R Z5970 u16 16) u80 80),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2927 113),(R Z6838 u92 92),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z507,(R Z4315 u87 87),Z507,Z507⟩,⟨(R Z1407 u92 92),(R (R Z5318 u20 20) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6188,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7062,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z671,(R (R Z4576 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1569 29),(R Z5476 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2475,(R Z6358 u92 92),Z2475,Z2475⟩,⟨Z3454,(R (R Z7301 u16 16) u80 80),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3521,Z7371,(R u1 Z10 1)⟩,⟨(R Z772 u80 80),Z4690,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1656 u80 80),(R Z5525 u87 87),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2510 113),Z6436,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z159 8),Z3759,(R (R Z7466 u16 16) u80 80),(R u8 Z159 8)⟩,⟨Z1095,Z5058,Z1095,Z1095⟩,⟨Z1856,(R (R Z5689 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u124 Z2668 124),Z6719,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4106 u56 56) u120 120),(R Z7694 u92 92),(R u8 Z365 8)⟩,⟨(R u93 Z1293 93),Z5209,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z6048,Z2161,Z2161⟩,⟨Z2999,(R (R Z6902 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z546,(R Z4398 u87 87),Z546,Z546⟩,⟨(R u29 Z1480 29),(R Z5362 u20 20),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u109 Z2322 109),(R Z6252 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3274,Z7112,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3581,(R (R (R Z7412 u16 16) u80 80) u92 92),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),(R Z4923 u87 87),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1734,(R (R (R (R Z5555 u56 56) u87 87) u102 102) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2526 49),(R Z6494 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3811,Z7511,(R u1 Z195 1)⟩,⟨Z1124,Z5091,Z1124,Z1124⟩,⟨Z1937,Z5738,Z1937,Z1937⟩,⟨(R u62 Z2751 62),Z6778,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z455,(R (R Z4176 u56 56) u120 120),Z7744,Z455⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨(R u44 Z2197 44),(R (R Z6112 u16 16) u80 80),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3031 124),(R (R Z6942 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z565,(R (R Z4454 u56 56) u120 120),Z565,Z565⟩,⟨Z1500,(R Z5411 u20 20),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z6304 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3333,(R (R Z7189 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R (R Z7430 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R Z959 u20 20),Z4965,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1811,Z5601,Z1811,Z1811⟩,⟨(R u113 Z2558 113),Z6538,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3873,Z7596,(R u8 Z263 8)⟩,⟨Z1154,(R (R Z5123 u56 56) u120 120),Z1154,Z1154⟩,⟨(R u39 Z2003 39),(R (R Z5843 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2805,(R Z6807 u92 92),Z2805,Z2805⟩⟩,⟨⟨Z492,(R Z4254 u20 20),Z492,Z492⟩,⟨Z1375,(R (R Z5294 u56 56) u120 120),Z1375,Z1375⟩,⟨(R Z2240 u108 108),Z6154,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7037,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4519 u102 102),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 Z1534 93),(R (R Z5450 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),(R (R Z6337 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3397,Z7229,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,(R (R Z7448 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1028,(R Z5003 u102 102),Z1028,Z1028⟩,⟨(R u44 Z1829 44),(R (R Z5639 u56 56) u120 120),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2613 113),Z6600,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4054,Z7651,(R u39 (R u8 Z309 8) 39)⟩,⟨(R u8 Z1215 8),Z5173,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2083,Z5984,Z2083,Z2083⟩,⟨(R u113 Z2939 113),Z6843,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z511,Z4330,Z511,Z511⟩,⟨(R Z1411 u92 92),(R (R Z5330 u20 20) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6196,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R Z3234 u61 61),(R (R Z7069 u16 16) u80 80),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z714,(R Z4595 u102 102),Z714,Z714⟩,⟨(R u93 Z1591 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2485 u80 80),Z6366,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3460,(R (R Z7306 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R (R Z7399 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4695 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5531 u87 87),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6452 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z177,Z3764,(R (R Z7476 u16 16) u80 80),Z177⟩,⟨Z1105,(R Z5064 u102 102),Z1105,Z1105⟩,⟨(R Z1865 u108 108),Z5701,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R Z2677 u120 120),Z6726,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4119,(R Z7702 u92 92),(R (R u8 Z374 8) u16 16)⟩,⟨Z1310,(R (R Z5218 u56 56) u120 120),Z1310,Z1310⟩,⟨Z2179,Z6064,Z2179,Z2179⟩,⟨Z3016,Z6920,Z3016,Z3016⟩⟩,⟨⟨Z551,Z4422,Z551,Z551⟩,⟨(R u93 Z1486 93),(R Z5375 u20 20),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6272,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 Z3297 124),(R Z7123 u92 92),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z7417 u16 16) u80 80),(R u1 Z36 1)⟩,⟨Z923,(R (R Z4933 u56 56) u120 120),Z923,Z923⟩,⟨Z1752,(R Z5571 u87 87),Z1752,Z1752⟩,⟨(R u49 Z2530 49),(R Z6504 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3837,Z7533,(R u65 Z226 65)⟩,⟨Z1135,(R (R Z5098 u56 56) u120 120),Z1135,Z1135⟩,⟨Z1948,(R (R Z5749 u56 56) u120 120),Z1948,Z1948⟩,⟨(R Z2757 u56 56),(R (R Z6783 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z471,Z4203,Z7770,Z471⟩,⟨(R Z1355 u92 92),Z5247,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2205,Z6120,Z2205,Z2205⟩,⟨(R u124 Z3035 124),Z6959,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z573,Z4470,Z573,Z573⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5420 u87 87),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6312 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3341,(R (R Z7193 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R (R Z7434 u16 16) u80 80) u92 92),(R u65 Z68 65)⟩,⟨(R Z983 u87 87),(R Z4974 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1815,Z5607,Z1815,Z1815⟩,⟨(R u49 Z2578 49),Z6552,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3877,Z7608,(R Z294 u72 72)⟩,⟨Z1161,(R (R Z5134 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u39 (R u8 Z2037 8) 39),(R (R Z5859 u56 56) u120 120),(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R (R (R Z2836 u87 87) u103 103) u120 120),Z6820,(R (R (R Z2836 u87 87) u103 103) u120 120),(R (R (R Z2836 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z498,(R Z4276 u20 20),Z498,Z498⟩,⟨Z1381,Z5302,Z1381,Z1381⟩,⟨(R u44 Z2246 44),Z6172,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7049,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4531,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),Z5458,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3413,(R Z7242 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3726,(R (R Z7452 u16 16) u80 80),(R u65 Z116 65)⟩,⟨(R Z1037 u92 92),Z5014,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u44 Z1833 44),(R Z5654 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2617 113),Z6620,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4065 u87 87),Z7661,(R (R Z347 u72 72) u87 87)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R Z5179 u56 56) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120),(R (R (R Z1251 u72 72) u87 87) u120 120)⟩,⟨(R u45 Z2095 45),Z6000,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u62 Z2953 62),Z6857,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z519,(R (R Z4354 u56 56) u120 120),Z519,Z519⟩,⟨Z1419,(R (R Z5339 u20 20) u87 87),Z1419,Z1419⟩,⟨(R u45 Z2305 45),Z6212,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3243,(R (R Z7073 u16 16) u80 80),Z3243,Z3243⟩⟩,⟨⟨(R Z720 u80 80),(R (R (R Z4606 u56 56) u102 102) u120 120),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1624,Z5498,Z1624,Z1624⟩,⟨(R u49 Z2492 49),Z6388,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3465,Z7323,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R (R Z7403 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4719 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6460,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3771,(R (R Z7480 u16 16) u80 80),Z187⟩,⟨Z1111,(R (R Z5074 u20 20) u87 87),Z1111,Z1111⟩,⟨(R Z1870 u108 108),(R (R Z5713 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),Z6748,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4138,(R Z7722 u92 92),(R (R u8 Z379 8) u16 16)⟩,⟨Z1322,(R (R Z5226 u87 87) u102 102),Z1322,Z1322⟩,⟨(R Z2184 u108 108),Z6088,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3020 u60 60),(R (R Z6933 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z557,(R Z4434 u102 102),Z557,Z557⟩,⟨(R u93 Z1491 93),(R (R Z5383 u20 20) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2331 45),Z6288,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,Z7137,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7421 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z931,(R Z4941 u20 20),Z931,Z931⟩,⟨(R Z1761 u102 102),(R Z5580 u87 87),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2550 113),(R Z6518 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z244,Z3850,(R Z7567 u92 92),Z244⟩,⟨Z1143,(R Z5108 u87 87),Z1143,Z1143⟩,⟨(R u39 Z1984 39),(R (R Z5779 u56 56) u120 120),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z6788 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z478,Z4230,Z7784,Z478⟩,⟨(R Z1359 u92 92),Z5258,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2230,(R Z6128 u92 92),Z2230,Z2230⟩,⟨Z3051,Z6976,Z3051,Z3051⟩⟩,⟨⟨(R u44 Z580 44),(R Z4479 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1508 29),(R Z5430 u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),(R (R Z6317 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3357,(R (R Z7198 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R (R (R Z7439 u16 16) u80 80) u92 92),Z88⟩,⟨(R Z988 u87 87),(R (R Z4987 u56 56) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u44 Z1820 44),Z5616,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2589 49),Z6564,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3881,(R Z7637 u92 92),(R Z298 u102 102)⟩,⟨Z1170,Z5142,Z1170,Z1170⟩,⟨(R u8 Z2045 8),Z5956,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u49 Z2895 49),Z6827,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z503,(R Z4292 u20 20),Z503,Z503⟩,⟨Z1400,(R (R Z5313 u20 20) u87 87),Z1400,Z1400⟩,⟨(R u44 Z2253 44),Z6180,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u62 (R Z3179 u61 61) 62),(R Z7057 u92 92),(R u62 (R Z3179 u61 61) 62),(R u62 (R Z3179 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4539 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5467,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u44 Z2441 44),Z6350,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3430,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R (R Z7457 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1042,(R Z5028 u102 102),Z1042,Z1042⟩,⟨Z1837,Z5662,Z1837,Z1837⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z6664,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),Z4078,Z7675,(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨(R u29 Z1255 29),(R (R Z5189 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),Z6020,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u62 Z2965 62),Z6884,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z535,(R Z4369 u87 87),Z535,Z535⟩,⟨(R (R Z1439 u20 20) u60 60),(R (R Z5343 u20 20) u102 102),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 Z2314 109),Z6224,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3258,(R (R Z7078 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R Z745 u16 16),(R Z4620 u102 102),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1630 u16 16),(R Z5509 u87 87),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2497 49),(R Z6406 u92 92),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3493,Z7337,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7362,(R u1 Z5 1)⟩,⟨Z767,(R (R Z4678 u56 56) u120 120),Z767,Z767⟩,⟨(R (R Z1653 u80 80) u92 92),(R Z5521 u87 87),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z141,Z3741,(R (R Z7463 u16 16) u80 80),Z141⟩,⟨(R u93 Z1077 93),Z5050,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1850,(R Z5675 u102 102),Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z6696,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u8 Z359 8),Z4099,(R Z7688 u92 92),(R u8 Z359 8)⟩,⟨(R u93 Z1281 93),(R (R (R Z5204 u20 20) u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2151 44),Z6040,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u124 Z2987 124),Z6893,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z543,(R (R Z4386 u87 87) u102 102),Z543,Z543⟩,⟨(R u29 Z1473 29),(R (R Z5354 u20 20) u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6240,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3264,Z7108,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z7409 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z904 u20 20),Z4911,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1729,(R (R (R Z5547 u56 56) u87 87) u120 120),Z1729,Z1729⟩,⟨(R u49 Z2523 49),Z6480,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z192 u72 72),Z3797,(R (R Z7486 u16 16) u80 80),(R Z192 u72 72)⟩,⟨Z1119,(R (R (R Z5084 u20 20) u56 56) u120 120),Z1119,Z1119⟩,⟨(R (R Z1920 u102 102) u103 103),Z5733,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2734,(R Z6768 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z4162,Z7740,(R u65 Z441 65)⟩,⟨Z1332,Z5236,Z1332,Z1332⟩,⟨Z2189,Z6106,Z2189,Z2189⟩,⟨(R u124 Z3028 124),(R (R Z6938 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z562,Z4450,Z562,Z562⟩,⟨(R u93 Z1497 93),(R (R (R Z5404 u20 20) u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R (R Z6300 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3324,Z7176,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R (R Z7426 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z953,Z4954,Z953,Z953⟩,⟨Z1789,(R (R Z5594 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R Z6528 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z260 8),Z3861,(R Z7587 u92 92),(R u8 Z260 8)⟩,⟨Z1149,Z5117,Z1149,Z1149⟩,⟨(R u39 Z1999 39),(R (R (R Z5803 u56 56) u102 102) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2802,Z6803,Z2802,Z2802⟩⟩,⟨⟨Z488,(R (R Z4240 u56 56) u120 120),Z488,Z488⟩,⟨Z1369,(R Z5280 u102 102),Z1369,Z1369⟩,⟨(R Z2237 u108 108),Z6140,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6993,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4511,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u93 Z1529 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6330 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3392,Z7209,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3680,(R (R Z7444 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1022,Z4997,Z1022,Z1022⟩,⟨(R u44 Z1826 44),Z5632,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z305 8),Z3886,Z7643,(R u8 Z305 8)⟩,⟨Z1203,(R Z5159 u102 102),Z1203,Z1203⟩,⟨(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R Z5972 u16 16) u80 80),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2080 u72 72) u102 102) u103 103) u120 120)⟩,⟨(R u113 Z2928 113),Z6839,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z508,Z4318,Z508,Z508⟩,⟨(R Z1408 u92 92),(R (R (R Z5323 u20 20) u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u44 Z2264 44),(R Z6190 u92 92),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3211,Z7064,Z3211,Z3211⟩⟩,⟨⟨(R Z694 u16 16),Z4587,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5477 u56 56) u102 102) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2482 u108 108),(R Z6360 u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3455,(R (R Z7303 u16 16) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3524,Z7375,(R u1 Z11 1)⟩,⟨(R Z773 u80 80),Z4691,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1657 u80 80) u92 92),(R Z5526 u87 87),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3761,(R (R Z7467 u16 16) u80 80),(R Z165 u20 20)⟩,⟨Z1096,(R Z5059 u87 87),Z1096,Z1096⟩,⟨Z1857,Z5692,Z1857,Z1857⟩,⟨(R u124 Z2669 124),(R Z6720 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4107 u56 56) u120 120),(R Z7696 u92 92),(R u8 Z366 8)⟩,⟨Z1304,(R Z5213 u102 102),Z1304,Z1304⟩,⟨Z2170,Z6052,Z2170,Z2170⟩,⟨Z3011,(R Z6906 u92 92),Z3011,Z3011⟩⟩,⟨⟨Z547,(R (R (R Z4406 u56 56) u87 87) u120 120),Z547,Z547⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5368 u20 20),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),Z6256,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u62 Z3280 62),Z7113,(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3582,(R (R Z7413 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z908,Z4924,Z908,Z908⟩,⟨Z1735,(R (R Z5558 u87 87) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2527 49),(R Z6496 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3813,(R Z7513 u92 92),(R u1 Z200 1)⟩,⟨Z1132,Z5095,Z1132,Z1132⟩,⟨Z1940,(R (R Z5739 u56 56) u120 120),Z1940,Z1940⟩,⟨(R u62 Z2752 62),(R (R Z6779 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z459,Z4195,Z7746,Z459⟩,⟨Z1352,Z5241,Z1352,Z1352⟩,⟨(R u44 Z2198 44),Z6114,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3032 124),(R (R Z6943 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z567,(R (R Z4455 u56 56) u120 120),Z567,Z567⟩,⟨(R u29 Z1501 29),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z6308 u16 16) u80 80) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,(R (R Z7190 u16 16) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R (R Z7431 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R Z960 u20 20),(R Z4967 u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1812 u103 103),Z5602,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2575,Z6540,Z2575,Z2575⟩⟩,⟨⟨Z267,Z3874,Z7599,Z267⟩,⟨Z1155,Z5127,Z1155,Z1155⟩,⟨Z2030,Z5846,Z2030,Z2030⟩,⟨(R u39 Z2807 39),Z6809,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z495,(R Z4262 u20 20),Z495,Z495⟩,⟨Z1376,Z5297,Z1376,Z1376⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z7038 u16 16) u80 80),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R (R Z616 u80 80) u92 92) u108 108),Z4525,(R (R (R Z616 u80 80) u92 92) u108 108),(R (R (R Z616 u80 80) u92 92) u108 108)⟩,⟨(R Z1552 u126 126),Z5453,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2411 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3399,Z7230,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,(R (R Z7449 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z1031,Z5005,Z1031,Z1031⟩,⟨Z1830,(R (R Z5643 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2614 113),Z6612,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4055,Z7652,(R u39 (R u8 Z310 8) 39)⟩,⟨Z1238,(R (R Z5174 u56 56) u120 120),Z1238,Z1238⟩,⟨(R u45 Z2084 45),(R Z5988 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2942,Z6847,Z2942,Z2942⟩⟩,⟨⟨Z512,(R Z4335 u102 102),Z512,Z512⟩,⟨Z1412,(R (R (R Z5331 u20 20) u87 87) u102 102),Z1412,Z1412⟩,⟨(R (R u44 Z2268 44) u60 60),Z6200,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R Z3235 u61 61),(R (R Z7070 u16 16) u80 80),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z715,(R Z4596 u102 102),Z715,Z715⟩,⟨(R u93 Z1592 93),Z5493,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6368,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3462,Z7311,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,(R (R (R Z7400 u16 16) u80 80) u92 92),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4696 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5533 u87 87) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6454,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z181,Z3765,(R (R Z7477 u16 16) u80 80),Z181⟩,⟨Z1106,Z5068,Z1106,Z1106⟩,⟨(R Z1866 u108 108),(R (R Z5704 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2681,(R (R Z6733 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4126 u20 20),(R Z7704 u92 92),(R (R u8 Z375 8) u16 16)⟩,⟨Z1317,(R Z5222 u87 87),Z1317,Z1317⟩,⟨Z2180,Z6068,Z2180,Z2180⟩,⟨Z3017,(R Z6921 u92 92),Z3017,Z3017⟩⟩,⟨⟨Z554,Z4426,Z554,Z554⟩,⟨(R u93 Z1488 93),(R Z5376 u20 20),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6276,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3300,(R Z7124 u92 92),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,(R (R Z7418 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z924,(R (R Z4938 u20 20) u87 87),Z924,Z924⟩,⟨Z1753,(R (R (R Z5573 u56 56) u87 87) u120 120),Z1753,Z1753⟩,⟨(R u49 Z2531 49),(R Z6510 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3841,Z7538,(R u65 Z227 65)⟩,⟨Z1137,(R Z5102 u87 87),Z1137,Z1137⟩,⟨Z1949,(R (R (R Z5757 u56 56) u102 102) u120 120),Z1949,Z1949⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z6784 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z472,Z4211,Z7774,Z472⟩,⟨(R Z1356 u92 92),(R Z5249 u102 102),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2207,Z6122,Z2207,Z2207⟩,⟨Z3041,(R Z6971 u92 92),Z3041,Z3041⟩⟩,⟨⟨(R u44 Z574 44),Z4474,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1505 29),(R Z5424 u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,(R (R Z6313 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3351,(R (R Z7194 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R (R (R Z7435 u16 16) u80 80) u92 92),(R u65 Z69 65)⟩,⟨(R Z984 u87 87),(R (R (R Z4975 u56 56) u87 87) u120 120),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R Z1817 u103 103),Z5610,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2579 49),Z6554,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3878,(R Z7633 u92 92),(R (R Z295 u72 72) u102 102)⟩,⟨Z1165,Z5138,Z1165,Z1165⟩,⟨(R u39 (R u8 Z2039 8) 39),(R (R Z5865 u56 56) u120 120),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R (R (R Z2837 u87 87) u103 103) u120 120),Z6821,(R (R (R Z2837 u87 87) u103 103) u120 120),(R (R (R Z2837 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z499,(R (R Z4280 u20 20) u102 102),Z499,Z499⟩,⟨Z1382,(R (R Z5303 u56 56) u120 120),Z1382,Z1382⟩,⟨(R u44 Z2247 44),(R (R Z6173 u16 16) u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u62 Z3169 62),(R (R Z7053 u16 16) u80 80),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4534,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5459,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3417,(R (R Z7293 u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R (R Z7453 u16 16) u80 80),(R u65 Z117 65)⟩,⟨(R Z1039 u92 92),(R (R Z5017 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1834,Z5656,Z1834,Z1834⟩,⟨Z2626,Z6624,Z2626,Z2626⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4070,Z7662,(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R Z1252 u72 72) u87 87) u120 120),Z5182,(R (R (R Z1252 u72 72) u87 87) u120 120),(R (R (R Z1252 u72 72) u87 87) u120 120)⟩,⟨(R u45 Z2096 45),Z6008,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2956,Z6858,Z2956,Z2956⟩⟩,⟨⟨Z522,(R (R Z4355 u56 56) u120 120),Z522,Z522⟩,⟨Z1425,(R Z5340 u20 20),Z1425,Z1425⟩,⟨(R u45 Z2306 45),Z6216,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3244,(R (R Z7074 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z4607 u56 56) u102 102) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z5499 u56 56) u120 120),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2493 49),Z6392,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3467,(R Z7332 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R Z7405 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4720 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5541 u87 87),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6462,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3773,(R (R Z7481 u16 16) u80 80),(R Z188 u72 72)⟩,⟨Z1113,(R Z5075 u20 20),Z1113,Z1113⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5718 u102 102),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2713 113),(R (R Z6749 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4142,(R Z7726 u92 92),(R u1 Z408 1)⟩,⟨Z1323,(R Z5229 u87 87),Z1323,Z1323⟩,⟨(R Z2185 u108 108),Z6092,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3022 u60 60),(R (R Z6934 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z558,(R Z4435 u102 102),Z558,Z558⟩,⟨(R u93 Z1492 93),(R (R Z5385 u20 20) u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z6293 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3318,Z7146,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R Z7422 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z932,(R Z4946 u20 20),Z932,Z932⟩,⟨Z1762,(R (R (R Z5583 u56 56) u87 87) u120 120),Z1762,Z1762⟩,⟨(R u113 Z2551 113),(R Z6520 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3852,Z7570,Z247⟩,⟨Z1144,(R Z5109 u87 87),Z1144,Z1144⟩,⟨(R u39 Z1987 39),(R (R Z5785 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6789 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z480,Z4231,Z7795,Z480⟩,⟨Z1360,(R Z5259 u102 102),Z1360,Z1360⟩,⟨Z2231,Z6130,Z2231,Z2231⟩,⟨(R u124 Z3079 124),Z6977,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u44 Z581 44),Z4491,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5432,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2386 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3359,(R (R Z7199 u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R (R (R Z7440 u16 16) u80 80) u92 92),(R u1 Z89 1)⟩,⟨Z1016,Z4992,Z1016,Z1016⟩,⟨Z1821,(R Z5618 u102 102),Z1821,Z1821⟩,⟨(R u49 Z2590 49),Z6568,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),Z3882,(R Z7638 u92 92),(R (R Z299 u72 72) u102 102)⟩,⟨Z1171,(R (R Z5144 u56 56) u120 120),Z1171,Z1171⟩,⟨(R u8 Z2048 8),Z5960,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u49 Z2908 49),(R Z6831 u92 92),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z504,(R (R (R Z4298 u20 20) u56 56) u120 120),Z504,Z504⟩,⟨Z1402,(R Z5314 u20 20),Z1402,Z1402⟩,⟨(R u44 Z2255 44),Z6182,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u62 (R Z3180 u61 61) 62),Z7058,(R u62 (R Z3180 u61 61) 62),(R u62 (R Z3180 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4540 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1566 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u44 Z2452 44),Z6352,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3434,(R (R Z7297 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R Z7458 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R u29 Z1044 29),(R (R Z5038 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1838 44),Z5666,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6668,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4079,Z7676,(R (R Z352 u87 87) u103 103)⟩,⟨(R u29 Z1261 29),(R (R Z5194 u20 20) u87 87),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),Z6024,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2970 u60 60),Z6885,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z536,(R Z4370 u87 87),Z536,Z536⟩,⟨(R u29 Z1468 29),(R Z5345 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6228,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3259,(R (R Z7079 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4658 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1631 u16 16),(R (R Z5512 u87 87) u102 102),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2499 49),(R Z6408 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3495,Z7341,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3505,Z7364,(R u1 Z7 1)⟩,⟨Z768,(R (R Z4679 u56 56) u120 120),Z768,Z768⟩,⟨(R Z1654 u92 92),(R Z5522 u87 87),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u113 Z2508 113),Z6428,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z146 8),Z3756,(R (R Z7464 u16 16) u80 80),(R u8 Z146 8)⟩,⟨(R u93 Z1088 93),(R (R Z5053 u56 56) u120 120),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1851,(R (R (R Z5676 u56 56) u102 102) u120 120),Z1851,Z1851⟩,⟨(R u124 Z2663 124),Z6704,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u8 Z360 8),Z4102,(R Z7689 u92 92),(R u8 Z360 8)⟩,⟨(R u93 Z1286 93),(R Z5207 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2152 44),(R (R Z6042 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u124 Z2988 124),Z6895,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z544,(R (R Z4387 u87 87) u102 102),Z544,Z544⟩,⟨(R u29 Z1474 29),(R Z5357 u20 20),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),Z6244,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 Z3267 62),Z7109,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3574,(R (R Z7410 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),Z4916,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1730,(R (R Z5552 u87 87) u102 102),Z1730,Z1730⟩,⟨(R u49 Z2524 49),Z6484,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3799,(R (R Z7488 u16 16) u80 80),(R Z193 u72 72)⟩,⟨Z1120,(R Z5087 u20 20),Z1120,Z1120⟩,⟨Z1930,(R (R Z5734 u56 56) u120 120),Z1930,Z1930⟩,⟨(R u62 Z2742 62),Z6770,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4174 u56 56) u120 120),Z7742,(R u65 Z446 65)⟩,⟨Z1333,Z5237,Z1333,Z1333⟩,⟨(R u44 Z2191 44),Z6108,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 Z3029 124),(R (R Z6940 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z563,Z4451,Z563,Z563⟩,⟨(R u93 Z1498 93),(R Z5407 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z6301 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3325,(R Z7177 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3619,(R (R Z7428 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z954,Z4961,Z954,Z954⟩,⟨Z1799,Z5598,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6534,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3866,Z7588,(R u8 Z261 8)⟩,⟨Z1151,Z5120,Z1151,Z1151⟩,⟨(R u39 Z2001 39),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u39 Z2803 39),Z6805,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z489,Z4250,Z489,Z489⟩,⟨Z1370,(R (R (R Z5281 u56 56) u102 102) u120 120),Z1370,Z1370⟩,⟨(R Z2238 u108 108),Z6148,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),Z7010,(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4515,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1531 93),Z5442,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6332 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3393,Z7218,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3682,(R (R Z7445 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1025,(R (R Z4998 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u44 Z1827 44),(R (R Z5634 u56 56) u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u8 Z306 8),Z3890,Z7644,(R u8 Z306 8)⟩,⟨(R u8 Z1204 8),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5976,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u113 Z2933 113),Z6840,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z509,Z4322,Z509,Z509⟩,⟨(R Z1409 u92 92),(R (R Z5328 u20 20) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u44 Z2265 44) u60 60),(R Z6192 u92 92),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3216,Z7067,Z3216,Z3216⟩⟩,⟨⟨(R Z695 u16 16),Z4588,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1582 93),(R Z5480 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6362,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3456,(R (R Z7304 u16 16) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3528,Z7376,(R u1 Z15 1)⟩,⟨(R Z774 u80 80),(R (R Z4693 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z5527 u87 87),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,⟨(R u113 Z2512 113),Z6444,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z175,Z3762,(R (R Z7474 u16 16) u80 80),Z175⟩,⟨Z1098,Z5061,Z1098,Z1098⟩,⟨Z1860,(R (R Z5694 u56 56) u120 120),Z1860,Z1860⟩,⟨Z2670,Z6721,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z369 8),(R (R Z4108 u56 56) u120 120),(R Z7697 u92 92),(R u8 Z369 8)⟩,⟨Z1307,Z5216,Z1307,Z1307⟩,⟨Z2171,Z6056,Z2171,Z2171⟩,⟨Z3012,Z6912,Z3012,Z3012⟩⟩,⟨⟨Z548,(R (R (R Z4407 u56 56) u87 87) u120 120),Z548,Z548⟩,⟨(R u93 Z1484 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6260,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3289 u56 56) u60 60),Z7114,(R (R Z3289 u56 56) u60 60),(R (R Z3289 u56 56) u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R (R Z7414 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z920,(R Z4928 u102 102),Z920,Z920⟩,⟨Z1736,(R Z5567 u87 87),Z1736,Z1736⟩,⟨(R u49 Z2528 49),(R Z6500 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z218,Z3823,(R Z7521 u92 92),Z218⟩,⟨Z1133,Z5096,Z1133,Z1133⟩,⟨Z1943,(R (R Z5743 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2753,(R (R Z6781 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z462,(R Z4199 u87 87),Z7747,Z462⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨(R u44 Z2199 44),Z6116,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3033 124),(R (R Z6944 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z568,Z4466,Z568,Z568⟩,⟨(R u29 Z1502 29),(R Z5418 u87 87),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3337,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R (R Z7432 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z970,(R (R Z4970 u87 87) u102 102),Z970,Z970⟩,⟨(R Z1813 u103 103),Z5603,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2576 49),Z6546,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3875,Z7602,Z281⟩,⟨Z1158,Z5131,Z1158,Z1158⟩,⟨(R u39 Z2032 39),(R (R Z5849 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6818 u92 92),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z496,(R Z4266 u20 20),Z496,Z496⟩,⟨Z1377,Z5298,Z1377,Z1377⟩,⟨(R u44 Z2243 44),Z6164,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7042 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R (R Z617 u80 80) u92 92) u108 108),Z4526,(R (R (R Z617 u80 80) u92 92) u108 108),(R (R (R Z617 u80 80) u92 92) u108 108)⟩,⟨Z1553,Z5454,Z1553,Z1553⟩,⟨(R u109 Z2412 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3410,(R Z7238 u92 92),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R (R Z7450 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1034,Z5007,Z1034,Z1034⟩,⟨Z1831,Z5646,Z1831,Z1831⟩,⟨(R u113 Z2615 113),Z6614,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u39 Z316 39),(R Z4058 u20 20),Z7654,(R u39 Z316 39)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5177,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u45 Z2089 45),Z5992,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2946,Z6848,Z2946,Z2946⟩⟩,⟨⟨Z513,Z4342,Z513,Z513⟩,⟨Z1414,(R (R Z5335 u20 20) u87 87),Z1414,Z1414⟩,⟨(R u45 Z2297 45),Z6202,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3237 u61 61),(R (R (R Z7071 u16 16) u80 80) u92 92),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4600 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1595 93),Z5494,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6384,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3463,Z7320,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,(R (R Z7401 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4706,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5535 u87 87),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6456,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z3767,(R (R Z7478 u16 16) u80 80),Z182⟩,⟨Z1107,(R (R Z5069 u56 56) u120 120),Z1107,Z1107⟩,⟨(R Z1868 u108 108),Z5710,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),Z6736,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4130,(R Z7706 u92 92),(R (R u8 Z377 8) u16 16)⟩,⟨Z1318,(R Z5223 u87 87),Z1318,Z1318⟩,⟨Z2182,Z6080,Z2182,Z2182⟩,⟨Z3018,Z6927,Z3018,Z3018⟩⟩,⟨⟨Z555,Z4430,Z555,Z555⟩,⟨(R u93 Z1489 93),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6280,Z2329,Z2329⟩,⟨(R u124 Z3309 124),Z7129,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,(R (R Z7419 u16 16) u80 80),(R u1 Z38 1)⟩,⟨Z927,(R Z4939 u20 20),Z927,Z927⟩,⟨(R Z1759 u102 102),(R Z5576 u87 87),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2532 49),(R Z6512 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,Z7552,(R u65 Z232 65)⟩,⟨Z1140,(R Z5103 u87 87),Z1140,Z1140⟩,⟨(R u39 Z1980 39),(R (R Z5770 u56 56) u120 120),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6785 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z473,(R Z4219 u102 102),Z7775,Z473⟩,⟨(R Z1357 u92 92),(R (R Z5254 u56 56) u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2209,Z6124,Z2209,Z2209⟩,⟨Z3044,Z6973,Z3044,Z3044⟩⟩,⟨⟨(R u44 Z575 44),Z4475,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1506 29),(R Z5426 u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3352,(R (R Z7196 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,(R (R (R Z7436 u16 16) u80 80) u92 92),(R u65 Z70 65)⟩,⟨(R Z985 u87 87),(R Z4978 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1818,Z5611,Z1818,Z1818⟩,⟨(R u49 Z2586 49),Z6556,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3879,(R Z7634 u92 92),(R (R Z296 u72 72) u102 102)⟩,⟨Z1167,(R Z5139 u102 102),Z1167,Z1167⟩,⟨Z2041,Z5874,Z2041,Z2041⟩,⟨(R (R (R Z2838 u87 87) u103 103) u120 120),Z6823,(R (R (R Z2838 u87 87) u103 103) u120 120),(R (R (R Z2838 u87 87) u103 103) u120 120)⟩⟩,⟨⟨Z501,(R Z4288 u20 20),Z501,Z501⟩,⟨Z1383,Z5306,Z1383,Z1383⟩,⟨(R u44 Z2249 44),(R (R Z6174 u16 16) u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u62 Z3175 62),Z7055,(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4535,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1557 29),(R (R Z5460 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,(R (R Z6345 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3422,(R (R Z7294 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3730,(R (R Z7455 u16 16) u80 80),(R u65 Z118 65)⟩,⟨(R Z1040 u92 92),(R Z5022 u102 102),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u44 Z1835 44),Z5658,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2628,Z6656,Z2628,Z2628⟩⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),Z4074,Z7663,(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5183 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u109 Z2110 109),Z6012,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z2963 62),Z6862,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z528,(R (R Z4356 u56 56) u120 120),Z528,Z528⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z5341 u20 20),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6218,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3246,(R (R Z7076 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z722,(R (R (R Z4608 u56 56) u102 102) u120 120),Z722,Z722⟩,⟨Z1628,Z5502,Z1628,Z1628⟩,⟨(R u49 Z2494 49),Z6396,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3488,Z7333,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3555,(R (R Z7406 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4906,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5544 u87 87),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),Z6464,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3774,(R (R Z7482 u16 16) u80 80),(R Z189 u72 72)⟩,⟨Z1114,(R (R Z5079 u20 20) u102 102),Z1114,Z1114⟩,⟨(R u45 Z1880 45),(R Z5720 u102 102),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),Z6752,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z429,Z4146,Z7733,Z429⟩,⟨Z1327,(R Z5230 u87 87),Z1327,Z1327⟩,⟨(R Z2186 u108 108),Z6096,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3023 u60 60),(R (R (R Z6935 u16 16) u80 80) u92 92),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z559,Z4442,Z559,Z559⟩,⟨(R u93 Z1493 93),(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),(R (R Z6294 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3319,Z7148,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R (R Z7423 u16 16) u80 80) u92 92),(R u1 Z42 1)⟩,⟨Z933,(R (R (R Z4948 u20 20) u56 56) u120 120),Z933,Z933⟩,⟨(R Z1763 u102 102),Z5587,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2552 113),(R Z6522 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3854,Z7576,(R u8 Z249 8)⟩,⟨Z1145,(R Z5110 u87 87),Z1145,Z1145⟩,⟨(R u39 Z1989 39),(R Z5796 u102 102),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z6790 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z481,(R (R Z4237 u56 56) u120 120),Z7803,Z481⟩,⟨Z1362,Z5261,Z1362,Z1362⟩,⟨Z2233,Z6132,Z2233,Z2233⟩,⟨(R u124 Z3080 124),(R Z6982 u92 92),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u44 Z585 44),(R (R Z4498 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5433,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6320 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3361,(R (R Z7200 u16 16) u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3671,(R (R (R Z7441 u16 16) u80 80) u92 92),(R u1 Z90 1)⟩,⟨Z1018,(R Z4993 u102 102),Z1018,Z1018⟩,⟨Z1822,(R Z5620 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2591 49),Z6572,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,Z3883,(R Z7640 u92 92),Z300⟩,⟨Z1172,Z5147,Z1172,Z1172⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5964,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R Z2916 u61 61),(R Z6836 u92 92),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z505,(R (R (R Z4300 u20 20) u56 56) u120 120),Z505,Z505⟩,⟨Z1403,(R Z5316 u20 20),Z1403,Z1403⟩,⟨(R u44 Z2257 44),Z6184,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7059,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4551,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5474 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2459 u16 16),Z6354,(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3451,(R (R Z7298 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R (R Z7459 u16 16) u80 80),(R u65 Z128 65)⟩,⟨(R u29 Z1056 29),Z5042,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1845,(R (R Z5668 u56 56) u120 120),Z1845,Z1845⟩,⟨(R (R Z2652 u20 20) u60 60),Z6676,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4087 u102 102),Z7681,(R u8 Z354 8)⟩,⟨(R u29 Z1266 29),(R Z5195 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2133,Z6028,Z2133,Z2133⟩,⟨(R u124 Z2975 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z537,(R Z4374 u87 87),Z537,Z537⟩,⟨(R u29 Z1469 29),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3260,(R (R Z7080 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4659 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1632 u16 16),(R Z5516 u87 87),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2502 49),Z6412,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3496,Z7342,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z7369,(R u1 Z9 1)⟩,⟨(R Z771 u80 80),(R (R Z4680 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z5523 u87 87) u102 102),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,⟨(R u113 Z2509 113),Z6432,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z148 8),Z3758,(R (R Z7465 u16 16) u80 80),(R u8 Z148 8)⟩,⟨(R Z1091 u87 87),(R Z5057 u20 20),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1854,(R Z5679 u102 102),Z1854,Z1854⟩,⟨Z2664,(R (R Z6716 u16 16) u80 80),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4105 u56 56) u120 120),(R Z7692 u92 92),(R u8 Z363 8)⟩,⟨(R u93 Z1287 93),(R Z5208 u87 87),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R (R Z6044 u16 16) u80 80),Z2156,Z2156⟩,⟨(R Z2997 u126 126),Z6901,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z545,(R Z4394 u87 87),Z545,Z545⟩,⟨(R u29 Z1477 29),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),(R Z6250 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 Z3268 62),Z7110,(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R (R Z7411 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),(R (R Z4917 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1733,(R (R Z5554 u87 87) u102 102),Z1733,Z1733⟩,⟨(R u49 Z2525 49),Z6488,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z3800,Z7492,Z194⟩,⟨Z1122,(R Z5088 u87 87),Z1122,Z1122⟩,⟨Z1936,Z5737,Z1936,Z1936⟩,⟨Z2744,Z6771,Z2744,Z2744⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4175 u56 56) u120 120),Z7743,(R u65 Z447 65)⟩,⟨Z1341,(R Z5238 u102 102),Z1341,Z1341⟩,⟨(R u44 Z2194 44),(R (R Z6110 u16 16) u80 80),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u124 Z3030 124),(R (R Z6941 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z564,(R (R Z4453 u56 56) u120 120),Z564,Z564⟩,⟨(R u93 Z1499 93),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z6302 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,(R (R Z7188 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,(R (R Z7429 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R Z958 u20 20),(R (R Z4962 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1800,(R Z5599 u102 102),Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z6536,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3868,Z7589,(R u8 Z262 8)⟩,⟨Z1153,Z5122,Z1153,Z1153⟩,⟨(R u39 Z2002 39),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u39 Z2804 39),Z6806,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z491,Z4251,Z491,Z491⟩,⟨Z1374,Z5292,Z1374,Z1374⟩,⟨(R Z2239 u108 108),Z6152,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),Z7011,(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R (R Z614 u80 80) u92 92) u108 108),Z4516,(R (R (R Z614 u80 80) u92 92) u108 108),(R (R (R Z614 u80 80) u92 92) u108 108)⟩,⟨(R u93 Z1532 93),Z5449,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),(R (R Z6336 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3395,(R Z7227 u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3684,(R (R Z7447 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1027,Z5002,Z1027,Z1027⟩,⟨Z1828,Z5638,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4050,Z7646,(R u8 Z308 8)⟩,⟨(R u8 Z1209 8),(R Z5164 u102 102),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),Z5980,(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u113 Z2934 113),Z6842,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z510,Z4327,Z510,Z510⟩,⟨(R Z1410 u92 92),(R (R Z5329 u20 20) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6194,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R Z3233 u61 61),(R (R Z7068 u16 16) u80 80),(R Z3233 u61 61),(R Z3233 u61 61)⟩⟩,⟨⟨Z696,(R Z4594 u102 102),Z696,Z696⟩,⟨(R u93 Z1583 93),Z5489,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6364,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3458,(R (R Z7305 u16 16) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3531,(R (R Z7398 u16 16) u80 80),(R u1 Z16 1)⟩,⟨Z776,(R (R Z4694 u56 56) u120 120),Z776,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6450 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z3763,(R (R Z7475 u16 16) u80 80),Z176⟩,⟨Z1102,Z5062,Z1102,Z1102⟩,⟨Z1863,(R (R Z5698 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u124 Z2674 124),Z6723,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u8 Z372 8),Z4118,(R Z7699 u92 92),(R u8 Z372 8)⟩,⟨Z1309,Z5217,Z1309,Z1309⟩,⟨Z2172,(R Z6060 u92 92),Z2172,Z2172⟩,⟨Z3015,(R (R Z6917 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z550,(R (R (R Z4408 u56 56) u87 87) u120 120),Z550,Z550⟩,⟨(R u93 Z1485 93),(R (R Z5373 u20 20) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6264,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3296 124),Z7115,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7415 u16 16) u80 80),Z35⟩,⟨Z922,Z4931,Z922,Z922⟩,⟨Z1737,(R (R (R Z5568 u56 56) u87 87) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2529 49),(R Z6502 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,Z7530,(R u65 Z221 65)⟩,⟨Z1134,Z5097,Z1134,Z1134⟩,⟨Z1946,Z5746,Z1946,Z1946⟩,⟨(R u62 Z2754 62),(R (R (R Z6782 u16 16) u80 80) u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z465,Z4202,Z7767,Z465⟩,⟨(R Z1354 u92 92),(R (R Z5243 u56 56) u120 120),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2204,Z6118,Z2204,Z2204⟩,⟨(R u124 Z3034 124),(R (R Z6945 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u44 Z569 44),Z4467,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1503 29),(R Z5419 u87 87),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3339,(R (R Z7192 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R (R Z7433 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z971,(R Z4973 u87 87),Z971,Z971⟩,⟨(R Z1814 u103 103),(R (R Z5604 u56 56) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2577 49),Z6548,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z290,Z3876,Z7606,Z290⟩,⟨Z1160,Z5133,Z1160,Z1160⟩,⟨(R u39 (R u8 Z2034 8) 39),(R (R Z5853 u56 56) u120 120),(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R (R Z2835 u87 87) u120 120),Z6819,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z497,(R Z4270 u20 20),Z497,Z497⟩,⟨Z1380,(R (R Z5299 u56 56) u120 120),Z1380,Z1380⟩,⟨(R u44 Z2244 44),Z6170,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7048,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z618,Z4527,Z618,Z618⟩,⟨(R u29 Z1554 29),Z5457,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),(R (R Z6341 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3412,(R Z7239 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R Z7451 u16 16) u80 80),(R u65 Z115 65)⟩,⟨(R Z1036 u92 92),(R (R Z5008 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u44 Z1832 44),(R (R Z5649 u56 56) u120 120),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),Z6616,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u39 Z320 39),Z4062,Z7658,(R u39 Z320 39)⟩,⟨(R (R (R Z1250 u72 72) u87 87) u120 120),Z5178,(R (R (R Z1250 u72 72) u87 87) u120 120),(R (R (R Z1250 u72 72) u87 87) u120 120)⟩,⟨(R u45 Z2090 45),Z5996,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u62 Z2952 62),Z6850,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z518,Z4350,Z518,Z518⟩,⟨Z1416,(R (R (R (R Z5336 u20 20) u56 56) u87 87) u120 120),Z1416,Z1416⟩,⟨(R u45 Z2299 45),Z6204,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3242,(R (R Z7072 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R Z719 u80 80),(R (R (R Z4605 u56 56) u102 102) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,(R (R Z5495 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u49 Z2490 49),Z6386,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,Z7322,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R (R Z7402 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4718 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5537 u87 87),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6458,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z183,Z3769,(R (R Z7479 u16 16) u80 80),Z183⟩,⟨Z1108,(R Z5073 u20 20),Z1108,Z1108⟩,⟨(R Z1869 u108 108),Z5712,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2688 49),Z6744,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4134 u87 87),(R Z7707 u92 92),(R (R u8 Z378 8) u16 16)⟩,⟨Z1321,(R Z5224 u87 87),Z1321,Z1321⟩,⟨(R Z2183 u108 108),Z6084,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3019,(R (R Z6932 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z556,Z4431,Z556,Z556⟩,⟨(R u93 Z1490 93),(R Z5381 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6284,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3314 u120 120) u126 126),Z7136,(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3596,(R (R Z7420 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z930,(R Z4940 u20 20),Z930,Z930⟩,⟨(R Z1760 u102 102),(R (R (R Z5577 u56 56) u87 87) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2549 113),(R Z6516 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,Z7560,(R u65 Z233 65)⟩,⟨Z1142,(R (R Z5106 u87 87) u102 102),Z1142,Z1142⟩,⟨(R u39 Z1983 39),Z5778,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6787 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z475,Z4226,Z7783,Z475⟩,⟨Z1358,Z5257,Z1358,Z1358⟩,⟨Z2215,(R Z6126 u92 92),Z2215,Z2215⟩,⟨Z3045,Z6974,Z3045,Z3045⟩⟩,⟨⟨Z579,Z4476,Z579,Z579⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R (R Z5427 u56 56) u87 87) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6316 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3355,(R (R Z7197 u16 16) u80 80),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R (R (R Z7438 u16 16) u80 80) u92 92),(R u65 Z71 65)⟩,⟨Z986,Z4981,Z986,Z986⟩,⟨Z1819,(R (R Z5613 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2588 49),Z6560,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3880,(R Z7635 u92 92),(R (R Z297 u72 72) u102 102)⟩,⟨Z1169,Z5141,Z1169,Z1169⟩,⟨(R u8 Z2043 8),Z5938,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R (R Z2839 u87 87) u103 103),Z6826,(R (R Z2839 u87 87) u103 103),(R (R Z2839 u87 87) u103 103)⟩⟩,⟨⟨Z502,(R Z4289 u20 20),Z502,Z502⟩,⟨Z1386,(R (R Z5309 u56 56) u120 120),Z1386,Z1386⟩,⟨(R u44 Z2251 44),(R (R Z6176 u16 16) u80 80),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u62 Z3176 62),Z7056,(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4538 u56 56) u120 120),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1564 29),Z5463,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u44 Z2440 44),(R (R Z6348 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3427,(R (R Z7295 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3732,(R (R Z7456 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z1041 u92 92),(R (R (R Z5025 u56 56) u102 102) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u44 Z1836 44),(R (R Z5659 u56 56) u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6660,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),Z4075,Z7673,(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨Z1254,Z5186,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6016,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u62 Z2964 62),Z6882,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z531,Z4367,Z531,Z531⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5342 u20 20),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u109 Z2313 109),Z6220,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3255,(R (R Z7077 u16 16) u80 80),Z3255,Z3255⟩⟩,⟨⟨Z724,(R Z4619 u102 102),Z724,Z724⟩,⟨(R Z1629 u16 16),(R (R Z5505 u56 56) u120 120),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2496 49),Z6402,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3489,Z7334,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R Z7407 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4907 u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R Z5545 u87 87),Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6472,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3793,(R (R Z7484 u16 16) u80 80),(R Z190 u72 72)⟩,⟨Z1116,(R Z5081 u20 20),Z1116,Z1116⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R (R Z5721 u56 56) u102 102) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2720 113),(R (R Z6764 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4155 u102 102),Z7735,(R u65 Z434 65)⟩,⟨Z1328,(R (R (R Z5231 u56 56) u87 87) u120 120),Z1328,Z1328⟩,⟨Z2187,Z6102,Z2187,Z2187⟩,⟨(R Z3024 u60 60),(R (R Z6936 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z560,Z4447,Z560,Z560⟩,⟨(R u93 Z1495 93),(R (R Z5389 u20 20) u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z6296 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,Z7150,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R (R Z7424 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z934,(R Z4951 u20 20),Z934,Z934⟩,⟨Z1765,Z5588,Z1765,Z1765⟩,⟨(R u113 Z2553 113),(R Z6524 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z251 8),Z3855,Z7577,(R u8 Z251 8)⟩,⟨Z1146,(R (R (R Z5111 u56 56) u87 87) u120 120),Z1146,Z1146⟩,⟨(R u39 Z1996 39),(R (R (R Z5798 u56 56) u102 102) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2787,(R (R Z6791 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z483,(R (R Z4238 u56 56) u120 120),Z7804,Z483⟩,⟨Z1365,(R (R Z5264 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2235,Z6134,Z2235,Z2235⟩,⟨(R u124 Z3083 124),(R Z6984 u92 92),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4499 u56 56) u120 120),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1527 93),Z5436,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3366,(R (R Z7201 u16 16) u80 80),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3675,(R (R (R Z7442 u16 16) u80 80) u92 92),(R u1 Z91 1)⟩,⟨Z1019,Z4995,Z1019,Z1019⟩,⟨(R u44 Z1823 44),(R (R (R Z5621 u56 56) u102 102) u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u113 Z2602 113),Z6580,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3884,(R Z7641 u92 92),(R u8 Z302 8)⟩,⟨Z1173,Z5150,Z1173,Z1173⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5968,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u113 Z2921 113),(R Z6837 u92 92),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z506,(R Z4314 u87 87),Z506,Z506⟩,⟨Z1406,(R Z5317 u20 20),Z1406,Z1406⟩,⟨(R u44 Z2260 44),Z6186,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7060,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4568,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5475 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2469,Z6356,Z2469,Z2469⟩,⟨Z3452,(R (R Z7299 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R (R Z7460 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z1065,(R (R Z5043 u56 56) u120 120),Z1065,Z1065⟩,⟨Z1847,Z5671,Z1847,Z1847⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6680,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u8 Z356 8),Z4094,Z7686,(R u8 Z356 8)⟩,⟨(R u29 Z1267 29),(R Z5196 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z6030,Z2136,Z2136⟩,⟨(R u124 Z2976 124),Z6891,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z539,(R Z4378 u87 87),Z539,Z539⟩,⟨(R u29 Z1470 29),(R Z5352 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2317 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3261,(R (R Z7081 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4660 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1641,(R (R (R Z5517 u56 56) u87 87) u120 120),Z1641,Z1641⟩,⟨(R u49 Z2505 49),Z6416,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7345 u92 92),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37098 ok37098)
