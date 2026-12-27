import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046986878) (lf 57349) (lf 57349)) (node (lf 130853629149326) (lf 1117024659587399710) (lf 130853629149326) (lf 130853629149326)) (node (lf 12544308438262509879316) (lf 1107970729880502284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204310192311) (lf 118756651892748) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 110512261111941) (lf 1144019869408149568) (lf 110512261111941) (lf 110512261111941)) (node (lf 864792845495992488) (lf 1080959579623637036) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369933) (lf 137999715450916) (lf 8389369933) (lf 8389369933)) (node (lf 16712081633) (lf 7305649325995941199894) (lf 16712081633) (lf 16712081633))) (node (node (lf 3691241495) (lf 139649520484396) (lf 3691241495) (lf 3691241495)) (node (lf 1581121) (lf 8265060184905422045248) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 138001998348358) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 14495907878) (lf 3350935) (lf 3350935))) (node (node (lf 88858040197222780681601030) (lf 1966158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 698136016694919176) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735787) (lf 135250333057128) (lf 140203907735787) (lf 140203907735787)) (node (lf 3309941) (lf 9076861041537218084932) (lf 3309941) (lf 3309941)))) (node (node (node (lf 7158066364012550996100) (lf 900827139132686376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 9150368779262130241576) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 118757658837006) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130745) (lf 8707601871202370748430) (lf 16712130745) (lf 16712130745))) (node (node (lf 13758472331) (lf 16107724884) (lf 13758472331) (lf 13758472331)) (node (lf 1548443) (lf 7896026214343152943150) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1130534359360454692) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 882795691481808932) (lf 3449251) (lf 3449251))) (node (node (lf 963870386419851398) (lf 12080234548) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1614019) (lf 1144046259633373248) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 138001863278660) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 130856380121126) (lf 3293511) (lf 3293511))) (node (node (lf 101716168319113) (lf 136354475212896) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 1130511267736879112) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577896691) (lf 7305577260705321746440) (lf 16577896691) (lf 16577896691)) (node (lf 3359103) (lf 135254426697832) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 1008900885470511148) (lf 11074117765) (lf 11074117765)) (node (lf 134702591025301) (lf 7527172394363048755240) (lf 134702591025301) (lf 134702591025301)) (node (lf 136354006221000) (lf 1130511268542185492) (lf 136354006221000) (lf 136354006221000)) (node (lf 2072701) (lf 118756785913870) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 123155906297886) (lf 11745222795) (lf 11745222795)) (node (lf 8389140541) (lf 1080981569990737966) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 10402725926) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 1098968476816900132) (lf 3359007) (lf 3359007))) (node (node (lf 10671546511) (lf 138550679928886) (lf 10671546511) (lf 10671546511)) (node (lf 1026932878448541828) (lf 1144026463994495052) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772246187) (lf 108862053875782) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 129749620490288) (lf 3490135) (lf 3490135))) (node (node (lf 24741897609229) (lf 6420241643651337650206) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139655) (lf 1130537656016338952) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905641205941) (lf 1062950676256882696) (lf 136905641205941) (lf 136905641205941)) (lf 12080021539))) (node (node (node (lf 4765048839) (lf 819754099167117364) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669463) (lf 131952670261288) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 85222217875478) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 1098959680723877908) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10134659219) (lf 16107503656) (lf 10134659219) (lf 10134659219)) (node (lf 4228309023) (lf 1080987067951611956) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 10402529328) (lf 1990891) (lf 1990891)) (node (lf 3375405) (lf 90166933454884) (lf 3375405) (lf 3375405))) (node (node (lf 88255274414891845003001860) (lf 123158724870216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 1117015860944044116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507057627309) (lf 138005084799056) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309923) (lf 135254427238518) (lf 3309923) (lf 3309923))) (node (node (lf 1062952877763674252) (lf 1080963976730689566) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513254010252525640) (lf 882790748511567884) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 113039213253971786519593014) (lf 828743704692031500) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 688195)))) (node (node (node (node (lf 155659) (lf 810737553727979550) (lf 155659) (lf 155659)) (node (lf 26941189365801) (lf 7527046293573482151976) (lf 26941189365801) (lf 26941189365801)) (node (lf 65426781003847) (lf 1130493675953225742) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968232630) (lf 828743704826249230) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 9597722763) (lf 109964249645128) (lf 9597722763) (lf 9597722763)) (node (lf 1116998273120764072) (lf 7527172396562072010796) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 138553499295948) (lf 138001058660388) (lf 138553499295948) (lf 138553499295948)) (node (lf 1144052860462170304) (lf 82466593619990) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 84023517546408279781031942) (lf 112161863598126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028272) (lf 1116998268757852224) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820014244) (lf 16845832296) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3506497) (lf 12348686374) (lf 3506497) (lf 3506497))) (node (node (lf 88859811120685952352403462) (lf 14362001492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303624) (lf 698140414741495816) (lf 118760746303624) (lf 118760746303624)) (node (lf 140203907735727) (lf 1130537662727225452) (lf 140203907735727) (lf 140203907735727)) (node (lf 3342711) (lf 118760544206918) (lf 3342711) (lf 3342711)))) (node (node (node (lf 2483101701) (lf 1116999921246863400) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 810740297540993064) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 137998239596558) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905641107641) (lf 78070694592526) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 112711552835717) (lf 138554572824700) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564827) (lf 7527172397661583638574) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 10402267174) (lf 17114587295) (lf 17114587295)) (node (lf 3178761) (lf 90166933110820) (lf 3178761) (lf 3178761))) (node (node (lf 18790662164) (lf 16107601972) (lf 18790662164) (lf 18790662164)) (node (lf 1613893) (lf 918844280784126024) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 107762542248004) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3359055) (lf 12348686384) (lf 3359055) (lf 3359055))) (node (node (lf 101166412497032) (lf 16913399932) (lf 101166412497032) (lf 101166412497032)) (node (lf 130305886871749) (lf 85221278613512) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 828752500516749320) (lf 2007157) (lf 2007157)) (node (lf 3506559) (lf 9076897092324469669996) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221798021) (lf 1116987276527599660) (lf 13221798021) (lf 13221798021)) (node (lf 9002857885867424759972) (lf 8265042157312772997160) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 761939) (lf 137998642053140) (lf 761939) (lf 761939)) (node (lf 14020088513050138345532) (lf 1108004265119367182) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 96217938911371) (lf 139648580960286) (lf 96217938911371) (lf 96217938911371)) (node (lf 12953559221) (lf 9372062977818008420398) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 130852286480422) (lf 843843) (lf 843843)) (node (lf 3490079) (lf 101166076461092) (lf 3490079) (lf 3490079))) (node (node (lf 1581215) (lf 12885540928) (lf 1581215) (lf 1581215)) (node (lf 47834057990151) (lf 1135039061183922252) (lf 47834057990151) (lf 47834057990151)) (node (lf 68726792429613) (lf 1130534361642156102) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440987) (lf 130856380121136) (lf 3440987) (lf 3440987))) (node (node (lf 59926672416781) (lf 7895990176750040891422) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028331806735) (lf 1130481581190922252) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135043461982863540) (lf 882780300735184904) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 12214362166))) (node (node (node (lf 10134610055) (lf 1116991674574110772) (lf 10134610055) (lf 10134610055)) (node (lf 1107986675685277846) (lf 1144006672785244200) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1728715) (lf 891797948437413910) (lf 1728715) (lf 1728715)) (node (lf 17114833089) (lf 118759605043220) (lf 17114833089) (lf 17114833089))) (node (node (lf 7748434236364146507923) (lf 95669054717996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341855) (lf 8265006136212335362102) (lf 8523341855) (lf 8523341855)) (node (lf 8929278100447367282850) (lf 10402725936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 1107975676206120996) (lf 3506479) (lf 3506479))) (node (node (lf 99517145063557) (lf 139651399532616) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729259987013) (lf 9371954913417183887446) (lf 57729259987013) (lf 57729259987013)) (node (lf 139104127393965) (lf 129756868862060) (lf 139104127393965) (lf 139104127393965)) (node (lf 3228009) (lf 1099008063799459948) (lf 3228009) (lf 3228009))) (node (node (lf 26941189349415) (lf 918821190637289502) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839167571) (lf 85221547048972) (lf 5839167571) (lf 5839167571)) (node (lf 136905775538359) (lf 738667310071709708) (lf 136905775538359) (lf 136905775538359)) (lf 15033720928)))) (node (node (node (node (lf 1335429) (lf 107212987547678) (lf 1335429) (lf 1335429)) (node (lf 1369121227842879528) (lf 6715398561528040243240) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 12618104422856248672326) (lf 137998239137806) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 972859992413749262) (lf 2039929) (lf 2039929))) (node (node (lf 13624500363) (lf 112163272900684) (lf 13624500363) (lf 13624500363)) (node (lf 1007677) (lf 9150503889449974857772) (lf 1007677) (lf 1007677)) (node (lf 8523620447) (lf 1130512369127571492) (lf 8523620447) (lf 8523620447)) (node (lf 1135043461647171776) (lf 118757322522646) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 100615985488007) (lf 123156980039726) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559225) (lf 1116998268757901376) (lf 12953559225) (lf 12953559225)) (node (lf 7047274567) (lf 138004682702958) (lf 7047274567) (lf 7047274567)) (node (lf 3195205) (lf 107757508788262) (lf 3195205) (lf 3195205))) (node (node (lf 57727112241189) (lf 16912449620) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772262603) (lf 85221278269448) (lf 15772262603) (lf 15772262603)) (node (lf 9372026984762366017710) (lf 1108016360619688046) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3219847) (lf 129756868477008) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 810742501865848876) (lf 4630618117) (lf 4630618117)) (node (lf 101716973740197) (lf 819747496795750440) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571222) (lf 1107970730014720014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 118756785651726) (lf 1024123) (lf 1024123))) (node (node (lf 43432789794827) (lf 98966650126366) (lf 43432789794827) (lf 43432789794827)) (node (lf 2056371) (lf 1080976072432517166) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 107762541953062) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326217) (lf 101166076002340) (lf 3326217) (lf 3326217))) (node (node (lf 253979) (lf 105565330604086) (lf 253979) (lf 253979)) (node (lf 97926681115941660810297348) (lf 1080981571735568456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757233557544) (lf 1071964473856475204) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3211601) (lf 134152767569968) (lf 3211601) (lf 3211601))) (node (node (lf 3154485291) (lf 139654889193596) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 138003205914632) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528306044981) (lf 101164196872200) (lf 66528306044981) (lf 66528306044981)) (lf 10603749406))) (node (node (node (lf 1543577607) (lf 819750800632234030) (lf 1543577607) (lf 1543577607)) (node (lf 9002857885867424645268) (lf 9371846801737359360040) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1007711) (lf 1062934734143586324) (lf 1007711) (lf 1007711)) (node (lf 16980484317) (lf 828752501322055700) (lf 16980484317) (lf 16980484317))) (node (node (lf 1171597) (lf 100066832859176) (lf 1171597) (lf 1171597)) (node (lf 16980091053) (lf 7896071253637961613364) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 135250333057062) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 972885282657959972) (lf 3227941) (lf 3227941))) (node (node (lf 303139) (lf 16107700288) (lf 303139) (lf 303139)) (node (lf 98531217821735768159698950) (lf 138546787287118) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507057873069) (lf 14496784464) (lf 132507057873069) (lf 132507057873069)) (node (lf 3375457) (lf 134148204068912) (lf 3375457) (lf 3375457))) (node (node (lf 90673421238059478307651596) (lf 7084360459103108497438) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100949364644900102929465414) (lf 738675560435449868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023543) (lf 118756383260680) (lf 2023543) (lf 2023543)) (lf 13087801408))) (node (node (node (lf 1122313) (lf 1135014320695902262) (lf 1122313) (lf 1122313)) (node (lf 101717107974313) (lf 9298167911833444024360) (lf 101717107974313) (lf 101717107974313)) (node (lf 1663131) (lf 138003206029334) (lf 1663131) (lf 1663131)) (node (lf 17114734817) (lf 891794095449096212) (lf 17114734817) (lf 17114734817))) (node (node (lf 98966046916740) (lf 112161729380396) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114341567) (lf 8265060179407863906358) (lf 17114341567) (lf 17114341567)) (node (lf 7047258181) (lf 130852286480432) (lf 7047258181) (lf 7047258181)) (node (lf 3391797) (lf 1108004266595762212) (lf 3391797) (lf 3391797))) (node (node (lf 125906229502117) (lf 123158993305676) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 9298276029010826690656) (lf 57729259986953) (lf 57729259986953)) (node (lf 9298240007368015970476) (lf 138005085618292) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195245) (lf 891820485338775620) (lf 3195245) (lf 3195245))) (node (node (lf 25841409253391) (lf 963857187447881758) (lf 25841409253391) (lf 25841409253391)) (node (lf 16309182611) (lf 85221547245580) (lf 16309182611) (lf 16309182611)) (node (lf 136905775440087) (lf 76971183046668) (lf 136905775440087) (lf 136905775440087)) (lf 1966147)))) (node (node (node (node (lf 1335431) (lf 774711505823563816) (lf 1335431) (lf 1335431)) (node (lf 3691421747) (lf 783718699374067752) (lf 3691421747) (lf 3691421747)) (node (lf 122610110881991) (lf 891797947900542990) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307144808) (lf 7305649321597894688782) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 9887797121270128132100) (lf 1144026468625399884) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 94905178124558540946620442) (lf 9372062976718496792620) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 137999715991588) (lf 6376054815) (lf 6376054815)) (node (lf 3219847) (lf 118757322981398) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 139649654702126) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 565315) (lf 9371909865326282195008) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 891820483057057819) (lf 7986798663) (lf 7986798663)) (node (lf 3162439) (lf 14496170022) (lf 3162439) (lf 3162439))) (node (node (lf 26940786647049) (lf 136353804124246) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710789) (lf 101165472743432) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 972854494452875272) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3441021) (lf 129749620686928) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 900827139401121836) (lf 10000343173) (lf 10000343173)) (node (lf 103916265447573) (lf 8265006128515753967656) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709622509769) (lf 137998641709076) (lf 123709622509769) (lf 123709622509769)) (node (lf 2072827) (lf 1098979473678565390) (lf 2072827) (lf 2072827))) (node (node (lf 9961593097067773902854) (lf 112160789856286) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9224227824150015983770) (lf 963865983540903982) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556802128) (lf 10402529318) (lf 193520556802128) (lf 193520556802128)) (node (lf 3211535) (lf 118758262046756) (lf 3211535) (lf 3211535))) (node (node (lf 1302559) (lf 117659958689846) (lf 1302559) (lf 1302559)) (node (lf 1026932878649893058) (lf 112155823816780) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15906726091) (lf 108862053679174) (lf 15906726091) (lf 15906726091)) (node (lf 3424597) (lf 118760543928368) (lf 3424597) (lf 3424597))) (node (node (lf 11745452171) (lf 7379454321087469649950) (lf 11745452171) (lf 11745452171)) (node (lf 1062962225558880396) (lf 1130533257969762312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 112434528969722038816768052) (lf 118756382998536) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 11544059948))) (node (node (node (lf 2617368583) (lf 95668451000366) (lf 2617368583) (lf 2617368583)) (node (lf 11437512784544503578646) (lf 9150503887250951602216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810643) (lf 1130538756333289492) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902398014) (lf 101165002178580) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1204243) (lf 11274928168) (lf 1204243) (lf 1204243)) (node (lf 4362592303) (lf 1135006070466002996) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 107762541953072) (lf 1925351) (lf 1925351)) (node (lf 3227943) (lf 891802893152731172) (lf 3227943) (lf 3227943))) (node (node (lf 1466531) (lf 112163608428616) (lf 1466531) (lf 1466531)) (node (lf 127008023044231) (lf 131956428505166) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823949) (lf 129752774836304) (lf 132507057823949) (lf 132507057823949)) (node (lf 3514795) (lf 14497022032) (lf 3514795) (lf 3514795))) (node (node (lf 130303739076749) (lf 9150395795362336374814) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 85221546786828) (lf 53331750412365) (lf 53331750412365)) (node (lf 66528440148023) (lf 1108004264716713992) (lf 66528440148023) (lf 66528440148023)) (lf 1335374))) (node (node (node (lf 11342520455) (lf 105564055699520) (lf 11342520455) (lf 11342520455)) (node (lf 136901614297257) (lf 9372080988917983051816) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321741) (lf 1130534358420930582) (lf 6510321741) (lf 6510321741)) (node (lf 16980582625) (lf 1098959680724336660) (lf 16980582625) (lf 16980582625))) (node (node (lf 12080816260) (lf 123156845821996) (lf 12080816260) (lf 12080816260)) (node (lf 12819226783) (lf 1080981570527608886) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 135250333057072) (lf 7852564549) (lf 7852564549)) (node (lf 3359035) (lf 9076861023945032040484) (lf 3359035) (lf 3359035))) (node (node (lf 8412490009117514285188) (lf 139651667968076) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874249) (lf 10402881584) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826438324303) (lf 130852286480488) (lf 69826438324303) (lf 69826438324303)) (node (lf 3244399) (lf 1071964470836330564) (lf 3244399) (lf 3244399))) (node (node (lf 91277957943850287122169870) (lf 1134993975838146590) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 51132995510293) (lf 1071941932861472780) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204310421687) (lf 1098979473544347660) (lf 140204310421687) (lf 140204310421687)) (lf 16644595832))))) (node (node (node (node (node (lf 90117) (lf 17046683715) (lf 90117) (lf 90117)) (node (lf 1071961176664260750) (lf 1144046257351671838) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308434414017740820) (lf 1130538755796418572) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 135805189939383) (lf 1062968268711362572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 13490266249) (lf 918844286085726280) (lf 13490266249) (lf 13490266249)) (node (lf 1116998273120780468) (lf 7084360466799689891884) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305037) (lf 90170355744804) (lf 15101305037) (lf 15101305037)) (node (lf 16712081601) (lf 738672807629848598) (lf 16712081601) (lf 16712081601))) (node (node (lf 5838725143) (lf 98967723868206) (lf 5838725143) (lf 5838725143)) (node (lf 1441187619047702576) (lf 1080976073640476736) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547845) (lf 16845832272) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 6979715110) (lf 3375425) (lf 3375425))) (node (node (lf 88859811120685952419553314) (lf 16643981390) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 118760746303684) (lf 1130481580922486792) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507192090799) (lf 138005219033192) (lf 132507192090799) (lf 132507192090799)) (node (lf 3162487) (lf 118760544010310) (lf 3162487) (lf 3162487)))) (node (node (node (lf 1089541) (lf 918841537642201128) (lf 1089541) (lf 1089541)) (node (lf 16308953267) (lf 9297942731852075089960) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 118756786266126) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775325369) (lf 9002749776382260445198) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11610988677) (lf 136350381572180) (lf 11610988677) (lf 11610988677)) (node (lf 2056381) (lf 9371765740242601426990) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1130537657895387172) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 891802890870767652) (lf 3482023) (lf 3482023))) (node (node (lf 7896026205551422750854) (lf 12080283700) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1630403) (lf 9298276011418640646208) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 118760409694235) (lf 16577781959) (lf 16577781959)) (node (lf 3342663) (lf 129749620686886) (lf 3342663) (lf 3342663))) (node (node (lf 101166412497032) (lf 138553498501216) (lf 101166412497032) (lf 101166412497032)) (node (lf 59928551661581) (lf 891787497707888648) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 666607517010395144) (lf 16443662547) (lf 16443662547)) (node (lf 3383707) (lf 1108015265201700972) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 1008913530458210348) (lf 13221601413) (lf 13221601413)) (node (lf 103915996881045) (lf 900812289685913640) (lf 103915996881045) (lf 103915996881045)) (node (lf 1117015867454570696) (lf 891797948303196180) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 14020088513050675347548) (lf 1071934784022380558) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671480967) (lf 16107421726) (lf 10671480967) (lf 10671480967)) (node (lf 4094074925) (lf 9150548926545760272430) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 16845176870) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 1107975676205858852) (lf 3408159) (lf 3408159))) (node (node (lf 14966579351) (lf 139650191573046) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1135019264605585484) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 138001997692998) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3539287) (lf 130849266335792) (lf 3539287) (lf 3539287))) (node (node (lf 26941055082509) (lf 7084324430306089467934) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806791) (lf 1107970729612066824) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104664461493) (lf 7305793433487435923464) (lf 139104664461493) (lf 139104664461493)) (lf 12080930868))) (node (node (node (lf 9597689991) (lf 864790095440904244) (lf 9597689991) (lf 9597689991)) (node (lf 855785096552530070) (lf 1008898681950863400) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1827019) (lf 137998776008726) (lf 1827019) (lf 1827019)) (node (lf 17114833145) (lf 882806691967041556) (lf 17114833145) (lf 17114833145))) (node (node (lf 14161191059) (lf 136350717116456) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 9150593965840568942644) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 16844980272) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 1062939679261327396) (lf 3391789) (lf 3391789))) (node (node (lf 99517413531813) (lf 16107765832) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 1135030259721961556) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127590605) (lf 138005219033168) (lf 139104127590605) (lf 139104127590605)) (node (lf 3342691) (lf 129754720993384) (lf 3342691) (lf 3342691))) (node (node (lf 8707709974640019669132) (lf 9150404802561591132190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1513262256791076936) (lf 1130511268005314572) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 113038991888536552793096246) (lf 738667307253137420) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 1597524)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864780749256523806) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 35737416622125) (lf 8264916056523206393896) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 85221680922638) (lf 47834326425623) (lf 47834326425623)) (node (lf 9150697582724241866934) (lf 9002677718788222386190) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476770955) (lf 131954818703432) (lf 11476770955) (lf 11476770955)) (node (lf 516157) (lf 7896107278036934131756) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 882795697320525860) (lf 1826911) (lf 1826911)) (node (lf 1144052860462039232) (lf 891795194289373206) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 100615985488019) (lf 11677581358) (lf 100615985488019) (lf 100615985488019)) (node (lf 175926223011888) (lf 1144019866924728384) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892455) (lf 129754721378412) (lf 1892455) (lf 1892455)) (node (lf 3522881) (lf 14497021990) (lf 3522881) (lf 3522881))) (node (node (lf 1384489) (lf 15033172052) (lf 1384489) (lf 1384489)) (node (lf 118760746287240) (lf 1130485978969063432) (lf 118760746287240) (lf 118760746287240)) (node (lf 140203773485231) (lf 1108015258624950299) (lf 140203773485231) (lf 140203773485231)) (node (lf 3424633) (lf 1071975471858434118) (lf 3424633) (lf 3424633)))) (node (node (node (lf 4630585349) (lf 1135014319756378152) (lf 4630585349) (lf 4630585349)) (node (lf 64324987297813) (lf 9150395800859894513704) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 1062934733740933134) (lf 135804116066455) (lf 135804116066455)) (node (lf 16711884985) (lf 118756785569806) (lf 16711884985) (lf 16711884985))) (node (node (lf 918828891447050372) (lf 1135043456478969976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2056383) (lf 900815588220796974) (lf 2056383) (lf 2056383)) (node (lf 1144037465621446814) (lf 16844718118) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3211529) (lf 1062939679260983332) (lf 3211529) (lf 3211529))) (node (node (lf 18790662152) (lf 136351522422836) (lf 18790662152) (lf 18790662152)) (node (lf 46734412161093) (lf 1080976074177347656) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282128667113555558440) (lf 138001863475268) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408207) (lf 14497022000) (lf 3408207) (lf 3408207))) (node (node (lf 12349415560) (lf 17047617662) (lf 12349415560) (lf 12349415560)) (node (lf 112713566560397) (lf 137997836746760) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867123) (lf 738665111048454152) (lf 68727597867123) (lf 68727597867123)) (lf 3539327))) (node (node (node (lf 7231862348606289805445) (lf 1135001675037114412) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 9002857885867424759956) (lf 1080973873006575656) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007709) (lf 138003206012948) (lf 1007709) (lf 1007709)) (node (lf 16980549869) (lf 9076861011850404134926) (lf 16980549869) (lf 16980549869))) (node (node (lf 96217938911367) (lf 94569274638376) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953559213) (lf 7084369478396991160372) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 138004682096678) (lf 942147) (lf 942147)) (node (lf 3522847) (lf 1062950678135930916) (lf 3522847) (lf 3522847))) (node (node (lf 1843359) (lf 12885590080) (lf 1843359) (lf 1843359)) (node (lf 98530627489893313900199942) (lf 1144046260438679628) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 68726792233005) (lf 1130537660177088582) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473755) (lf 134154915053616) (lf 3473755) (lf 3473755))) (node (node (lf 33538124849165) (lf 1080959578684112926) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197556239) (lf 698139315498287116) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117027414004498612) (lf 891787498379329544) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 13087719478))) (node (node (node (lf 13355835527) (lf 1135006073083625524) (lf 13355835527) (lf 13355835527)) (node (lf 1107989974287310998) (lf 1080981569588084776) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 2056403) (lf 1130512368188047382) (lf 2056403) (lf 2056403)) (node (lf 17114800369) (lf 101165002719252) (lf 17114800369) (lf 17114800369))) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 1080969475899523126) (lf 12953575607) (lf 12953575607)) (node (lf 1876069) (lf 16845176880) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 118758262505508) (lf 3178801) (lf 3178801))) (node (node (lf 125906229469349) (lf 13690847308) (lf 125906229469349) (lf 125906229469349)) (node (lf 40136939708425) (lf 1144046261109768278) (lf 40136939708425) (lf 40136939708425)) (node (lf 9298240007368016167116) (lf 138004548747372) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309929) (lf 1108015263054217324) (lf 3309929) (lf 3309929))) (node (node (lf 26941189316623) (lf 9150503881753393463326) (lf 26941189316623) (lf 26941189316623)) (node (lf 102158438002440724053245970) (lf 137998105182220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140204444672231) (lf 972867688861040652) (lf 140204444672231) (lf 140204444672231)) (lf 15033172035)))) (node (node (node (node (lf 1597573) (lf 1135014319085289502) (lf 1597573) (lf 1597573)) (node (lf 1369129474381430824) (lf 7084333443002902364200) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12617996332616565440534) (lf 138001058480142) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528440393833) (lf 738668406764765198) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7453250302387237781643) (lf 112163272949836) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516147) (lf 9371864818334892130348) (lf 516147) (lf 516147)) (node (lf 6510338079) (lf 118758262923300) (lf 6510338079) (lf 6510338079)) (node (lf 3162371) (lf 101165136740374) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 16107552814) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559225) (lf 1135012667535818816) (lf 12953559225) (lf 12953559225)) (node (lf 7047274535) (lf 138005085356148) (lf 7047274535) (lf 7047274535)) (node (lf 3227973) (lf 118760409694246) (lf 3227973) (lf 3227973))) (node (node (lf 26940786663433) (lf 17046683732) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980235) (lf 137997836402696) (lf 13758980235) (lf 13758980235)) (node (lf 1080995317913796782) (lf 1130538762373087342) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 3375485) (lf 130856380121168) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 819749701120606252) (lf 4630683653) (lf 4630683653)) (node (lf 99517816152213) (lf 1080963977401778216) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1130538755930636302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 78072305287182) (lf 1040507) (lf 1040507))) (node (node (lf 43433863536651) (lf 100066161770526) (lf 43433863536651) (lf 43433863536651)) (node (lf 1400987) (lf 9150503890549486485550) (lf 1400987) (lf 1400987)) (node (lf 193520556818524) (lf 138001863180326) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195149) (lf 882795691481890852) (lf 3195149) (lf 3195149))) (node (node (lf 1302683) (lf 112162400469046) (lf 1302683) (lf 1302683)) (node (lf 125907840344261) (lf 9150548940839411433544) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449976939) (lf 1130534361507938372) (lf 7449976939) (lf 7449976939)) (node (lf 3244369) (lf 107757508788272) (lf 3244369) (lf 3244369))) (node (node (lf 11745468587) (lf 6346436652957855711262) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 85221278810120) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528305913909) (lf 118756382916616) (lf 66528305913909) (lf 66528305913909)) (lf 13087522846))) (node (node (node (lf 2617319431) (lf 864786796906020910) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 918826688598081576) (lf 1499191) (lf 1499191)) (node (lf 778267) (lf 1130533258775068692) (lf 778267) (lf 778267)) (node (lf 9335178535360133824700) (lf 7305649324896429572116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1171593) (lf 105564391079976) (lf 1171593) (lf 1171593)) (node (lf 1135012671898681516) (lf 9150449850652492824628) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990885) (lf 138005219033126) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 882795693897973796) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 136352327729216) (lf 319523) (lf 319523)) (node (lf 127008023060679) (lf 139646433132622) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104127639757) (lf 16846094416) (lf 139104127639757) (lf 139104127639757)) (node (lf 3408225) (lf 1108015258624950320) (lf 3408225) (lf 3408225))) (node (node (lf 95119232770189) (lf 810734799580200990) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 1130493675819008012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69827109511283) (lf 74773770665992) (lf 69827109511283) (lf 69827109511283)) (lf 13423370312))) (node (node (node (lf 4899020807) (lf 1144021519950659638) (lf 4899020807) (lf 4899020807)) (node (lf 136901614297269) (lf 1117024660258488360) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956932425629850) (lf 85222218334230) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114734785) (lf 9002902902068126203924) (lf 17114734785) (lf 17114734785))) (node (node (lf 10000416900) (lf 11543363628) (lf 10000416900) (lf 10000416900)) (node (lf 12819292335) (lf 1135007169977630774) (lf 12819292335) (lf 12819292335)) (node (lf 7047258149) (lf 138004682096688) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 1062939679261524004) (lf 3359031) (lf 3359031))) (node (node (lf 125906229436549) (lf 16107798604) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 9372063005305799114848) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298226494919463764140) (lf 138005219836022) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3244397) (lf 118760409792580) (lf 3244397) (lf 3244397))) (node (node (lf 61026049810447) (lf 131951999172638) (lf 61026049810447) (lf 61026049810447)) (node (lf 1089988771729391762) (lf 137998105378828) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775440055) (lf 118756651433996) (lf 136905775440055) (lf 136905775440055)) (lf 1966275)))) (node (node (node (node (lf 1597575) (lf 878296496611885096) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 7895990182247599030312) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 1130512367651176462) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130805) (lf 738668409583337486) (lf 16712130805) (lf 16712130805))) (node (node (lf 1207006484530044938) (lf 16107724878) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 1564861) (lf 7527082325669036064814) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1062939682415673380) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 9076861016248450646038) (lf 3318163) (lf 3318163))) (node (node (lf 963857191810515078) (lf 100067638165556) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 581699) (lf 1080987068756918336) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 891820488761327684) (lf 7986798631) (lf 7986798631)) (node (lf 3211591) (lf 6979977254) (lf 3211591) (lf 3211591))) (node (node (lf 57727649128485) (lf 138552827412566) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 138001058430984) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 7305550239107557474312) (lf 16175194349) (lf 16175194349)) (node (lf 3473789) (lf 1108015258624950352) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074084997) (lf 918828892922937388) (lf 11074084997) (lf 11074084997)) (node (lf 134702859493557) (lf 1080969474959999016) (lf 134702859493557) (lf 134702859493557)) (node (lf 136903762043081) (lf 85222083657748) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089211) (lf 972885281181564942) (lf 2089211) (lf 2089211))) (node (node (lf 9961593105863866925062) (lf 10603839518) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1548349) (lf 131953072914478) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 16844980262) (lf 1843423) (lf 1843423)) (node (lf 3244303) (lf 90166933192740) (lf 3244303) (lf 3244303))) (node (node (lf 10551960965571011592206) (lf 123157516910646) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 918844288368394372) (lf 131955086180428) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906726059) (lf 138001997496390) (lf 15906726059) (lf 15906726059)) (node (lf 3490133) (lf 108858631045168) (lf 3490133) (lf 3490133))) (node (node (lf 15772016811) (lf 756691604454309918) (lf 15772016811) (lf 15772016811)) (node (lf 1062970472097464460) (lf 1071941932593037320) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136905641320629) (lf 74773770403848) (lf 136905641320629) (lf 136905641320629)) (lf 13087637548))) (node (node (node (lf 4764852231) (lf 107214061289518) (lf 4764852231) (lf 4764852231)) (node (lf 135802102669491) (lf 9298077839840896450600) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810635) (lf 1130493676490096662) (lf 1810635) (lf 1810635)) (node (lf 14093884496544365527102) (lf 101165002260500) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1543675923) (lf 11274977320) (lf 1543675923) (lf 1543675923)) (node (lf 4362592287) (lf 1144013269854961716) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 138001863180336) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 9002902910864219226148) (lf 3260711) (lf 3260711))) (node (node (lf 1351717) (lf 13422411848) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 139654083887182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132507057823917) (lf 138004547862608) (lf 132507057823917) (lf 132507057823917)) (node (lf 3539297) (lf 129754720993360) (lf 3539297) (lf 3539297))) (node (node (lf 846771849111306380) (lf 9297969747952281223198) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 137998104920076) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826975260759) (lf 9076861008551869251592) (lf 69826975260759) (lf 69826975260759)) (lf 639043))) (node (node (node (lf 13490004103) (lf 963877535526600768) (lf 13490004103) (lf 13490004103)) (node (lf 106115288703145) (lf 7379481350381815316524) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 1107970730551590934) (lf 8389402717) (lf 8389402717)) (node (lf 16980582593) (lf 9076861015148939018260) (lf 16980582593) (lf 16980582593))) (node (node (lf 1237015) (lf 16107536428) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 9371909859828724056118) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 138005219033136) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 12348424230) (lf 3391803) (lf 3391803))) (node (node (lf 8412526037914533249156) (lf 688206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125765) (lf 129752774959212) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291535) (lf 138004682096744) (lf 69826438291535) (lf 69826438291535)) (node (lf 3285391) (lf 118760409989188) (lf 3285391) (lf 3285391))) (node (node (lf 131403384971407) (lf 1080981568916996126) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 1130534357749841932) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 972885281047347212) (lf 135805995245751) (lf 135805995245751)) (lf 16912769148))))) (node (node (node (node (node (lf 155653) (lf 17047249022) (lf 155653) (lf 155653)) (node (lf 130854635823246) (lf 6420241649148895789096) (lf 130854635823246) (lf 130854635823246)) (node (lf 12544308438262509764628) (lf 698140415144149006) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9372063017957968363734) (lf 9076861010750892507148) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 900812293645844612) (lf 918844288233209928) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1116994424628740264) (lf 9297969755648862617644) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16980386013) (lf 137999715532836) (lf 16980386013) (lf 16980386013)) (node (lf 16175079617) (lf 972867689532129302) (lf 16175079617) (lf 16175079617))) (node (node (lf 5838921751) (lf 100067235512366) (lf 5838921751) (lf 5838921751)) (node (lf 175926223028284) (lf 9298077853035035983936) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547813) (lf 16846094520) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 129749620228134) (lf 3408193) (lf 3408193))) (node (node (lf 88859811084653856798556166) (lf 16912449614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514207752328) (lf 698139315229851656) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203907735783) (lf 1071986464089030764) (lf 140203907735783) (lf 140203907735783)) (node (lf 3252619) (lf 108858631127110) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 92369916117032) (lf 872488965) (lf 872488965)) (node (lf 16308920467) (lf 9371729708147047514152) (lf 16308920467) (lf 16308920467)) (node (lf 135804116164759) (lf 138003205963790) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712114393) (lf 9076536752677232869390) (lf 16712114393) (lf 16712114393))) (node (node (lf 13758472325) (lf 138549404860500) (lf 13758472325) (lf 13758472325)) (node (lf 1564851) (lf 1080969475362652206) (lf 1564851) (lf 1564851)) (node (lf 17114587351) (lf 1107975678689460260) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 90165322498084) (lf 3547567) (lf 3547567))) (node (node (lf 1543675913) (lf 117659824472116) (lf 1543675913) (lf 1543675913)) (node (lf 1663171) (lf 9372062987713613070400) (lf 1663171) (lf 1663171)) (node (lf 135255904018630) (lf 118760410406980) (lf 135255904018630) (lf 135255904018630)) (node (lf 3391821) (lf 1108015258624950310) (lf 3391821) (lf 3391821))) (node (node (lf 12349415588) (lf 139653010145376) (lf 12349415588) (lf 12349415588)) (node (lf 100344237589254090412032012) (lf 891797947497889800) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577880275) (lf 972859992011096072) (lf 16577880275) (lf 16577880275)) (node (lf 3408255) (lf 1108015258624950376) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 131952939393068) (lf 11074183301) (lf 11074183301)) (node (lf 134702322458773) (lf 900812290088566824) (lf 134702322458773) (lf 134702322458773)) (node (lf 136354476007624) (lf 1130512368053829652) (lf 136354476007624) (lf 136354476007624)) (node (lf 14020088513050675347516) (lf 118756786110478) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745222791) (lf 136350046027806) (lf 11745222791) (lf 11745222791)) (node (lf 8389107765) (lf 1080987067548958766) (lf 8389107765) (lf 8389107765)) (node (lf 876647) (lf 129752774836262) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 891813892295540772) (lf 3440927) (lf 3440927))) (node (node (lf 14966579343) (lf 109964048269376) (lf 14966579343) (lf 14966579343)) (node (lf 47834058006599) (lf 1080987069562224716) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 1062958374113345606) (lf 1941613) (lf 1941613)) (node (lf 3359067) (lf 14496366640) (lf 3359067) (lf 3359067))) (node (node (lf 59926672416805) (lf 7527046288075924013086) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535523106831) (lf 1130538755527983112) (lf 44535523106831) (lf 44535523106831)) (node (lf 1135043461982863588) (lf 882780299124572168) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 13087703092))) (node (node (node (lf 10134560903) (lf 98966985932852) (lf 10134560903) (lf 10134560903)) (node (lf 1107989974287311026) (lf 1116985074618368040) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 2056415) (lf 882790749182656534) (lf 2056415) (lf 2056415)) (node (lf 17114833137) (lf 891813891221798932) (lf 17114833137) (lf 17114833137))) (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (node (lf 4228243487) (lf 9298167918430513791028) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 14496784432) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 1071946878650286116) (lf 3457325) (lf 3457325))) (node (node (lf 95119098552453) (lf 136352864600136) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 1144052852273938516) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 14496784488) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178857) (lf 134152767570024) (lf 3178857) (lf 3178857))) (node (node (lf 1062952877763625100) (lf 9371765731446508404766) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1513262256791060552) (lf 891797947766325260) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140204444672243) (lf 738667307924226060) (lf 140204444672243) (lf 140204444672243)) (lf 14362632278)))) (node (node (node (node (lf 1106053) (lf 878307491057238046) (lf 1106053) (lf 1106053)) (node (lf 35737416622121) (lf 1080958479843557416) (lf 35737416622121) (lf 35737416622121)) (node (lf 65427317907527) (lf 137998239055886) (lf 65427317907527) (lf 65427317907527)) (node (lf 9372063017957162926262) (lf 6051207674188580175886) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 13624254603) (lf 1135017070347386952) (lf 13624254603) (lf 13624254603)) (node (lf 499763) (lf 1080973873275011116) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 1130511269615927332) (lf 6510338135) (lf 6510338135)) (node (lf 1144052859925168320) (lf 891795194289455126) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 118208171532435) (lf 11677630510) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575609) (lf 963875879145603136) (lf 12953575609) (lf 12953575609)) (node (lf 7449944167) (lf 138004548485228) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 12348882982) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 1966164) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 738675560167014408) (lf 1663051) (lf 1663051)) (node (lf 140203773452463) (lf 1108015258960576620) (lf 140203773452463) (lf 140203773452463)) (node (lf 3449251) (lf 9076861042636729712710) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409392645) (lf 783720904101576748) (lf 1409392645) (lf 1409392645)) (node (lf 11363716799950764785684) (lf 9297969753449839362088) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061571270) (lf 1071941932995690510) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521802424) (lf 891790796242944014) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1171471) (lf 94568603549726) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 918829986730311726) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 12349300774) (lf 1843297) (lf 1843297)) (node (lf 3227913) (lf 1071946878649942052) (lf 3227913) (lf 3227913))) (node (node (lf 18790645768) (lf 138550545711156) (lf 18790645768) (lf 18790645768)) (node (lf 55531042086981) (lf 9150503904843137646664) (lf 55531042086981) (lf 55531042086981)) (node (lf 108807751456828358694338600) (lf 1062957274601717828) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457359) (lf 12348882992) (lf 3457359) (lf 3457359))) (node (node (lf 101166412497032) (lf 138555109113976) (lf 101166412497032) (lf 101166412497032)) (node (lf 130305886871693) (lf 118756382826504) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867093) (lf 972867688592605192) (lf 68727597867093) (lf 68727597867093)) (lf 107213658325027))) (node (node (node (lf 1105927) (lf 1144008874291871788) (lf 1105927) (lf 1105927)) (node (lf 9002839869819446395028) (lf 9150485872852442087464) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 761883) (lf 85222084116500) (lf 761883) (lf 761883)) (node (lf 16980549853) (lf 738671705299648532) (lf 16980549853) (lf 16980549853))) (node (node (lf 783713206178758790) (lf 95668786282536) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12685058221) (lf 864790089736650804) (lf 12685058221) (lf 12685058221)) (node (lf 106994141370981130044981282) (lf 134150821412902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178789) (lf 7305793448880598712356) (lf 3178789) (lf 3178789))) (node (node (lf 1843393) (lf 117660629778496) (lf 1843393) (lf 1843393)) (node (lf 98531217785703672605851654) (lf 9372081008709192351820) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429720636300764741676) (lf 1107994370387132486) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539291) (lf 135254426697776) (lf 3539291) (lf 3539291))) (node (node (lf 59926403915789) (lf 9371729702649489375262) (lf 59926403915789) (lf 59926403915789)) (node (lf 52232104501263) (lf 1130484879725854732) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135041812513980596) (lf 972886380290555912) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 12886237248))) (node (node (node (lf 13355901063) (lf 1144013272338382900) (lf 13355901063) (lf 13355901063)) (node (lf 1107989974220161174) (lf 1080987067146305576) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1728667) (lf 85222218137622) (lf 1728667) (lf 1728667)) (node (lf 17114800353) (lf 7305793440084505690132) (lf 17114800353) (lf 17114800353))) (node (node (lf 3556941829) (lf 100067101294636) (lf 3556941829) (lf 3556941829)) (node (lf 12953575599) (lf 7896107283534492270646) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 129752774836272) (lf 7315726437) (lf 7315726437)) (node (lf 3211569) (lf 1062968270321975332) (lf 3211569) (lf 3211569))) (node (node (lf 125905424130181) (lf 13690896460) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874311) (lf 1135039062526099552) (lf 57729796874311) (lf 57729796874311)) (node (lf 9298240007368016167084) (lf 130856380489838) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342697) (lf 891820483728162884) (lf 3342697) (lf 3342697))) (node (node (lf 61026184060967) (lf 9298077834343338311710) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 118757658820620) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672215) (lf 738667311682322444) (lf 140204444672215) (lf 140204444672215)) (lf 15033983072)))) (node (node (node (node (lf 1138823) (lf 1144003926154002462) (lf 1138823) (lf 1138823)) (node (lf 1369129474381414440) (lf 7379481348182792060968) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12618104422856248672278) (lf 882790748645785614) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716307161204) (lf 738668407435853838) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1155085) (lf 131955087138892) (lf 1155085) (lf 1155085)) (node (lf 516123) (lf 1144008871808450604) (lf 516123) (lf 516123)) (node (lf 6376054863) (lf 138003206144036) (lf 6376054863) (lf 6376054863)) (node (lf 3187075) (lf 118759605059606) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 136351119769646) (lf 118209782210711) (lf 118209782210711)) (node (lf 1581245) (lf 1144019866924777536) (lf 1581245) (lf 1581245)) (node (lf 7449927751) (lf 135252279517302) (lf 7449927751) (lf 7449927751)) (node (lf 3293509) (lf 108857020432422) (lf 3293509) (lf 3293509))) (node (node (lf 57727649128487) (lf 123159664394326) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053954476615417994) (lf 85221278351368) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144046262788374702) (lf 1108019659154571380) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3391869) (lf 134154915053648) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 864785697394393132) (lf 4630814725) (lf 4630814725)) (node (lf 134702322573477) (lf 9371765736944066543656) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798002144061472918) (lf 1130493676355878932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007731) (lf 1107963581577953294) (lf 1007731) (lf 1007731))) (node (node (lf 43433863667727) (lf 105563719991326) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056363) (lf 9298077843139431333934) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 108862053597222) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 891802890870849572) (lf 3244301) (lf 3244301))) (node (node (lf 1269907) (lf 12214452278) (lf 1269907) (lf 1269907)) (node (lf 112713432342661) (lf 9298276015816687157320) (lf 112713432342661) (lf 112713432342661)) (node (lf 109412288176133265261412394) (lf 1130537660042870852) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3293523) (lf 118760409694256) (lf 3293523) (lf 3293523))) (node (node (lf 11611234443) (lf 6420223629252828135454) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464516) (lf 137997836943368) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727329169461) (lf 74773770321928) (lf 68727329169461) (lf 68727329169461)) (lf 11275624488))) (node (node (node (lf 4764803079) (lf 878307492130979886) (lf 4764803079) (lf 4764803079)) (node (lf 65424633159703) (lf 8265060171711282511912) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 1130534358286712852) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 738671708118220820) (lf 2089087) (lf 2089087))) (node (node (lf 1155209) (lf 109962437656616) (lf 1155209) (lf 1155209)) (node (lf 1564735) (lf 9298023803242437673012) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 12349300784) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 891802891542118436) (lf 3162407) (lf 3162407))) (node (node (lf 1351843) (lf 138551351017536) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 131955757334606) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639725) (lf 10402725968) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440993) (lf 118760410644548) (lf 3440993) (lf 3440993))) (node (node (lf 130303739125925) (lf 810734799982854174) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 85221546704908) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69827109511255) (lf 118756383457288) (lf 69827109511255) (lf 69827109511255)) (lf 13691543628))) (node (node (node (lf 4899282953) (lf 918841539252813888) (lf 4899282953) (lf 4899282953)) (node (lf 106115288719529) (lf 1144046258022760488) (lf 106115288719529) (lf 106115288719529)) (node (lf 1810525) (lf 137998776467478) (lf 1810525) (lf 1810525)) (node (lf 17114603713) (lf 118757188567060) (lf 17114603713) (lf 17114603713))) (node (node (lf 12080816274) (lf 11543412780) (lf 12080816274) (lf 12080816274)) (node (lf 12819292319) (lf 1144014369366638646) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 134150821412912) (lf 7315693637) (lf 7315693637)) (node (lf 3424567) (lf 1098968476817358884) (lf 3424567) (lf 3424567))) (node (node (lf 6641602578041397330052) (lf 136353133035596) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 137997836312584) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298240007367613317292) (lf 129752774836328) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3309933) (lf 107759119499332) (lf 3309933) (lf 3309933))) (node (node (lf 34637770711055) (lf 1116979577060179998) (lf 34637770711055) (lf 34637770711055)) (node (lf 46734814781461) (lf 1062934733606715404) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775308983) (lf 76972793659404) (lf 136905775308983) (lf 136905775308983)) (lf 16644333688)))) (node (node (node (node (lf 1204363) (lf 783718705078321192) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 8264925063722461151272) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 85221681266702) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775554745) (lf 972867688995258382) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1207006484530044932) (lf 138551552344142) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1548467) (lf 7527091332868290822190) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1130533259848810532) (lf 6375989279) (lf 6375989279)) (node (lf 3326211) (lf 90163175014436) (lf 3326211) (lf 3326211))) (node (node (lf 963870386419851410) (lf 105565196386356) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 614467) (lf 9371954901322555981888) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 1130512371275055172) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 130849266335782) (lf 3227975) (lf 3227975))) (node (node (lf 57727112224777) (lf 139652339056726) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 882780298318929928) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175186156) (lf 828743704423596040) (lf 16175186156) (lf 16175186156)) (node (lf 3506557) (lf 130856380121192) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 918841537910636588) (lf 13221568645) (lf 13221568645)) (node (lf 101716973625493) (lf 9150449844055423057960) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159866687688) (lf 138001058529300) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056435) (lf 891790796914212878) (lf 2056435) (lf 2056435))) (node (node (lf 9961593105864873598982) (lf 10603888670) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362575925) (lf 1144009971320078382) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 14496784422) (lf 1843421) (lf 1843421)) (node (lf 3277079) (lf 1062939679261065252) (lf 3277079) (lf 3277079))) (node (node (lf 10551960982613777399830) (lf 16107618358) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 1117004865827618892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 118760543928347) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 14496170032) (lf 3359063) (lf 3359063))) (node (node (lf 8633859947400709554314) (lf 1080956280149180446) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 1130534357481406472) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576181) (lf 118759604944904) (lf 139104664576181) (lf 139104664576181)) (lf 11678277678))) (node (node (node (lf 2617434119) (lf 1135014320159031342) (lf 2617434119) (lf 2617434119)) (node (lf 105015777091735) (lf 9371864816135868874792) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 85222217793558) (lf 2056413) (lf 2056413)) (node (lf 115457101795695841518534718) (lf 118757188304916) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3422724115) (lf 117659019165736) (lf 3422724115) (lf 3422724115)) (node (lf 8523358271) (lf 1008905279020630068) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 108862053597232) (lf 1892547) (lf 1892547)) (node (lf 3309863) (lf 9076689887159191650340) (lf 3309863) (lf 3309863))) (node (node (lf 29140078370853) (lf 13422461000) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 1144050653250650190) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139104396091597) (lf 130852286480464) (lf 139104396091597) (lf 139104396091597)) (node (lf 3162467) (lf 14497022056) (lf 3162467) (lf 3162467))) (node (node (lf 1062952877763674276) (lf 7379517371482252951582) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 101165472776204) (lf 53331750395977) (lf 53331750395977)) (node (lf 65428660084791) (lf 6051171644292049518604) (lf 65428660084791) (lf 65428660084791)) (lf 1597518))) (node (node (node (lf 11342520453) (lf 131954281570368) (lf 11342520453) (lf 11342520453)) (node (lf 136902151184565) (lf 7527055302971760164908) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241820749) (lf 1130538756467507222) (lf 6241820749) (lf 6241820749)) (node (lf 16980517089) (lf 738672804811276310) (lf 16980517089) (lf 16980517089))) (node (node (lf 2080563219) (lf 136350985551916) (lf 2080563219) (lf 2080563219)) (node (lf 17114325151) (lf 9150593966940080570422) (lf 17114325151) (lf 17114325151)) (node (lf 16443613413) (lf 107764488822852) (lf 16443613413) (lf 16443613413)) (node (lf 3473723) (lf 108856349163558) (lf 3473723) (lf 3473723))) (node (node (lf 8412526040113556504708) (lf 14362001486) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 698134917183275016) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438094895) (lf 134150821412968) (lf 69826438094895) (lf 69826438094895)) (node (lf 3482023) (lf 1071975471724216388) (lf 3482023) (lf 3482023))) (node (node (lf 104465350082702) (lf 9371909846634584522782) (lf 104465350082702) (lf 104465350082702)) (node (lf 12544308438262509879364) (lf 1098963530625744908) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204310323415) (lf 118756651696140) (lf 140204310323415) (lf 140204310323415)) (lf 16912449603))))) (node (node (node (node (node (lf 90119) (lf 774708756708950046) (lf 90119) (lf 90119)) (node (lf 1071961176664260750) (lf 7379472340983537303592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1761367) (lf 738675560569667598) (lf 1761367) (lf 1761367)) (node (lf 9372063017957968363702) (lf 6051198666989325418510) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1006739467) (lf 109962102161480) (lf 1006739467) (lf 1006739467)) (node (lf 1116998273120780456) (lf 8265006130714777223212) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 16980353229) (lf 101166076878884) (lf 16980353229) (lf 16980353229)) (node (lf 1144052860462170336) (lf 738672809240461334) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 47832447049751) (lf 105564793733166) (lf 47832447049751) (lf 47832447049751)) (node (lf 1441187619047702576) (lf 131954280874048) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369543845) (lf 12349300840) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 134148203610150) (lf 3440961) (lf 3440961))) (node (node (lf 88859811120682653817520134) (lf 17046683726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 972888033719779464) (lf 1130484879457419272) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192058031) (lf 1130534364192292972) (lf 132507192058031) (lf 132507192058031)) (node (lf 3277175) (lf 1062958370958999622) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1409359877) (lf 131952670957608) (lf 1409359877) (lf 1409359877)) (node (lf 8929043885775664726162) (lf 7379508369780556333096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 135804653068487) (lf 85221681463310) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114361) (lf 78068547108878) (lf 16712114361) (lf 16712114361))) (node (node (lf 13758734477) (lf 138551552344148) (lf 13758734477) (lf 13758734477)) (node (lf 1564843) (lf 9371810776238875213870) (lf 1564843) (lf 1564843)) (node (lf 14967038111) (lf 1130538757407031332) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 118758261964836) (lf 3383707) (lf 3383707))) (node (node (lf 153933104447496) (lf 123157382692916) (lf 153933104447496) (lf 153933104447496)) (node (lf 1728707) (lf 918844280381472840) (lf 1728707) (lf 1728707)) (node (lf 13282196222757368004680) (lf 138003206406212) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3457357) (lf 107764488110128) (lf 3457357) (lf 3457357))) (node (node (lf 11342741640) (lf 16644964472) (lf 11342741640) (lf 11342741640)) (node (lf 100344827939109294114947084) (lf 1130512367248523272) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224480056519836713138) (lf 738665108900970504) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441023) (lf 9076870070726705397868) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221666949) (lf 131954482970668) (lf 13221666949) (lf 13221666949)) (node (lf 6936804533563976614036) (lf 7896107275837910876200) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 778333) (lf 85222083919892) (lf 778333) (lf 778333)) (node (lf 14020088513050675216444) (lf 1071975468100337678) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 11745353871) (lf 138549069316126) (lf 11745353871) (lf 11745353871)) (node (lf 8389107757) (lf 1144046258425413678) (lf 8389107757) (lf 8389107757)) (node (lf 942183) (lf 138004547862566) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 101166076264484) (lf 3473695) (lf 3473695))) (node (node (lf 8191210140077751713934) (lf 112163071557696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630687948871) (lf 9298167931624653324364) (lf 56630687948871) (lf 56630687948871)) (node (lf 68726792478797) (lf 1130533262130511942) (lf 68726792478797) (lf 68726792478797)) (node (lf 3391835) (lf 129756868476976) (lf 3391835) (lf 3391835))) (node (node (lf 33538393350157) (lf 7084333437505344225310) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232238784527) (lf 698136016963354636) (lf 52232238784527) (lf 52232238784527)) (node (lf 9298276040563618513076) (lf 972885280778911752) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 12215148598))) (node (node (node (lf 13355786375) (lf 1008905283517022260) (lf 13355786375) (lf 13355786375)) (node (lf 9076653869361651925142) (lf 1134999473396285480) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826971) (lf 1130511268676403222) (lf 1826971) (lf 1826971)) (node (lf 17114833121) (lf 101165002522644) (lf 17114833121) (lf 17114833121))) (node (node (lf 14161207443) (lf 139649252048936) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 864791189248278582) (lf 8523341871) (lf 8523341871)) (node (lf 1990819) (lf 16846094384) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 1098968476817162276) (lf 3457327) (lf 3457327))) (node (node (lf 125905692598437) (lf 138551887888456) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 9150593984532266614870) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497500845) (lf 16846094440) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211625) (lf 135252279214184) (lf 3211625) (lf 3211625))) (node (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130512367516958732) (lf 1728595) (lf 1728595)) (node (lf 136905775538391) (lf 7305649320498383061004) (lf 136905775538391) (lf 136905775538391)) (lf 14362001475)))) (node (node (node (node (lf 1204357) (lf 918841536971112478) (lf 1204357) (lf 1204357)) (node (lf 35737416605737) (lf 6641611585233067819048) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 85221681004558) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 675618012652552206) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11476787339) (lf 112161125417036) (lf 11476787339) (lf 11476787339)) (node (lf 499739) (lf 1080976072298299436) (lf 499739) (lf 499739)) (node (lf 6510338127) (lf 891802896575283236) (lf 6510338127) (lf 6510338127)) (node (lf 1144050660901912768) (lf 82468741185558) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 118209782145171) (lf 117659421818926) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581247) (lf 1008911876090396736) (lf 1581247) (lf 1581247)) (node (lf 7986815079) (lf 130854233006190) (lf 7986815079) (lf 7986815079)) (node (lf 3178821) (lf 134152767569958) (lf 3178821) (lf 3178821))) (node (node (lf 22542605918217) (lf 16643981396) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 1130493675550572552) (lf 5302231115) (lf 5302231115)) (node (lf 1144046262788374758) (lf 1130537662861443182) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3187075) (lf 14496366672) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 878297596391964716) (lf 2483134469) (lf 2483134469)) (node (lf 11363716799950764670996) (lf 7379517376979811090472) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 8191327264458147414166) (lf 1130534357884059662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056315) (lf 78070694674446) (lf 2056315) (lf 2056315))) (node (node (lf 25840603750411) (lf 95668115193886) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466523) (lf 918829987132964910) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 16845832230) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293449) (lf 1107975676205776932) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 1135017065582329928) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757367775272) (lf 1130533261996294212) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3178833) (lf 129754720993328) (lf 3178833) (lf 3178833))) (node (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 118757658787848) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727597867061) (lf 74770012225544) (lf 68727597867061) (lf 68727597867061)) (lf 10940039198))) (node (node (node (lf 1006706695) (lf 1144021519279570988) (lf 1006706695) (lf 1006706695)) (node (lf 9002857884217955877012) (lf 9298059825442386935848) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778323) (lf 137998642249748) (lf 778323) (lf 778323)) (node (lf 16980549821) (lf 738671705970737172) (lf 16980549821) (lf 16980549821))) (node (node (lf 9597722761) (lf 98967321215016) (lf 9597722761) (lf 9597722761)) (node (lf 16980091061) (lf 864790090139303988) (lf 16980091061) (lf 16980091061)) (node (lf 1892581) (lf 138005084799014) (lf 1892581) (lf 1892581)) (node (lf 3195173) (lf 882795692287361060) (lf 3195173) (lf 3195173))) (node (node (lf 15033958558) (lf 123158187999296) (lf 15033958558) (lf 15033958558)) (node (lf 98531217821732469624815622) (lf 117653516222542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057873101) (lf 1130538759688732742) (lf 132507057873101) (lf 132507057873101)) (node (lf 3318163) (lf 129749620686896) (lf 3318163) (lf 3318163))) (node (node (lf 90673421238059478307651620) (lf 6715425577628246376478) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 61028197523471) (lf 698140415009931276) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135043461982748852) (lf 891787499989942280) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 12885450816))) (node (node (node (lf 891795199122014343) (lf 878307492667850806) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 106115288719541) (lf 9150593959243499175976) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056395) (lf 118757323137046) (lf 2056395) (lf 2056395)) (node (lf 17114800321) (lf 882786896194338836) (lf 17114800321) (lf 17114800321))) (node (node (lf 5704687637) (lf 105564659515436) (lf 5704687637) (lf 5704687637)) (node (lf 12953575583) (lf 918834384776822838) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 138004547862576) (lf 7852597349) (lf 7852597349)) (node (lf 3244337) (lf 1071975469576732708) (lf 3244337) (lf 3244337))) (node (node (lf 99517413499013) (lf 117661435084876) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1144046261780856928) (lf 44535120453641) (lf 44535120453641)) (node (lf 8855504637150434525356) (lf 138004682965102) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3457387) (lf 972886384317087812) (lf 3457387) (lf 3457387))) (node (node (lf 61026184060943) (lf 9371864810638310735902) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 138003205947404) (lf 14430134419) (lf 14430134419)) (node (lf 140204444672183) (lf 101164465389580) (lf 140204444672183) (lf 140204444672183)) (lf 1966243)))) (node (node (node (node (lf 1204359) (lf 1144021518340046878) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 7527055300772736909352) (lf 1466419) (lf 1466419)) (node (lf 119311441748167) (lf 1130511268139532302) (lf 119311441748167) (lf 119311441748167)) (node (lf 206716307161192) (lf 7231862345302922264590) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1207006482449645572) (lf 1135019269370642508) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1007679) (lf 1080987067414741036) (lf 1007679) (lf 1007679)) (node (lf 8523604055) (lf 90170356203556) (lf 8523604055) (lf 8523604055)) (node (lf 3195139) (lf 118757322784790) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145159) (lf 138550143057966) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581241) (lf 8265105220901695832128) (lf 1581241) (lf 1581241)) (node (lf 7449927719) (lf 138005219573878) (lf 7449927719) (lf 7449927719)) (node (lf 3342661) (lf 108858631045158) (lf 3342661) (lf 3342661))) (node (node (lf 57727112241161) (lf 16107880534) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 137997836484616) (lf 1679437) (lf 1679437)) (node (lf 1144046262788341934) (lf 1130538762775740532) (lf 1144046262788341934) (lf 1144046262788341934)) (node (lf 3416479) (lf 135254426697808) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 900814494413422636) (lf 9463472261) (lf 9463472261)) (node (lf 103916265447589) (lf 864783492666884136) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 85222083575828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007723) (lf 1071957875914293262) (lf 1007723) (lf 1007723))) (node (node (lf 9961448981879698046982) (lf 109961766567966) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056347) (lf 9371864819434403758126) (lf 2056347) (lf 2056347)) (node (lf 193520556818512) (lf 138001997414438) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162383) (lf 90165322580004) (lf 3162383) (lf 3162383))) (node (node (lf 1269899) (lf 12214501430) (lf 1269899) (lf 1269899)) (node (lf 125907840311429) (lf 9372062992111659581512) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235)) (node (lf 3391829) (lf 108857020432432) (lf 3391829) (lf 3391829))) (node (node (lf 15772000427) (lf 7084306415907579953182) (lf 15772000427) (lf 15772000427)) (node (lf 990904631520952460) (lf 1062934733338279944) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 112434676557187077582389300) (lf 101164196954120) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 13087604776))) (node (node (node (lf 1543626759) (lf 918841538044854318) (lf 1543626759) (lf 1543626759)) (node (lf 11437260579116744491030) (lf 1080976072029863976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1827037) (lf 1130537656821645332) (lf 1827037) (lf 1827037)) (node (lf 14093884496544902529118) (lf 81367081992212) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 9530605704) (lf 112161460944936) (lf 9530605704) (lf 9530605704)) (node (lf 4362592311) (lf 918833285265195060) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 16845832240) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 972886382169604132) (lf 3211559) (lf 3211559))) (node (node (lf 1400995) (lf 139650862661696) (lf 1400995) (lf 1400995)) (node (lf 127007083520135) (lf 1135024762163740750) (lf 127007083520135) (lf 127007083520135)) (node (lf 130307900154029) (lf 16845176912) (lf 130307900154029) (lf 130307900154029)) (node (lf 3490145) (lf 1098986073566904388) (lf 3490145) (lf 3490145))) (node (node (lf 130304812884133) (lf 7896017198347805163550) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 137998104838156) (lf 44535523156041) (lf 44535523156041)) (node (lf 69827109511223) (lf 1071975467697684488) (lf 69827109511223) (lf 69827109511223)) (lf 13691805772))) (node (node (node (lf 9740205152082650513412) (lf 107215269249088) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 136902151184567) (lf 9298275998224501112872) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321749) (lf 1062934734277804054) (lf 6510321749) (lf 6510321749)) (node (lf 16980582641) (lf 1098959680724140052) (lf 16980582641) (lf 16980582641))) (node (node (lf 98966046916740) (lf 117659287601196) (lf 98966046916740) (lf 98966046916740)) (node (lf 17114325175) (lf 8265105215404137693238) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 138005084799024) (lf 7315693605) (lf 7315693605)) (node (lf 3506487) (lf 1107975676206317604) (lf 3506487) (lf 3506487))) (node (node (lf 8412526040113757855906) (lf 138552156323916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729259970569) (lf 90170356359204) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 138004547862632) (lf 1957999) (lf 1957999)) (node (lf 3162479) (lf 1062957271447371844) (lf 3162479) (lf 3162479))) (node (node (lf 61026049777679) (lf 1144001175227056158) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158293) (lf 1130533258238197772) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310421719) (lf 1107962482066325516) (lf 140204310421719) (lf 140204310421719)) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 900812295390167080) (lf 1335443) (lf 1335443)) (node (lf 16308936883) (lf 1080959579355201576) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 137998239399950) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 738668411193950222) (lf 16712130777) (lf 16712130777))) (node (node (lf 11610988683) (lf 139651063988302) (lf 11610988683) (lf 11610988683)) (node (lf 1548459) (lf 819750794927980590) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1071946881670430756) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 101166075920420) (lf 3416479) (lf 3416479))) (node (node (lf 963870385950048390) (lf 112162266251316) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 680003) (lf 1117024661869101120) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 107762542051396) (lf 16577847527) (lf 16577847527)) (node (lf 3260743) (lf 14496366630) (lf 3260743) (lf 3260743))) (node (node (lf 57727649128457) (lf 16107962464) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535388872717) (lf 882790748243132424) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986913395) (lf 7231790284410349322248) (lf 7986913395) (lf 7986913395)) (node (lf 3539325) (lf 134154915053672) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 963864889196724268) (lf 10000375941) (lf 10000375941)) (node (lf 134702591025317) (lf 9371810772940340330536) (lf 134702591025317) (lf 134702591025317)) (node (lf 136354476007638) (lf 882790749048438804) (lf 136354476007638) (lf 136354476007638)) (node (lf 2056427) (lf 972886380693209102) (lf 2056427) (lf 2056427))) (node (node (lf 10671480971) (lf 117658348077086) (lf 10671480971) (lf 10671480971)) (node (lf 4362575917) (lf 1135002771931168814) (lf 4362575917) (lf 4362575917)) (node (lf 1843417) (lf 16846094374) (lf 1843417) (lf 1843417)) (node (lf 3424537) (lf 1071946878650023972) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777399822) (lf 136351656640566) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026930679425286276) (lf 1135019264605536332) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943787) (lf 118760544624710) (lf 16040943787) (lf 16040943787)) (node (lf 3424599) (lf 6979977264) (lf 3424599) (lf 3424599))) (node (node (lf 1417261) (lf 9371702681051725103134) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 1098963530357309448) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104933028021) (lf 101164197412872) (lf 139104933028021) (lf 139104933028021)) (lf 13087653934))) (node (node (node (lf 4764917767) (lf 1144021519413788718) (lf 4764917767) (lf 4764917767)) (node (lf 135802505339063) (lf 963862685006020648) (lf 135802505339063) (lf 135802505339063)) (node (lf 1810587) (lf 137998775926806) (lf 1810587) (lf 1810587)) (node (lf 17114783983) (lf 81370840170516) (lf 17114783983) (lf 17114783983))) (node (node (lf 5570207763) (lf 123156577386536) (lf 5570207763) (lf 5570207763)) (node (lf 4228309039) (lf 1135006070466052148) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 138001997414448) (lf 1892515) (lf 1892515)) (node (lf 3326247) (lf 118758262308900) (lf 3326247) (lf 3326247))) (node (node (lf 88255274378863047984037892) (lf 117661166649416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 1144052852273938510) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104396091565) (lf 138004682096720) (lf 139104396091565) (lf 139104396091565)) (node (lf 3195235) (lf 134154915610740) (lf 3195235) (lf 3195235))) (node (node (lf 1062944631225090188) (lf 7527091324072197799966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292552) (lf 138001058463756) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 69826975031351) (lf 972855594232954892) (lf 69826975031351) (lf 69826975031351)) (lf 1335380))) (node (node (node (lf 13490004101) (lf 1135012670153392192) (lf 13490004101) (lf 13490004101)) (node (lf 136901614280873) (lf 783720898397323308) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389369941) (lf 90170355662884) (lf 8389369941) (lf 8389369941)) (node (lf 16980517057) (lf 738672805482364950) (lf 16980517057) (lf 16980517057))) (node (node (lf 2080563207) (lf 138550008840236) (lf 2080563207) (lf 2080563207)) (node (lf 9371810785588483047582) (lf 9371954895824997842998) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906676933) (lf 138001864130628) (lf 15906676933) (lf 15906676933)) (node (lf 3506491) (lf 5369102374) (lf 3506491) (lf 3506491))) (node (node (lf 30239724216359) (lf 15033172046) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125705) (lf 1130480481410842632) (lf 119310502125705) (lf 119310502125705)) (node (lf 13503516619794991923246) (lf 138005084799080) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3195253) (lf 1098997069488488516) (lf 3195253) (lf 3195253))) (node (node (lf 130854635823274) (lf 1080987066475216926) (lf 130854635823274) (lf 130854635823274)) (node (lf 12544200348022960848916) (lf 1130537656284774412) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204310323383) (lf 1062926485121794060) (lf 140204310323383) (lf 140204310323383)) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p29744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10862138420a2171b7c26687010ec50d7e191836506bd4076248901c8ee31e443b8510989f20fec2dc46b78f1e1ada3bcc7850ef1441e0e484f50746435a882c397012d440e8298210a20303340f38210a1ff054c860818504a6079c08c90fd803a033287dc1251d05084e0a98212a1f300e404250ed8282046a058c0d521da37a4058803103920e8c04c50f7897e111237cc7a30df20a6287ac253062e0a1a879d0431d9d43c6166824ea17b054c0c990bca1df14541e7906689c313842c950ed82a603540698de91c36021c0f5805903122a1405d475f8bc61d7c36f50eb86420cfa874d06721cf02ec35d871ca1cb11a4231842ca1c70ab40fe50e181a6386a109c1850426414e82986d4a1bf0a7c0fe50dd89a61812868c3210086434286dc41f04c2047286cc261050d435e299854ca1ab137426f8020a1a70c6c12a85192182429e8538720a1a30ecc19e50cf87620eac2394421884211ca2f2c5e509d1433632586888ebf1c043c447158f221d7c266469b8d361c52865c2410b95432629b8592a18f168432585c4a18b06ec15c505da0ba1c42861c1530a3609540c350c182a614740c350bf8cbe3b9285ec1eb030942ee0f380cca173036408f50b7807e40ba85ac59f0bc5425684a86de802f003400b80f2a16712fc21f50b18c22107c857c4bf088542b6082834ea1573fbc38d50a9848203da853c74f0db9429623183b4a14713842cc50a1a0721d9284fc1ed030942762b684e10b8941060a0811c886b0c8c1be9040886710cc2308434a137168428184e8a133140c821470b86421c2a84bc2550c154256380876d0a51424e1b2837b0a5a13c476745198a32103c1a750918e9e1aba847c065010909ae291806706c109a613482a504d5423602b80870015182e0a9860a816f054c0f58185016e2a1636c86bb8f0a1aea541c00f001a04623c1c00d0235182e289805d030d17862d0861d0c150d6e191835a84a301ac1af424d84a20a74126412182422b541638a8282430b0415e82bf1509047609080170239173e28784ef0b3e149c3b2878f0f0617822e4c155008205d22bac5cf09a617222b8c57509a215c2845c483077d1b963be86e4a11316bc2d98b12a10f144429650858a0e05f2841c5a10a06171a840c2f304c541fe070811aa0fb1c043b6507b89fe3f8278ac5110a263c520afc151005e07340af50798b4241ba83bc0e101ed41d60708089004141ce31d86390d1518362d085ca8c13182426d860c8f4f0c8424183408deb09643d3878d0de941c62ea8afea0df147c32f86068eff1e443bf506d82ae06d4010504f80aa413a835c01909d141a628e906786360d32832c31b00c20d3a831c21b0571418602380f2a0bf165c354504d86de4132367c0770d9e41763c886aaa0b71da4377c7850ddd41662959057830a41562cb8764a0a71e3c375504d8f2a413403b5051a0721cba827c31b069a01dc38c904d8f1e1aa2825ccf70c2633ea824c37906da2e9a823c1b303f941161fe87990e731e3439c504386420e04820c03d067d1696274863d0b4a11ca3cac31b02a61b5438c81870bb20d3a181c2d906051a7e3ca869f0ea612ca81fc2d906091e2e3cc86150d431a843c5503d8582191281dc319065d40e63c78718a06f05440af46458c621912818c63d206140d618c84f106e60cba819c6b50da140c62d18472a05f038407943a5871e11e41d25023a04612ca816c13105c2040409e502b82620b9405a813ea01f0b6480750298c66175432b5027858e152c3245025896a408e18380f98eae1d6438440f5882a3fac362400981ea003c07c4005801200141cf8096a043055401d8505047e06840bd469980161a6434b501f8a7a0e521b1c06d06c5407625a865b20371e843a846bf8f1a1afa1b1c3230856148c1b1501985f6198280bc50d0a5d4056279815ea027088c15c501184360992807c2c1060d403600e811aa017038408f46618c7619823c0c32102aa012401047778f1e1dda34dc69b0f0130b66178c2d08e5402628380490679401e3a78714a00b1e443674093826e024a801c32306b93ff6191835e8d833ff436046c78aee080a351c6a30d8d190e3188642a00314dc2c74fff81ca04627fec7a30ea13fee0d982029ff30c8c1b14ff78366157c0f04ff58e261ad63c286b48e531e8c39447738f0a1dca7f9c5a10b893fc624183b69fdf1e44388473d8ea21cb63d1873c8d471a8c39646e38f2e1b8a7f6cfb70ea51d063ac87409fd71a8439f46f78e821d6437b4fe98e2a1d3c3694fe785963f3a7f2c7110f221d9a7f1c5af058a191a7f0c5370ad93f7e28f8fd90c0d3f7628f858e9fb706cc0ff4fd989b613842c74fd7899e13442c74fd58a3e181a7e9c26d055a081a7e8c15702b20ae27e7c1b303c13f361c984729f9718e416885690ca53f263ae83049f8f1d741814fc582c63f0e16681da8de31e5c3784fc1864a0c9c2394fbf87d210527dec21b1f7706cc16682b88ebb3edc38246a78d4e1cf420a470b8a060cfa2cbc78f0da916562ca84d90b2d1a96352870a8d2b1a543ae84cc8dcf1df43734fb981c200827dbc7970f293ed63818fb38f461b027d8c7a90d931d6436447a18f461e827d7c2cd03b93eb618389f58f421e8c381430b891e124c4fa430986160a2c18444b987220ed225bc4b9088e12da7d5c2d70611) (ReplayFast.packedGroup 6 0x1d3e0a890148e9b18c4813474b892e40a21d2c3d9074904fe098813e82c305440b0413d826204f209dc131027506260a981888303054c0c0434f86360d3a0c2c1530309060e0a981828cbb18cc32e46598c66196232bc6330cad1c363188fe28c8f18c4323434b86360d2a1a8c31b06a1192631886488cb718cc32d433f8c360cfa365c70d0d951cee3ac87568e031d6439d469d8e021a72358c7010d610fae3a783ea8e431d3c39045358efa14d2393c77d0e4d1bf63cb86fc8d271e5c34947258f2e1c9237fc7a30dfd1bce3d186f28e931dec3c347338f0a1cca359c7910d65002e3c7800a8a6b1dbc29a44cd8ec613323a3c761099911563a684548e8b1d2422a47358e96115237fc74508a91bf63a3845487d71cd41f542998dfe0a6237dc6fd05311a4e37d829880171a4c005469d8d3a002a6f4c64b09fa42723c4c51d00c20f14833476d8a420d6a39fc05b21dd1b7e03090c084d70c8c13542518646094236dc1552109057e27b815e8dab018483446bd864a407a2d3c49d205503a609a80e88a8718f42d341bd82ae06f21cac325072905f60aa817c82f705540bd417782aa05da0bcc15502f10cee190833a86830c841a043f38c7e150a1b0c32306c1089e0ac8226864f0c9c1f9417582aa05d20a3c133028d194e31c8652867b0c8419e433986420ce234bc3212011178e2438fca86bb016c0308e1283cb0ab41538264816302c476a86d500b60792058c0e501620dfc76f40b186460394058806506ba107476f41e58e7e386a0efc1df053e0792265c37d1ff902c67418ea51d8e02c476f410989e214aa058c0e521c20394770805d0daa1c44774851304aa3adc0ca860b0dbe1c043b68789216637a43098ee721323b3c30884cb0db61dec35e86d70f221acc34b85e31caa00e412090a90aea0364325810901623b8a6f4d0570a523b822f1c0e502a6036c06a8ee51bd1132e0728ee10632132c76785e321324442859c0e506fe019c191840706b942c601e837d010942360338ffc87f306541fc47958a423ff2388c37f0646106c13546d581ca3b8476a86d50e221e541b283691dbe3b3c84c8ee70c2642c23cacedf1d6e1b5482b8ee11daa14448468ee91d4a06543ca878f0eca14aa856c5370ad5423682b8ec70e221b543088ee11daa144420f82611d4a18240ca83f9217d1c6685590668e233adc36a86110e220d9487b8ede8e233a0c752871120ae3b7a388ced51dc20654288831b0e221c0436f90c1020a0d3c390874f0ed642ca36acedf1d8e18ac75b86d50e323952843c4ff21a11c6638c836501ca3b8476a83691d9e00f4752819502a6144406a80d31bd2386c04381eb030a1b5c3c890f29dcb00b484646d59d4a3b8475b819501ca3b5482b851121423a0c29487650f1e1b5484b8ee51dd11c6675b80e520ae3a940a98ee11daa14440ca90870eca1e3c36a818503d643820c3c1530a220c6c84387650f1e1b5438c90ad030d3ef61798fbca1e700b419086b3220a0cea772cee10c16094c77250b39dc2144485950cb8e021b7a863c65f0c1142ce0ca852aa14300e4817505987260eea82bc0e51dc213ac27890f2a02f06540a9901703da415a772c153030a079c0f68ee50a3e197c851906e8e7f034c07245e18a3e1782388cee10a221db429543f982a607b482c43f5a0aa14aa1a6c03d0702423a198c4a520310cbe019831b0dae1b7c3c887010e221c8c1978331069e0d341fc83f5092a0e3c22a873f0829427e850852aa12718ac8574dab8ea61cde3cb87368c3b187489140e581ca3ada526c31906611e3631484408d5f054c0c345e18cbe181219fc4fd218d039676f80e50c563b1a188c153213d039685983231dbe36ac77080e506ca0ddc7678311083a3a0c0928e55008e0cfc26780171ff90c4676f80e506ca42ba072d0b31dbe36ac3578e5501ca107487d40e59b563b7c0d390b30d5e3954763912b004e3b840cf81251d0642bc0728ee900ee1e3435840e580da148c86c826106220a1408f85e101ca093a3c6c7010eda432a39fc73f0f1a1d22357d0b31dbe069c6d58ee1033e3b1c357841b083a3ba4741850f00a2449c52690f52125449e77086131dce090488cc31705111abe76f8ec7216636ac770819f0d5e3a0c03680e1023e094c1308ea51dd2054c2898053030e1b7c380876d21961102888c6131dcd432e770819f22211abe770819f00a23a9435784db099e148c29090cb1dd23b947738613212e415480b46af9dc2067c89686af00ed43d688c837b1d9d1abe77085130d5e1d3c36e912721e944b60158ecf002e0dec7fe512b80a63a92894c5132179449e0358ff8a24b13c488ec50d0a5542ce76f8dab1dc2067c76a837121663b1c31186291dd23b9c892876b0e9e1abc88e80550636188c7748ee106e2067c3148ee7224a1d943c787190a323a0c288834f080e1b5407091191d9e011c07b8273023e3a9403490f5a17a386a859cdab1daa015477083710a220c6c0d3819f1d4a3b1c8598407069e1c843a786dd21ea4302892c4ef0c26421a891c5a10a06432a890c5370cbe163a88ed11d1ca9447e023902ea23b01547708371033e446e0138076a16342c4774511980563b840cf91178ed644563a786af00ed444e7f29086a2233b841bd8ecf09e2443e1b2910d8a1e14aa83ec6b120fa14aa213d07d0d61)) (q (ReplayFast.packedGroup 6 0x110670a836506fa387c70b8513020f065408487671fde036406a8ddc817b00141b280b108820f1402d80bd1d4e0e04754851120ce1c7439980d5150a0f8205ec00506ca110405887890e46432c38e86bb0a3a016c1e28343020e07ac05e81890e3604043c34107800a0d9422080b100b60f1475c838101aa041a3a4c39706811c6e3be80bc888300141b280b10e363a8c033837d08823aa406a8ea1150a378c1f08ee901b11c6e00280b10e921c6a703c4f5010e00c40e480991fea40ea38dceb506ca3b6471090151dc2165c3b281090e351d2602c837f01aa37ac7758eb90e92021c28981951de137b606c8fef0ece13c42934de782722cce256814e8efb04e43be81888e933b5c033874896630e7481a471b96620dfc38d4b319dae0df47684aed85ee0ae2545cfd90c1d291e276852693cf13fc1a049dd80ca41fa3d1c5211ff11d261e48ff90a423bba38fc0590f451c6e1c08ecc8e331884863469d8d3a3b82298c5970a6113e62d0861b0bc1110e24183b488830f247fc85211d590f1e29b864b0ad90d4682883e0820f3aec75987191bc903660188e4c817313e4526405780ae279c0808aec80af041408189dc800b036400280571c1a384c70f805d0a2638540ca80b9148e0d44082814b0d5e387422185970c2214c205cc057078e069205bc105069d015e06c800501623b9c083878701aa015c1e28ed91d463ad46f38e210a26021c5238103016d015e3c38057148638847f184411d52378c74e8511010e419c38e86bb0e6602e405d83e1020608241cb8a8507422cc4545803d1d56156c19e44418636015c0a990150f123a9438d871f0e46040407e81030e92432c0c481eb015e3aec6f286991f96008c759870b1d822ccc30884411d712cce5998621216a3b0a083cee701b20014058818b020e0f1476c8ea31d6a144c77085970eca04242958ecd09de3b6c84c8ed6820f1e1c02b81a5031601f406a8ded020e0d2c38e90390e661d947038ea91bc614447e58ea11c370f8429583971d0d381e74181011d49041e02b840f1c36041c7548eaf0a22188c83384430e3a12b476f41079d06041c7524ded9db23a8c75a8de70a26021c778478d810e02da3c3ce81078a381a1a8ca47020626e2135c1eb0309036606c8e13000a0364706878701623b5470f8ec700ce09ac289803d213238940428e2304aa184c0c584ef212a182a06ccee70f0e0014058878d00ae402480a8ec501b203546f68ecf1c42021c0f58195078a02ec35d871d06a2103c77b86230881036680a80b10f0e036484c8ef5000a1e3402b80d51bda3b3c04381eb1de206141e285971db21d9427785290c2242ba80ac5130a3a3b62804cea306da3aa277acef506da3b6a6f6cded06da379a778c1eb0f1d1e1e0588ee70f0d3a1e275833c9cfb103c7784e079cfa01647408e871cfe06547034fe39d923a7c0ca8eb096530fec5944fd3898240ea7e5c0310a223934855834e8e3300c472685110e313ba639987128a631d94297c531098214ba773c06720053b9625481469dbb0e4c049495b991e3244239478d9d0e0db474041c785e63f4a016c39f2075002e81d84c120cd0016016800f00ca1e3408f8253038e00dc01e80230162001470f8e191bba385c7098e4d0e1e165c36f81951c2900161e28ed91bce3b347518087063239340a980590e1e1c4c00586b50009071e01680b1007a071c4ad4ea580b61e2438e86bb017202f404381eb1bc9388676c8ea3032a3ad20e3c065038d2a166f1839f1d411e3603290028d733f94084469da0aa04220e3d00301b3388476c83731d9900b6032808500ca400c05880d901aa062c07d81a5005a071c1e283c7a12638720e3ced91c323a8c75a8de70a260f1c02c81eb1dc2021c10986d9016e0b6c377813d04223ecc0e383e38e060c120c0c10909e200cc3b38fef149903660c58065200602c43c38ed51d8a3b3c06a8181078a3b647518de71dc2144c0438597016e1e343b281391db6436c2778ed31db900b60c580d9005a0f8c34e84ad0c22110c70d402d9d3a00b47418a8504a6402a34ec69d0d72387a34ec35d1c0e1ae4754402d86ba0c6c70a8e9d1bca054c36a8e83010e00b4391825321721a720c0ced51d9e03641b6835d1d5206046f643e387c638647098ea50da90f8e1f1872f0b2e40e47728ed90daa3aa2772cee11d460d74771c51120cd3b8602c81eb0a26061276fc73307c53b16764836d1d893b5670f836d1c313b4e30985289d9f3ad41b68eba9d8f387c1b98e169d6f14448338ea5a0a20f8a741c6d51cab429c36f4e53878a06060f580870a3a1e3a06cce191bce021c7518eb503d6016406c80bb01c21aec08f86d904a60602726c39f206938861b683671da5386e1ae8e1d1d723a9c703c51d03d61e163c286d48d73144429787650ed240e4399906707c2016c1cb8ddd073e0e8470b8e21099313fc19e40d99d6a38647518e531bce054c0f58059005a021c05d86b90d761b640c0818504a6132408f80d90d312a161ae8e4f1c0e39343d1c7890a3a07ac3c247979fb217823c8c2530c1d1e3e05d8a8503091e1e76b836d1dd51e1639190cb03091df6129811c8a37146c82640b780b202da1fcc51307f11dee28990168b9f184c2e7476f809e44a23b1c05321791d86190909a8eb301848694519863614623abc6131eb9) (ReplayFast.packedGroup 6 0xd346ed86f780a201da059c34d02b6069c05946e78a26014c1df86e70d5d02ce0598f528dcf086416f81f90dce1bea059ceef069a376c79280530eda02cc77c802900ee1aac80286f71c0a416c7d24d8b8a261dde279852a8def034404b418780d61e52059c23b069a376c0c380b306ca1e5470f8f8c816702cc73d86e19ed61a6611e80088167061c0598f8d0476148420ccff9069a376c7d1841d1d5102ce0598fa4879b0e7c46b432f8282048a05cc3fb017102ce7b580971e4a14740c3834d1bb6014c3b680b31cfa08f474d8e7b1d9a43fc1a68ddb004e3c94029876d03e3445436e40b3812e3c9428e834d1bb6014c3b68d8b1b1a02cc74d81f11cf63b347d183cd1f521414314817b050a01241298f810d5e13c419743cd9d363c9428e834d1bb6014c3b68d8b1b1a13bc1e6817b00922a0c7c08253065e1aba1e6c51d0eda141c7c081f587f606020f8c18702aa025c02280e120ee05ec0ba84d5004241b404481e081670d346ed8f2500a61db40928e7b008a02ca0c3c34d1bb6025c79280530eda003403580691f1a3a6c7d283711ed639f4059c17b09d6061c3089118812f1db4059834d1bb6392c02780971f0200ac03b86a90b2e3c940f88f250a263e920f8c26b1ea502ce04b8edf1f01025e792834d1bb6392c0278d8b1b1a025c3b68fa501663be401481f10eee01da0f8c4f30052144c02786ab0d5240142cb874f02c21dbc1df86af04320b0c0f881f50df21b840e840b39e4a02cc023876d1f46392c283907d21d63e341b28e80812f3e94059804708323c94289834d1bb6392c043833b072e025c36b83cc812f0d346ed8025012d10661b2841889c3136c27044199e4a0d346ed8e4b1f4a144c0cb8fa70d52165c1e6c7631ea5037e02390ea81bb01040bc40b39cf63e8c1a68ddb024a02ca06dc507202d02ce7258fa5069a376c013804f1e4a065c20c80770d52165c1df81530a261abc0fa80b31f1a08ec2908e9b00da10747fc40b3804e013c03b86a920721aac18d904f069e0f34059869901b6037c06e82590dee105284dc30105051e1e3c38160a12b010406b5077808a090c83b5093808a1414122817aa10b010c19d507d86f643aa834c5030681416e2798eaaa0af141c02483408d7b023435e50558dde0842826c51106e200a4815c4f31f3540a629f81bca04f13cc2868e4d1d553e9e012804f00ed08ee11d86a90b2e3e9c3b6834d1bb63c9402983111ea508ee1a68ddb0476407e0298f2484773bbc1a68ddb04763814012876d00ed405e02490eaa02b00942868f9ba0fa01da777cfa508330d343bb8dda882f106420b847284773e941a68ddb04761dde1bc8f9a8e3b0e5c81d44c38eda0d3403b8dda84771c743b6834d1bb60344725804f00ee03447258fa71f4a14343b686a921221ddc3b58f530a56130c777823a9d9b0d346ed81251d991c9e0fb83be8e3b3e9c7cd871d07920344725471d9f4a008c1a68ddb00523be40158f81004e39ec3938fa909de1c747c68fa70a1a1db429587690e660f841cb869720130dec7d14ff581c21d2611e80f08e4f141c1228341014e05f238ecfa71f4a14343b6834d1bb601543939067209e1c74011802900561ccc77c8f810a0e3e6c3a483e09d5f14341e18eae9def011c385472787863e6a1d3ca4d207611f41f483a70e4e1cd2188c51706213bd613682829ddf0f247cd4edf869a376c1ba8f9a9db708f40bd4eb789f640ea016c4fb0059145628a80251d6d0fce1c883f29dab086c1334ecf8e2e1ac403b4ecd82823a6a763c0771d8b417c0c24eb78786413a754c1251d3539f61a68ddb024a3dac11e8e7a9c3f0dbc7cd434d81aa387c0418e1f03163dac7928f53069a3a6c02e8fa50a26068477c8e05005e070c3a786cd0b2e09ac7258063030a07b47d390050ece3aa43ca8f8d1f36394e1b6852a9c3f3e6c7028fa30eda387c729808506ca0dfc1c08f8d1f023e9428886b89ca71db47028f53007a00ec7c08ef903be070c75b4e1f9ea6013403380631f1a3c947298e4a8edb3d4c73e8fa4869b38147d18f530eda0d347c08e1f06ca0dfc7c68f9b1f4a144473e86b89c3f38147d1876d069a3e047a9908f00763be40ef8e1f03863e6c75bc39f077228223b6cf6b1f463d4c0c581a11df23e9479284f30386144c75586d1200a1bbc3b38f9b0a5608441b2836d03da3e347d3841d0ed93abe84f90669d5b40ec7f2852a9d5700bc0e190369d533e8c27884ef1f0242647d44ea58a0a05ea751c21120b614ba750c4cf1ff93a1e01d80849d0b0b347e74e83814e0ee2740cf530e3e3e6a73ec1951e49393680287670a55389606a83ba9c470f1475b4e2180c214741884e1f83363e9270ec05903d6144c1094e1b8a0e05ea70bc2a703c11a76283817888b7144c34e43bf8a26065c0c243b98772116c1df4e138cbe1e5a3c2c51d00c207b41e187849c1b15842ce4de389e2444c06c4ddd8a220db4833871d20721ccc3b28e1a950b39f474246b98d7203623c4c2f504cd1e1e1148008812f1acc04b477d80620e7c005473f89661bf43a9400b87c21cc43978fef2072002a38dc05b0e7e07bc87346bb8436091a220c1bb09d10c4e3b38526847707bc2bf410789b215aa05ec23b06260a22045c53f011606f2002c0bd1c2602c400284411c32147470a83651c3a0e0470f81071c2d))) (q (q (ReplayFast.packedGroup 6 0x64c1e94d85826e04cc0e48d85074644dc53e4d8583922e7c65881ed032628122bfc03b026e04d43c0818b0afe072438b8b9f19621de60f6851700a6084482981848e2f07241d188f08aff062c299803b16fa2f541e9c137026607b428b8053030a1b643bc857f019a2f1c1e48be882db04d409b816d0e2e05541e98021227a36140e4913317e1361615982a91b0a07fc66281ed0f7d450602a913f80ee109c084513d85420acc0f0871707a605b415481ff105e04dc0999137819a44f2898d13f22622fd238bc71702da0a8415981e1055207fc678913d105e44fc89b8bf4a27f070c0e48c9aa27b44f40f781eb199144f6238846708be11b4605913583da30b2678c1370266033238bc16d05420acc0f082a9026e04cc6768bd919e2320c0e681ff195220bc0fb80cd181d05b615082b303c211c422f816d19da2f641e983bb1906073441e83a119c10f4e5ec8ced05420acc0f08471026a117c09b81550f020f4c01083bd19b2062c19183a309ea00c466e913d110a40ec0418717172a1ac489a513d86d233a289dccb103d6305289bcbd5178e2f440f581c5105d0f4e09a8137226d05b60b682a105660784238813508be04dc1e981c503922f440aa878100420ef45f0832309aa2f940bc872b17d20d9c442913981060e12763c137026603340f38ec6a26f05e40aa84d500410f4e15082b303c205b41e9845f08e20ef4395883ca1770b6c182483d826a04dc41d883d00411cae39583a1073a2f82395cbe90746347a1e9c2a10566078409a813706421ee4010439b8736066c0ca8c7e8737325c0c68cc082db0a8415981e108e204d422f813717ea33141cd802102aa135c64d81c3031a20641e98d2d02da0eec19e416d89ca137c2738135026e020c0b643d385420acc0f0815519362fd40e1847108be0ca41de913710750e6e15082b303c233145fa8577026e04cc19083231a5a3514018851d00c20e6c64d81c309f6063481b83d30d990e6e26a8179073635d21e9c59704d6061485d8c2a8737062c66283231a8a018428e83211a5a00c45bd82b3025e0aa41b484f12272401c3908a4d20760364833834f08fa0e6c1f484950dfa1cac1e980ad03d607f43df51398a3a1dac7298d58a26f0e7c6ac513580aa01da726c19b1c9a1d3a899cbf917ea13b415082b303c22f6409a82a9026e2f540ff81ed105e07145e881550f0200845f0832317ca01841b483f8905f04d409b882f105a0082898c1c517a104ee081813aa25f08fc0bb416d834e0554010816d09d144b62a7855909d144ae23d8fc90c9144a631f853d08e5449e0ab81fca24704340898020a23306e410151158b7a170c274511389223aac80d84b2963312342488b18a223136c26785ca9d570b8c755510586a60e0a87fc46908c610c287ec13f21f71b0425942ef85de0bf43474dd39eea374c1b58f8488030fa420041d1857e082c0e8509f853e0a6c84f420580d610da100c205054e08023a6c47920121d320e8c1b103a143de2ae83b4a1eb07940ff4b2f8b5e16cc59750f388f61c323ccc3ef01d11ce639c8798a1df0ba424f865aa1db0b0c0ae822e8dd314040bc46c7815a1b1a0fcc6e903f1439e28081768dd31b2437450e1853e0a6c14e81ff21b7197c13244af88ee12ba755c4911d55434e240874c8e731ce420050d18ab61544274509d892e4272863c2dd0cb1430616285b50c8d42fe3a08414a17b028c04f8020a173086c12550b588c60eea859c3b7215f13fc8754fc79f8e191a766c49f1d993a6e23f86151d36191a855c469077542a62c482fb03fd429e3d0865a9e07063c781509f818a07f284ec5d50cb141de280817aa03f058c1245017871e0f4a804c79d1f731cec2574fa983423a1a7d2c5611f47029c0f04f8d848215d2545c51f15153e067d8813e9ed715f432d45419f6e1c32048c1e1012215041ca4f53889e0ff2792c24f1df30ab40ee4eef88fe16b43234edf8bbe196212cc10504b13b361718eab8bae1962754c0c704053a6e35087988e831d043d44e7b8a46423270fc39508e5381602384c89bb703ec2e882668edb01b480146fb89f63aaa370c03b02f1130e0348fb8883303843c0435f8a3a06121a6c6cf1d5508ee0f382530167101c0914097869a376c80f86e11f1a02cc73d823b0a42025c035841881670d346ed86e11f1a130c0598e05004a3e9411d8521012e01ac1af876d00ee42443b5852e816708ec04b81871d9a02cc77c804502aa0c8c04b806b011200840708e9b04763e94290835f069a376c01584f10df642443b58e1e898718447b580b31df201147d286e11f1a08ec290809700d60d7c3b6834d1bb608f47928f530a263b7c3b287690ed6165c37790910d5e094c1418301098600ac7544edf9f4a3c9428986e11f1a3e9411d8521012e01ac1af81870eda0424766d0091f013aa67c086db037e085270fcfa50476148404b806b06be1db429685131e491b861a68ddb1c3e009c73d80b30dc23be270fc34d1bb63e941b8851109861aa42cb90391c3e0d3a740c6110a5d048e0a0806921fa048a73ec06921d9387e2038e7d1d023a6c3b680971e4a1b7c129811d2016387a740c76d020a1b7c7924e7d8eda025c0348f251d36041436f4e4b89e600a435586a9200a165c3a78161077e0b0c0d886e69c3f3b3473d4d8d80521b3c82d46fb8eda) (ReplayFast.packedGroup 6 0x36340298cbc98cb00b40408cf5026633e463284bf029e0c5c6434c65815e00b40408cf50b36311e1918135026e05543c08021008a1dd461f804b024a31923bac323033e1dd43b38fef188e0364092804b18d91dd689281090a16143c3ba8d90988f04d409b81550f0200840228c4701b230fa7d3c02500ee014c028804b18b933e60cf81c320b63634368804f00a21bbc10881e7009633c46024cf5833e30ee5f68c3b19f22f440148cf521221dac6c58bd499eb01dc0288cf499f3067c61d8323026a04dc0aa8021008a2f2c0928cf580962f3a61dc135026e2f9461d851100aa1e045f0802b227d30ee5e88be50f0f0154826471b80c20fe2306c087079e1c6a040c02d010218345cf8baf16fa2ea43c386b896f3166c28f91208f0f142c287851117862e943bac41b1ff11b9e0cd905a8c1b2df401680af056604d415081370f02076c5c681c30336409c5dd85370b3613fc1908135026e15bc5468845066a00820e5c055069d05de09a804501e502060ca8b90805b00b4674817701022e520bbc02d02ee33a401d81c1990606446544081832e32a2016cce902ee00b40408b9506f23382040c03d19b20dcc670404b826a04cc20e811a805b05dc5ec847108be00b401e8cd919c20edc1cf88d701022562016cce902ee072c016802319ca2e540e08077009633520e5c4f109e633640248c8280971aac8028fef0046072c67c86230c1a33640258045187602e467a85a1047e172a025c02319061e1c025460d804601240238c8318760584114822b0c1a33d20e5d0910ed644320e0c053195100b60bb802319d22f6405784eb09fe140427e8cd90382072c0258ce9172a0ddc641802d0da61e1a016d0070059072e67a8c8319b20a8415780391876093c1fd822b00fa28a20e0cc8319b233d415082af033a2e5401c8c3b049e0fec115892282ef33946748b7917b202bc09a812f026e33840bb802102aa135c6418ca9005e13cc28981910eea414c29587670eca1dac8028597212240dc0b081cb038242bc821837b172a337428a8fa70dcd414e26b836521d5361625f8317029d1dd66708bd919b20ef61b986b882ef33846748bd908e2117c190832319b20edc66e8373073e22141c280d90e261ccc1cf837301a60f841e28c0e805b00b4670416d826a04dc86a415f89b215ca057c16d015e05dc66c8049007a320c5ca815f033a33a20afc16d015e33b45ec817719b2012464181cd007a2e54011815f0da21b4c35a909119d233841d083790132001c03b4177815e2f64676816d05420acc0f0847108be0ca427a83a3077a1dd40e68c8319ca011461d803b172a008c6c2905320761c3c2cb913102ee141467a83fb12d944c60228c3b00762e5409a8133031604946308a830236094c20e8ca90dbe33726c2c03b172a3614829c37719d136164ac8045187600ec5ca8135026604946308cd51506046c1378439029d1dd622f847106520ef40578bd919da0e8c15082b303c223c2057c0af02da36145db803b19361dd46968bf5004644c48298d7506e63562898c19b1ae9414e37d86d3200e414a6c2c0af02da1dd469680231aea067c1bb91311b0a3312898c0af02da1dd46968bf51aea0ddc0cf8c2b1f4e1aac7f780d91ab1414e0168d588eeb008c024803d008e44c464d8bb718a206646b4812518ee35d43a786cd0b2e04d40998a830236094c20e8d450dbe33122bfc087013102be15082b303c205b4057857f08e2117c3ba83bb175207241d088f08eeb15fc238845f007a0ef401e87748aff008c5be803d00762f848988bd117e2066c3a786d3200e2cc45f440af815e05b42bf913717ca2fc4829819f0a42008c09a81370f022f841bb84ed17d22cc47f787670a56143c7fc8bed08363002829c57f00e205b4011913117a213dc0cc9053226544de2bf816d004641545f85133a26240dc5e8505580aa13b40cf83710a223e6a395cd291962067c6c2457f839201c40b6857f07421cac6aa8049033e02c482d90538da21bbc703c21103ce33c406b457f88e2117c1dd82a1056607842bf4d8580a6144c7634d3186ca0de40c38d40938b0e8c70348cb80e2035a3bac72b0afd1c5e3ba9007207502be15982a903fe02ba1e9d0550da102be0b682a1056607841e99131015e1c5c4658b8d138a1de463f4a7d892643f24e2cb8d033e325a465c717119606640cd8bb29197232c15082b303c205b41e980af0a6644c427b815f0da21dcc2a683a10dde271409b8133019a3072465c71705420acc0f0816d07a602bc898802317a22df427b8199206e1b342cb8bd500a60c4238bc2a1056607840b683d3015e44c438b8bd11196066c5f848cb89ee00f4299802314fa40da38bc45f08e205b401e83bd05420acc0f083d3015e14cc8988717119613dc0af8a7d8da21dcc395854c938b07bc10848cb807a322c1d1807d14111c5e01e871719160e8c53e81ed18fd1c5e01e819b11e20e8c69440afa26211c422f8bf9193e02bc38b8bbb007a0ef469883a31412066c6bc4717815e066446540af97f2008c238845f0316057c36886b5077635741d0847108ce117c2368137026629f44e28099015e033461643d385420acc0f08471026a117c09b8781077a0f4c698871717f115fe0e488f087a7117c2388137026a1e041de816d00760a8415981e10a6615fc6c28b7d17aa)) (q (ReplayFast.packedGroup 6 0x7ac502457f86de1452260c1ed22060c42157c02d09822e040358ba5172214740348b8916fa2e5402680191766065415781ed17762ea41b687590d722f0c5cf851f0afe14dc3b08bbf09de394c3b2859720721b7c1a78b9904a6101c38c457f805a13045c0806b174a2ecc5d4836d172a2e440ca8b7d08e20acc150845f026607845db83bb03920e845048a89035636141c442af97022e445ca8bb3032a01ac5d2851d00d2013400c81850dae1b642cb8fef0dde1d942658bb7018a0abc2bf8ba9032a1474729878501b213bc5dd8b9f177e14dc28f87608aff2e941b68ba8855f2e245c88ba508ce0aa4157846d178609b421b840f04aa2a82265c1c90421130605680d687af04d40138c650e922f2a1a6c03509f60d3437d43d388623b9a1aecd251aca0da469f434d9fd240ea04cc36d06e6346a040c3d30dcd001e1cf8006805b1ab41ae82a10566216c0ed8099010200b405783d7069a0e6c40d802f0386209437386d10da61ad480384c101b244ea260c4ff007a1304041833d072e15fc60c803d02da132a412cc2703d6330240dcc7f03d6301a1a6c2a9056607f43de8099005a0f5c15482b303fa0d74150885b03b60204238813508be04dc40e83b710360d34010839b104a070c6458373192d209603e8a04903b04d409b8321007a008240dc099005a0aa415981fd06ba216c0408471026a117c09b83b7069a00841cd807f00fa28521ebc2a9056607f41ae885b013202040168be517aa2f1c5e8818d03d60c8c09a813707ae05b40108ffd010620721ebc47108be00f41db807f00fa286450a83d7142d0d7642d8099010200b41598135055204dc40d86ad03fa0d745ea8bc717a206341e281eb1432216403e802086bb0aa415986ad03fa11c440d82a110b6076c04c8081005a02bc22f8857104a0edc4ac839f106e0d740e1807f15110d7663f835d180e14741e2808703d643a241bc135026e008441e8a7f111d209615482b303fa215c09a8137007a00841cd8825010620dc53f8886904b20644128a7f83860f14603485786ce256401e885692b3322c60a8cb103860f140f58a7e90af0d94857482f85660aa464f481b8d5a0acc42d847108be0c841db8099005a0aa40fe881b105e0e6c42b8cc1196214441b686b890b70264040802d08e20acc09a82a908be04dc0aa878100760edc010834d0d5a07f440d882f10ae33046058cb106da0f1402d877c90af14740f58c1506ce309c0ca86b8905f215c42d839f078a305240dcbd5178e1d8e1e281eb10b51ab60698080869b0c8c040802d17ca346c1cf80d3064632d415982a903fa30640f588568133020409a8137013234e4191834d02aa00ec010434d99722fa4040802d05660a8415481db0162070c0c680d303fa30740f58a0500fa20ba04cccb9010200b404c834d032a35521a6cbe9010200b41a680ae898304d409b8819103600821a6c51d00c204dc09980cd183a021c1358ef10dae0f3c8028d5d0a6e166c2c9816d1aaa00ec82d80b081330acc15480d303f9020601680810ec60d32003c36700620f843be8731000e1acc04c434d88e204d422f813717e22ecc6aa8d4106de1ab41a681c309810d365f88bb31aaa3504356836f08e204d422f8137069a130664b8781076e0e144ac434d8d5a01541b78025033201dc1a686ab09821acc2bf8c271d8e3302356c05506de009409a813702660e7c6948781192e06640e18077069a1ab426086ef209e0f148808c2699f304cc0a74cf583b615c2649c07720be0c423b1c343010200b409a813717e22ecc6aa8cc1004a064c0298cf51af21d8c6948781192e035c698834d09823b1a3b1c053032600941cf837500ee1aac3548fef0b2e40ec2608763030a324c6134cf580a6064c0128135026e07b418886d90dba1bbc848821100ee070c1ba8c970f0234a264fc1ff19e12f86012802b17c1321e819809898cb00a40128bd0988f165c3b18c26987719a40a7472b974a0da45cf40818e5602041b28c3b17520db486a8ba498770204395836506f20dc486a8d388e57020409a81370e561e043bac77506ee0de468f477597520dcc5cf472b810200b4099872b16fa2e340e1819b20b61b445d786ef042a0c0425f814e8e57067c1bc8be91aba02c40e1905b0da21bbc10881ed197102060168081033e30ec0168081190e1cac238845f026e04d46438781076e02bc2808155010200b4632819f064600843ba85370ade06fc0b28c471f4e1ab43778e070059324e0f38cf0988f0e2c525477588e2117c09b8135190e1e041db802d010231943ba8c471a4a0e2c1cf8b2a988f00b40408c47190d1dd609b81350f0235443ba8d1e990f00b40408cf520a6324c67c8c86992700b40408cf520a631940cf8c930162443464f850d0d72322c1bd81a71495443601680b11926020467a9053033e3e9c3558fef01b2322c1bd90d5830e035a67ac025033e144402a904f1b1a4352632c02d0102067c67a802518ca1cac829851100aa1e1c82790d581620f146038ec718fd414e0cf847108ce117c236895b1b1a41360298cb49b23346c3c38c8a8e5700940cf8471026a117c09b8781076e0e146c88d1b1a3e144482783c50e5630526c8c0251b2234e4288914098cb02040168cf508e204d422f813718ca35446438c930f0234941db838b1b230e7c4ac4c87833e) (ReplayFast.packedGroup 6 0xe9c097832306ba015c0578135026e18d41cb83b30da61c6c03b86ab0d523fbc2cb8495206a322c65881550ede0084035861c8e3704d409b804d00a600840aa8c7e8da70d741d3863500ae1c6c05783b3072e015c35590911fde1dac81a8d8b196118d609783a706ba015c09b80ab037e18d43a786d321221c6e03b8053009e03446054635815e04dc05581d900ae320c63f80530a2601dc35490910b2e1dac3b783bf021218d21d3c35d00e202bc011802b0052009c38d83a68c6b18740f38958874f322c61f8501137207640be823d035504be1ae8057015e04bc011802b0052009c1d383b31b2230fc28081d902fa08f467e43a7826e02ac0ec8858825f18d41d38057015e34e402a80770d563fbc097839717a21ad2097c05700aa01dc35590051fde02bc04a8137015606fc0ec874f025e21664f38c8a8c6b0e9c02b86350d5601dc02a804f01a2306231ac09500ae02bc238846708be11b409b8fef200a216431a9035072e02ac0df81d90e9e04bc4ad4859815e1c6e27f86fb87660d0231ac057015e364468d815b0a22413c06883c50c390e9e020803f0086025402b83a70d5601dc02a904c874f015c6c890051fde015c2788a4d025e310c647815181de0582097c4f10632015c09780550a2201dc82786a9212240e43b5834f074e18d431b8b7702a21a5224ac3970766338481a8cd8874f125428884f11ca640ec1c783a68d6b0ecc68f461d826e305460383b303b202aa28ac053001a008c76343d787660e121aec0570df60d7435a83d717aa32d4664851519710f5e02b802d11960d7437d86b507ae01a442c8be1004a009c5ec8be5179e2fe45e5871b09de2f7430e8bfc90b3144c016804d00ae01dc3548597077e223c0f68cdd10b2413a447cd6d1776343a1ebc02d009a33a45f88cc11af20094649435d97d202bc29b802d119601a437d8057111e2df41eb8d41198231cc3ac835d1b010f5e37d88cb111e00b4026800d00ae2f0c36e909107ae01da5e1c0570df6232c5f48b7d015e14dc016806921920d745e18cb518d2425c6a64bc3805a232c034804d1785223e4478d5506e234e25e1c057179e00945fa8bc3198231cc3ac8d8097eb142c1b8878700ee1aa484890390ed614bc295861109de2fd462e8c6d0a3631ea5fac519194a365468a823f22212f3e5f88bcf17aa30041b8875887af00941eb8bdc97d3166c05740b78b2e40e405b86de978f30c428f8bc697a313c481d4bc78a6e197c2cd85908d6b1ad41b88bc386de355235ac6b51a811bee01680710df52ede6608cc9224a32c237dc06b01ad015e05786fb00ae062c1578b95176626e40cd8b8c937301044dc4b27976e2c9c5d94bbf8c0209b234dc69b22112ede5db8cc1031e325a5dbc197033a31fa593cb9103222e324dcc50103b205e23c7c07b0735015e3c780571a0d1e3e02b8cd5032a32b23b0c0cf0059015e02b839b00ca3174630819518e51d26144864b049d015e02b800d006e00b20e0c0f3049d015e02b81c08737035401641c1873607046744057831614040bd817903b2015c016807b215d0d7628f859280af0764016807b06ba00b4033806300ad0d76238845f076e00b4031806719c2303c5ec8cd919ba0f14593405785520acc0fe802d009a1d8402b84ad0e91015e07d846708da04cc67c826f04fa1114217835d00ad02be0578d588ec700e407940af8ec602bc06a8bf48ec72edc3c78763193633b40cc89b91856013c01480770d52165c6628ee11ae92eee0998d84955713ec01a86cf8d9e40da3b1c0af17ea04d409b8155008233145dd8aab0f02008469683231a8a018428e8ced0ec6033c5db802b03263b1a3b1c0af17ea04dc0208135155633b40aa80210646351466282b3055230ac0fe876295572aac63b8bc319d92aae5df8d451776331407d89b918562aac6764bc3977e35145dd8cc500d201946158bb703261c7a555c2b3055202b41e281eb00de07f403d8aaa977f2eec662806700d62edc6158bbf1a5a33b40c9845b1ae92efe0358c2b00ce2edc0268bbb198a0acc1548bbf19da07f40f58193142a0dec6b44bbf98562eec66280af17ea01040c58d751a1633b40f5876f0db21b743779091042201dc0df80270db608f46284bbb97762efc0338d4506da35d25dfc0af17ea01040aa8135026e1e0401083231a5a0d9c6a24b7b81aa0e124dcc0af01a22fd2057cbbf198a26e45db80af032633b2057cd7513722edc012805300ee1aa481c85970d563fbc5bd80af185604d409b851301b21abc696878100d601a46a280b718ed2dee4dc8bb7004a02bc5bd812f193635d41bc819d09e63314029901500ee36347254bbf93722eee3c78bb6937302bc6158095137102be04a8bbb176e2efc1e28d4500ce02ba5dfccc5015a0acc1548ced03fa07ac4854b27873e0d9c03d8b26977702b404a88ca8f1f0de46ba451783ee145c1e4878e9733063c1bc851320552df6062802c94ff127c09f49b980c602ba4acc06b19e1223e1b78d3090b713b40cb852a90b333841e18cdc90af3ed4182483d9486285405a89b8906f309c1b68c1890370f1450c47498e9232d40ca8d408ec3309c0ca8c0a8e931d846aa83c50e911d860ca871919711d26412890a8e330db471146fb8df632a40cf8cc08df7064c0cb8ce88d73127c7668fb120591ad61bc8d388d5b)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc6548a7e995b0d942964ca99f6243ba652c2f91f752df62ad8b7c993f17d408a82669937127c8164c9785ae0c12649c21d01c2091a647c2ad049d322e160864698ff18043304c7b83660b3c2af8653047e077263bc49b12fd153e2a783f298e71a7412641e3859a078c1234c6d82c6077a634c5c102d60932632c56103bd3186325824a98bb126c7b547ab972a1eaa628cfb10279313632c8ddb0279311e0ac8bfc988706cc85446c7a1de1b1c53f4c3f88ae42d261bc63f036e0ae2618c2cd02e217041244c2d8aee1672615c1630349309e09a821d1f7530060658c00984316b474d4c1d922205fc46f4c19891211ca60ac5c50495303e16d88570e55302e0828128978f0ccc5e34c07855a0a7c1598440980b0ab414f8248980303240104843843e150a34dc69b01712106124824b008a05e22f6c841108613a2198c5ed06612ff610e802083f3169c17281f897f31afc0954b9f8bfe2e7a5facbc7001a00f47fc8388837b0e441c981bc97e3010c1c544419fa2110415c4bed8d3a093a5f4c28717cb058c0d34be1843e0ae25eec32106460e0a5ecc21f049d2f5615c8fd1036e13a25e8c17103bd2f3e42b902c9797007408f4bc787160e0c0338ff89787023c0de4bbb82de077a5dbc23105712ece25482fd0cc12e962c684e8973f17e42744b99836e0fca5cac6a506092e462c583f28dcb0bd415c41d18dca0742369c1630da6091a37dc6cb0df52e3624c813c971305ac0d64b858bd209922f9c21b111d078e15681e28bd317a42f984e89703085c125478984361e225bec2cd02e206cc0ee45838b06161c274477d86ce1df25bbc63320390d761b6835c8a2f016428b485b8a26216a555c2c1225528661b68eae93cf0db46f149e3832a38724adc5111ca525661b68fca87eb13bc1fa413b893204ea447c2cd203d1e1e0cd90268e4f06743c3463780a61c9a05ec627017909ae02c826a87d70c7c1f545358c6e14d232cc49f0cb11e3e171878e910f00d475b435f80c20d7a42cc505225d20f623f90c0817300cc05c4837808e41f2417c1951dc1146602f8518904b3d843098f5e83b314040ec469d80921a7236dc0490db5206e1748fb30f42127c32c813d0ba203ec218465985d219623c7c4971dbd1dd624884b28edf2fbc5f6847281eb03d409e4761854e0a6c0ee472b8932040c09e471d8966406c32c471b85e607f237dc38f08fa1152369c2ad053a058c0ee46b5859a3be412446ab85823bba2f5c4090df917962f585e4875f0bf477241d9808207640be43a987520ebc23943bf80a60efa28ac065201511b6081810513c5119e20d860888b714dc290858e87eb143c309852c86bb018475742af801a3ff20a8c3f50309012e03480cc8047008c0258baf02a2018c3b0415185520acc011839b03fa01e403380571a7e33946108cbd03d6206c6a8409989f60d72011c0990046019c1cd40af814e15aa04cc04b00ae0264011837b173e2ecc5ca83651722144c22d810917021d940358597015e14844ac8ff903ce10740c2805d171102be035882e8133012c5d9804b055e02bc843877500962ecc02580af055e421c5cf8b9500ae2e44068845b1701008e04c804b0a2a1ad405782af210e1cac5cf84f1174a144402b8ba91ca61d9c3b2903908ce40147f784f1004600fc0208a4d170a05445c6446780960abc233804d08da419a233c46708db0f14355409981320e6a233c135026e221c444802081331ad428a8057015e0acc154813300c607f42338d3918321b4c38d809888cf015c28a86b50df60aa4159806303fa119c2388065015e117c236871d183a302c602836d0f0a1d645e38c2c8e3b015c28a86b505520acc03181fd02661b4c057836906da347c38dc4ff20851bee15482b300c607f40998cdd19c2303c1b686d380f220f235acd4100962ecc674805705660aa46aa839b00c61ad441b81fd104a0f1403c8a188a2b1e3c28a46b580c6330438f8c2686bb00d41ae45158096145415746ab81a22e0228ac0af01ca0e1224ac03509f640da1d3c01b20d50d7681d8fe9206d04be068802c809701c4057835d00960d94843877500960d740578365210e34a41ba8d5480970d7402b804b19d204bc694802b198212546a083a70a3a014c03b8515188e1aa21d3c04b1982014c1ae812f1a5200ac0388057015e0e9c03b8c970d5614044dc81d902fa3fbc0d5823d047e313405c8d7c892b012c660805306ba33a40978d290056015c0578137092a003403583a7184e01dc64b86ab0d5207647f78597015609ac1cb8fd2892b0c8c025835d026a04dc24a8c9702aa0104010449586ba012c660805700a604bc694802b00ee1aac8028fef09f60e9c5268161007e03bc62643a7825e34a427d802b00ae04dc03b8aab0d5606fc7f7871d015504be05780e589fe010c37d404b86ba01c40578137009604bc011802b00521ad405581d901c904be025812f00ae1254026806b19c20e9c65c4495809632e40298ce100ae144c76383a7983a07c43b7405180a60fe2025c495001a0e9c09780570da601dc029805118ba012c65e46d386ba1254020803f008600441d3812f00ae42443b586d30e36014c5cc471ba1221dac3558fef0646015c0578cb1176e30dc29b852101720424666850f09fa33442d084e88da7322c63f863589e21876289852a892b) (ReplayFast.packedGroup 6 0xff65ca875a873316b4240863107d2123425787510ea61cdc7db83fd0c8e190c14783990dfd45662df913e97970c145e58708a2af03e475743f38aa60fca8aac2bd0609454e24684b28e7320f42da8738a0f30b9c38e45ef84e617ba615c27f18551c6602d871898bb186c83c4b9183762e421f8c2e718b9089611283f085430acc011854505420782005c3670015146e030851aa2a33c040cb8f449e37066c0c68f1a946b40b451a514f88ee429e24890a70965371e6e383731ba93d261248ef7048d38ae7a48e2b1c8e07b47184f499e423d24780514d858e191a8a5c01d01e51eae15f87aa82e705cc28449bf8922124c4df5149a1a623ba8a3c7e30ffe16b43fc51458922124c24689fca2870b6c395514185d22dda874d0e91e5544260b88508a207440c6e391091ba9436e86d8dd5032a36ca1b0c4cf06c144fe16786529f733ee43d4513d89221dd416e90a7a14e1d42812c49105ba409289dc4b701f20c2289bc0e301e544360aa910ca2670e14190833309d144c666e823719d62e5c897c197195544ae16e8b769b6f36dc66b478786f21e1a890c3771ee51b9609986e49b6f2e6c0cf8d0899b333646db5103a2063dec1b58f88a21b055c0ee510986d23732881c37106ee3dba880c47b08ee229a67ec2c119f943f62808572a1f7036c1dc4dff838a070c6ff50e99b7a067c7ae50db8326067c78f4b1388f611dc58950c59f6a0c1a860cfed0c8d3c2e74a8f6104aa3c2a380c7010e1142d623c847712d936fe2eb8938846b0b3411a489388f211dc4494db1859e4454329471d89221c7266cccd91b7e06546d84dbf99b236fa851c627049d41f61728bb6a0d705540d1505f807e02aa82dc0a50041414e23d88e4a09f1404370415f899e057a6c2c2ad053e36125eac2cd17a9413623d8477132140ce7c18f8f06e23742815c2f70cc13c961668f24a05313fc19c5027854a0a6c127501f8072093a4e1c9b31385407616083049d3f0afc16088fe976f124c87d813c95db2e7c3304237846e2eda0cec63b04362bb20c7c18f1d3e06440ce8db09d3f36a40cb8e9e831f3b24786818f1b7d406e80d901d032206746d9501d9b5a065c753501b9dd637540c78f1ea02b140c2e24fc9855a0a7c1274db79df636dc0cb8f2c9f8f01a46664b0588f611e45824bfd9fa22ff415c4f2183de07ac7904f4983ee3d2226dc4db099e17124e3c2c11f8d270e4db89c70412270a6f9c6ab05823f225a1cfb721a527066f981cd1d711b0625a86c1027d26d623d847908ee2d0a4d9c9c1136a082c4d949c1841a083c4e0500789260b6c87e4d1b8496168460acd1b18293fa67488db9024a39725e5c73b096d10462468410802b00545e546c78f423ecc0d982f30d8d2d8e34e90e70b920ee2572c5050b8d2b7656e8b6315c92b762d78adc9fc309e40f2871a98d309fc6344de38eba0c0a32ec2e30cb92a5e1798de282bb29b40ae8a9695bb16b456e422d857a08b27b5c2211ed53f4e16086489f970fbc07482b108e5169629185a49f4f03bc200469383620b0c3494f8189b6428a7b5c2792101341e1748d072139071e05681c69e073f8429b8590968b2db45a28a969df30b4415c4ef1866e0ee2772c5010ad52d8e2d98b6299370ba464d4ca985e632a26b6c2dd1ad90fc61f885429dc3137c272858e9dbf3ecc3d086c69d9b0af4757465d892e1972763c0ef13153ade0aa81a482cb059405481de8b23133c2c84eaf85ba0c1274dc7030f42427257fc2d705ba2bfa0e3c0fb0ba215dc0e34e538b42181a63fc2f718fd33c617a8cf09c971c6c1008e23855a436a0fdc1fb0e35387605681fc83f70ab4840408f83f6023a703c2e30bbe1bd43c7417b8a0200ec0bd4de39f661e8462682ad0d8f0ba43634ba58092386a5b9c1e103ba01047524b69833606646df403f808200fc1234b6796ce2dcc2ec8b6896cf175c2ef8b66839f0afc0e7458b8b162e926ddc2cf1082194a6d7d02f1a8136561678013222a364612580450491363624f82e9027929fe1748a7e9b1700f41dc4d859a8200ec1234c9b860a3ed464d4d81976609841d74b458a962d126bec353071135e62bb80ad040135d627e856c9adb1eac32d4d6982ae07fa6aed08100d208026acc4a50cc135567978eb1039a37ba6a6d0ef05d2127c7c04d45833a36da6a0c2471a3605e269fcfd702f134e6280856c9a6315dc32b465d8bbe19725c2c21b0b822e12696c63f218906be37c81af040534a6088810b00412f8631e8be0811f023c81442598bb20962692c3ef08e50c1e15f83069a3f1b1435f8128993f0bd464f40dd9a3603741234c4d893e0ba47d987a11899346e123850504951b9610d86e49a2b1d9c2944841849214044204d0f858e3bba685c4870aba194a683c7a90d921caa67ec2dd060d33e6253814699e3129c08a81468a9f16042a74ced89523f02674c3e901eb126407a4ce58b3e1a6a66eccdd1d763c0c6dd4cdd99ba065c0ce8e9c99c3018c0fe4235855a08d40ee4cc9859a08c46644cdd9b4e06446d74cd9833e064c7864bf997f21b1266ac3ed0bce16ec4214c5185d2127c62890ee99a30da46e54ca985d232a2666c21b04c533260ea82b88233019408c4cc5855a076a660c32708e532f6173909c997308cc15c45ef843617bc1324cb5992632c6032811e995306cc0fe8fdb015a)) (q (ReplayFast.packedGroup 6 0x14b609185970eca08ec2899181031618f431c852d0c3a141c2138a998a0e0c840aa8a9909de35c230ec5131a4e0ddc084452d8246165c3b286dd212208ec28991810316055428d861d0642141c54c805309da13bc2968cf71a9636241bc910706f6421c5ff4a9995320de42954a998c7e11bc15b846508ba34ec6b085a51da6358a30ed1810a36048c2cb87650476062c8b8861d06f20ddc690412380a608ec0c5812306ca0de41b88a9895cb014c54ccce3105e0c44303cd5f1a76061c60f452d89de358228dc63d0c7208fc3148ae482474604197818b230208ec091852d0c0e1dac848851b00a6062c8c0823b024614b43b590910eca40e4188882f0a261abc12983bf03ce34cc60b8a99212e319c034917f1a3a4194203900b00ee009c6204a999a6618fc31d917b1a6d181e8b8818b0c3914b628980530d5e094c31e863b19b613c41978cf7153214b41fa861119f6339c30384670c6e337a54cc02b222d0cbe31e86391531048e11d9181031618fc237863d056e119422e863902aa0c842838123065e1e042d28cfb07ea33dc54cc23f0c4e2b923c0c32f22ee014c66f86370b9a33da31bc4ef07ea33ec28f8cf31432338a2e6c5070c7a18e4213c23f0b990cbe8bb851300a61abc129876520720cbc67985210a3e337c67d8ee3212e318c8c98c11078a338a197c63718221dac848805300ee00940688bda8247014c11d85132302062c1888123065e08fc11e8d8f18aa13bc01384198a56109c8ad432f80a60c444178c2f0a0e0c8428986af04a618fc23782b708ca117431d81550832364c2d28d490ed2441c5fd81d91b0e216c3b2903920ca041463c8069065d1da6354909120721dac832852f080e1844304441980a60c444178c2f22ee18f431c85d1212e149463c806b065e2fec88390910ed60fd42978d8f0c222b92197c05303b202246c3878110b603843b58c552122446a091c23b105e45dc0c5851300a61abc8c0863d0c72147c20c8c4f220e0cbc091885b07ea085454c81d90ed22ffa54cc63d0c7236243b4ce8115c90856283863f0c7208fc0b18d8917fe0ecc2b941238476062c8c0851300a61abc41791770a3e10641df81e7189e0cbc84b82530c761d943b490390dde419420385d90bbe048c13f816304f62a641058b24824708ec8c0818b0db606fc6018123042a3092601cc71042b0854315909a865f014c88382531866300c03b802718b208f40ec809710b61d9481c9065080e04141978c7c989f144c31e86390d52424481c876b20ca14bc29586110bb213bc59b8d96883345dc28f8521105e18f431c8c1b1a9e425c635841921221dac1fa852f1a96184459bc23f15c910660348053220e01dc5f380270112106462247598e461ac48ad451b8056456a11dd19923020f4c5da8cc300a633ac0c5823b1af60c4436e84c1212206fc03b802b004e34ac627823d0db508ee8c083d31aae46648ca8cc303161c7c11d806b0a42061c7fc9177071610e426ec31720e508ee67583d30316350c11d9177231e146c6c1423b9a86147467583d3176a014c0c5815509ba147c6c1875918ea146c0248b3722b608ec354507584a6410259bc069004a009c5f99075189d146e6a1851d176a355c029863b1a560e14015915b0a361aa459b859720721abc2ef90648e3f330c675863f056a0aac31d81fd1852166438f919d8a42350a8ccc3d3176a46648cb8d2aa33718fc15a82ab0c7614840c381fd0b3146661b280daa32b46548c0519786ea355a8cac62b1acd464e81c9065080e41028c8d1770a4235ec0df8053098233aa197c06901c20cba8c7c63d0c761814303840704a63954832518d8c7e11bc15b846508ba34dc68e83230b49461e0128027179908ee2cb90390dbe061411d834ea3030f4c0d55173874640ea307c41b0c1d0f4e0d091732302461c1e951899a4e0dcc6a951879a0a0d94388918687a746048b9836503420f4c8c3c0db1a020da467f43d3a30e45cc1b2846508d60f4c8c3918122e606840c58067064600ec31f82b508de0aac31d82b108d6055406a80d303fa024c01080e9106e462c8be9188a3170dcc681518999662f8c6908c171a66021c28b48378a0e20da8c3d17306ca461c8c4841d0ed946260d08d04a30f46048b9836501b646168c2836d06e634728c2cd3b06d234828c1c2110dd61bbc2cb876906be14a42778ccea3030684684517f8c7e18ec8be51738342342406981a122e6335c2cb8caf105e304a8bec5210b3145ce0d08cd70eca06840c591731a1145ee28f8598a2ef18fc31e81550642141c274517583ce16628b9c63f08de0adc232845d02aa45cc19186350a0e16948ba4635995e18d467f5173a2e645dc6808cff09e2256c68151798a22144c65b51778c7e18f40aa83210a0e13a428f91759a0a345c84c83f51a2545ce6808d11195e1e146814c25997e339c4178c24a2e313c42778d34a2df06540308150a2db01640ca81eb02a137ae0e28deaa2d7144c296516986ce0e7427a9067000240ea0a8c51302a1459e3ba80f9192d459616e847b095d2bb61798aeca2c70b347dd8c370b25458603290f8a2bf0e441dd515d84a6165c36f5107804a441a8adc053220f064c03b50658a3a419238bc3a300621c5c8834ae189223ee4863415d82ba2b825cac10105c22eda321c2dd07fa12d2257c2c10eea) (ReplayFast.packedGroup 6 0x134295876504a202cc31c863b06ba146e69b83cd996640e42cb831b02a61b7c83285dd0bbe1a5453c854714b90d760c08d2b09da348431f863d02aa0f34274851f19660d7469943cd86860e0c0c08d2b09da1444026852b0eca094418d80b30c7a18e441587ad1046151c34a861f105216ac2e28d3483eb34cc1e18a4283030f3428d803304a2013405981810a0a1b74288869903ea358234ccb311fca1a6236ecd571afe0e741fd8a5283030f3427a851b0066013431e86390dee144429581810ece0fec7f78b310db91bde1e684f50a8a146c01982510686013405982b50546355c1ce8a4120760e14389803b0ee605e40df90d71af60784067871e879b146c026863d0c720f346ad85011aae14440c083fb0dbb354c36e8d60879b1bdc1e680630c22359c059846f08ca117423589e70c1735ac4dc876e879b146c37b82510686013405983cd0c160fec1c18a448def094437b83cd1aee02cc390c9b917e50f3605983cc8def14441de851b0dee144402681f50c151bde31e86390a0a1b7631285c48d331444084460b816636244dc8bfe8a37182c28d86991a05187601891728c17146c30e860a8c6f1e146c3461d873e0e7434c8bdf016626e4686460f81aa2fda305c2510166235a28dc251016631243058c3d14a6312c059863914b6146c62b85ad0c562962305c0b3073a0e7c62989b91799018e282806286bf40e42cb863f0c7a18ec4108a5109d2147c6598d330daa15f41af44dd8c5613722edca4f148a16d451345cd8c761652296c0451db50f4e3158d0880c718f431c85c4809b0d9403183d30d2e0134296836f06d63482296cbab06ce2e82026c06306ca0f4c34b804d174e34741ba8d3a87a70d9406d8251816611bc22e83b713720ed211dd04917560dc469d4063809a018c8c28d43009a018c8c2825080c708ec026836501661a7434b81bf05560ad403181fd054618ec7d2859507a634ec60d8cb719be35241e485cc87a70aac15a81fd0c7616541e9852c8b9b07ac55d452d85560ad40fe8ceb0c7616542968cbb181a332c1e281ef157514b631d85950a5a307c61781ed07862aea296c63b0b2a35ec0f583cf15750f4e1b68ce3183e32ec2668d5e84a334ac1b38d5684770d94296404d86ca013412880b30475013602683d31a5614ce66180b30d3a33ac0c9919087a701341b2837907a50cbe308861319fe0cbc69a446781b634ca1e9c0db1a410946026836508cd0136191863f056a11bc31e82b708ca0aac22e863b0562055418c83d309e20ddc12885a509d2142c2908533009a01b4035806706b22e2c136820717062e4c5e28bbd04aa07dc0a98aa1153e2a8c0c485790bb6442a299c3d306ee0d941b98bab0a5b02cc74344cd832a0164260425187a60ddc1b285050a02133c278831905560ac41288ea1009a01b40338b8b17262ec45dc8bc11706144c8cd8bbd0a6607dc2668bc50622098c0ec44cd82a6167c12a84cd219606221e9c0b3232e2ed41b2823b80ce3a1a0ecc63d0c76148c30740f780562cc2059c3d30316460411d80b3172607646598519196e14b43b38fef01ed14b6278895b197503de059823b07a62e4c0ec8cb306ee46040c58cbf0a36333c07b876a8a330ddc65f851b199e0c4466983f50ece1dac7f780f7a12203da188c63d0c76188c29640f7805602e461c8045047a03dc07086f718bd07661e980b31726460411d818b03b232dc65d821588ca0c840aa850708ba18fc23782b70b4a334c1bc8cbf0a360dec41b8ccf18720fd4013876b2122049403b8c5f009a18720ecc3d301662e4c8c0823b031632fc091ccbb0a36333c277837100aa45dc0248a1912b6332c3b2876b0a3e40e48488cd30a3201dc62f80271fea30e2059c23b07a6048c10a85cd02460f4c11d818b03b21d942cb8b97042a2e9c0308311177a0d7c0f386370a3e2f1484b8b8b0a2620bc5c1860b04a640e405990648c6f18fc31d8598842b048c1e98bb102460f4c8c08b97047607643b28597105e2e0c10a818b0a26182c1298623178a425c5c5841d2081187620e9002842b0f4c09182151761119e06d8ba0842b08ec1e981232302062c2898b9703b21d942cb882f1706182c2339039042a2f1484b8b8b0c3a2e9c0309075080e17341a7461d80d210743d18b97056a0aac31d81ff177a07b456485df1585182e0c186df03ce07b45d3917f1779119e0ec87650b2e0f4c8c08123172e08ec0c58611065e2f043098bc51762085610a825304c2182c5c542158c7a18ec2338fd5174e38845de41d987a64604091823b0a26062c31f846f056e119422e8155042a2e84190850703b218441978bc109de184c2958bc50b4a17368248baa865f18f431c8b3683b3048c1e991810476144c0c5852909de07645e0421587a6048c11d8513031613c410a8bc10a522ec431e863b0c22184c5e2832f06d22e9c296c52308361812197c18b02110856091918107a6076628d8bb082474604197823b0246165c3b2852d06e2062c0ec851322e214aa0ecc23b0a5a0dc409185970eca014c8c0818b22ee17340ec863719ed07668c0823b02461b7484885970eca14b41b885cd0e4241942038053220e216c11d818b0c3a0764308823b2302062c31d8271042a1824277861312b6358a0eccb2512b613bc5ff81d91b112c966ad81d917d5187611d818b0a5d))) (q (q (ReplayFast.packedGroup 6 0x40268cc70a26014c8b586af04a6175c0ec8096877b094402680b314820d7e1af8001225e33aa1afc001033e064c6614063800201c40058251000e01340598d1d1a860e140318d4713722f9c66f839f033e2902031c0071a3a350c005800100e20e14128804d01660e74520819f19bd0006003800100c62e9a0a8c3c91835018e003800b1a3a350c66f806301aa2f9a031ccb722f20ef2000c00b016600040a8806317722e844dc84c716fe2e5c28683bd1725018e1f084c5098e183c1f084c506be131c03184f1001603647f78767009a149c2a6c513198d131e191800b016618fc31e815513721404274850b0a422fec6798ccb077b06541de44c5864618fc31e81551a5e34cc280852109d10f861288007009a05541f08d2f0a020c4c8c68cdb037e32cc197819503da3a8a1f0c50d00160134278835f00c6149c3b38fef01b202cc237846508ba11ac30540638c22018c191863f08de0adc232845d02aa35ac6b885010c2616946b9435f80ce00ec05984c682a30004191800b04a20134059863f056a18f415581551aee34ac5da89b90a022fcc2748ceb073e330c2908d7b03fe07b41f08aa8800301341af84c5000234ac0698c2901aa33ac4e28bf28003019c01d80b30002131c693400180160e7401d85450646094402680b30c7e18f40aa854d0a4213a42828001197e333c033837f21f22ca461c400180ce00040ca84c719cd0006289852109da18fc31d852b0ece3fbc598800122ea05422a6cccb19e616740ca8a56898f0dfc04244c586be0c8c005804d0c7e18f40aa8bb5177a2e84276852109d214145e08427098a291c3b38fef166200045c98b97032a05440f3917e898b2ed42898b92884f184c5e28bb106222e6a1afc35f172e002c1af8ba1073a15dc2a28251056a0aac1ae859d03fe2ac21afc00b0aee1514128804d0166109c27684c50b3a131c1ce871716560dfc1af80cf17dd0d7e52b8577056a0aac1018ab103de0d7a263c4ed098e146e0678c1722da32ca263c545056a0a8c0f08be30742072454744c5809a002c12885770a8a336c2ce839d16560dfc673442780161514695839d0aee0944026859d16560f861bf8d6687a7065c029815086bb07b45c94351948615dc2be81ff142902e682e915a8083064c0298ec522b5002e003804d016618fc15a846f0c7a0adc23282ab08ba18e431d815504a234ec69083231aae002c0208d5b0a0215ac86885a519c6142c2908cbb03fe358c6af819503da44945128a150eca0d4c2cb8a1b0bbe060a020ccbb000e34ec6ab80411ac206046908d5709e2013405c87671fde18745f58ce322da034460f40b98a26149a020c63d0c7214142138d028017001c69d8d5704a201340208beb0626356c05c800b1ac102e605c8d02862718fc31c90fc8173060469084f10c3a3fbc3b383a3017218846b1850f0a4d02e654881c919c501060038d3b1aae348402680b3008217240bc82290a0a35840c08d03047a312427880b90d363fbc26383128303184c6b18d030622354a003c0070302355c67181951975002e05988591a05001e1ae80b300160e741cf80070e4235da003c00706ba002c1ce839f06a2166c1ae800b073a06046778195198d0d4612880311aee146c05d400b800e0d741288343009a002c0188351017633ac5958385019e2fcc2ee83d286a309440058031000e0d0c02680b3056a0a8c31d80bb0a3602540f08351007634fa1a8c385165502ee15a82ab0c7607f42ca400b809a02cc2d5800b13722fcc1a8851b1791002e2d5835d030201342ed8d7719d62fcc0058c291986064c0678bb4801713d402d83c507c2002c398872f00061dc47f790390d6e45a405d84c5041215322edc5ab0302013428d835106bd146e0c0851b0bb632ac0cf80cf1725176e0c08197032a033c5cb4351878a0d440fa45ab800e0d740c085db0c1a013431e8cef19d613d430e85ab0e1e18446559039032e41945cb8cd7080e40842f0904a8c1b176c1ae80070302094402683d30c22177406c81950e261ccc1f284ad20e60c5c65745dd8c22025415a82a303c218f431d8d7709ea18740e4870f1526330c81c9065080e17542f08d8287a7025415a82a303c20d0c2d58d7703922a4454483d30705176e2cd80068b5714446f643cd80b60f143be435f985230440ca8c0c800f001c6bd8007030233cc0ca8cca800f09441ae83c3000e0f341af80318c7e18e477240078b3a0d741e180b31372094431f86390a0215cc0df8007030200c41cf851b97b606545eb403186ba0f0c05989b904a218fc31c85010ae606fc00384f1009a00c481d8fef0a35001e0038bf28063140405989b9006600c45e685478a5a2f7a28dc3c3009a1cc41f0435f856a0aac0ff835e879b0e7459d435f998e33bc0f68aba86bb34ac0c08cb3032a336a0fac05b078a3b8a0c0c18104a20d0c02680b30c7e18e41ae8d2f137214042b58be319b607d41c2859b1a6618340698c1683eb166c0fa8d2086bb0604128804d016618e431d81551a561444276852b0eca0d745278a410a96281c1e6835f0a350f3602680b30c7214140b885db1a690d760c08d2b09da1444026852b0eca165c1a1863d0c760e0c1ae84cf079a34dc659918f0dbe10ec3c843cd830234ac2768511009a14ac3b28251016618e431d83cc86bb060469584ed0a22) (ReplayFast.packedGroup 6 0x123c44f465785ba0b8c43745eb8c6615dc3a887530f421ca432d8657052a0b7443a887b10ee0e3c2f583d08e671ccc5bb47698922195a38fc7f30a4e1fcc34a880509221c7c2bb87ff08f62ddc25a828b05ba1d4c3e88fb70c8e1a0c8a3472189e200d40cd8eac8e3f1fcc19283210a4e1c7c1da8e830f7611d43904735815a3532390c7f30d2a201424887ff0aee1f741ed87d3069a1edc39087d1214e1cce17485b88e430b74107865b13ea33f238fc7f30ac215142938695100a1ffc3dd849108f60b1c38bc69f0c911c4e27184d50e2615ba262c4c51151137625f84dc8e2b00040ee4713890e15b237dc2c120451bde15e8c968dbb11ec5ca46d588ee1f8a367c61f17651ade19183210d6e374c1b4837186e2371235bc32306423db41af8f848d2b19ac34a46af82062eda354c4b30d370b041fe462f85f618ba34cc3d909691a5634d83010c7612b40a781330d3211d434a834d0cca1f7424787ff0f6e0b0425987530eb61aa43528c9706121f2c107820d04361eec65287be8d2b1f4c25686948d533edc3e287f90e1a1ffa34dc6730fa115062a087528a5f14bc43a46998c7633b2293c4870a4d1a5622283e08c6f04b435f8707060918d68a181031a3d07e60d880b503f118be2c482028c3b1d7485d460f893a04c41f486fb2285183615e8c0e8b930b742e4460b8582303a2f7c5bf0bbb0b3c12545db8b5a271a2e4c2bd1d363aba2dcc1490f6516de1608c968b57086c13785a585d6098a2c8c3d90e99151e8ab87748a6b0b7438e453385ee17ba297c3d910ed149e192832121ed14661f8885c89df029c1db44dd86460c841c183e10fa5131e250842c898b22542a588468983066c0c68f1e856f0adc79c4467894210ba206c2ed208d0f8619083e10819109e0698e4088330f3c44d440d86460c847b78f8306e63e221fcc2f71c95006e00d801301090fde06a81de87eb070c70143e187c23dcc1b48f8e87c30db41b38f7a87a7129423943bd914e0cac44b435f86ee33421aec2cd02c6323c7e2434d86460c8489c432f91360f6444a4313806e2fc215bcf4d081e3a42128c0d51bfa02c40e18f3c842b0de4278802b207641740a941f18a6e14ec10141e9899e13642b741d981de236a0a9c04f06f201da07bc05500521b3a05cc39f069902ce2ce81df1519014e0e484c080a314dc2c8856a801700d45264001801600046a9404d8be210b2005c1230002340a003c05119ad000600090570a0e002c82180b30d3a0ad4155800703fe3834029804d19cd014e31d8a7514c2287c2be8d6e809b000402685070016410c0ca8cbe800f000482b85070016410c21a804d000e45dc0598ba50d3a119431d846b0a3e10b46b58ce7197e35cc2b0819514d629d42ea85df1a0a29cc1398a3280a30654657404d8016000402883811acd002e00080b902a6002c2998d428017054c05980010a0e03dc2968ba5047e02e4026800b1a963114277802719be00c465b400b8002054c07b80b3174a002c10a800122ee14840598ba502a6002c07b823f0172001c285869d037e0ca4026805303d201dc848876b153214ac1bd84ef08ce130467b4153816600045d280f7047e02e434e81bf22ee01345d38bc10a422e5c5da8b93177a109c0ca835d1d4503de5cd80b9000e02cc68689b91a0200048bb850b009a148407b8cd71a2207646574123897e137205cc0b919d60134000917701722ed4003850b01661a7431d81231aee330c4dc80f70082079c2ca856120ad048e661804d03261e146bd40b9809a02e40918b9717262ef40ca878482470d0c00091770a4a001c0598ba5009a18ec02a800b024607c403b802502a626e431b8cee83e31aa48ae876882a72f6c3c28bfa8247001c0598cc7199626e42bf8bd6817300040598ba50172002c0a98cbf024632ba0a9c0b300022e9400580550686001c02681e902a6335c0f8878082a701340a9915a83d3000428380b3004e03dc4dc8c530a5a34320a9c00122ee147c02686a92122165c81c876b0dbe419429785d9189e345a07bc0010a0e02cc0128547230d02e600091770a3e15dc18d80070a1602cc5d282290d3a06fc283804d0c5e2dd45cb8b93178a054c0ca8b9b047e14b45e08b870b3e184c1fa84ef23061d9c3b281e90efe1c5481c85b70b72419436a847f07ee10341e085350e69018e031869c812f0f141e18c2e80c7029c34b405181b60002005c071056a0adc1558db7033e44c2003c0010a8a02cc34e82b50546078405980010d3a029c82b4001800e018c000800b009a0144276809719b632cc02983d307f2079c8bf8d32812f002c003804d0002018c02880f71fde1d9c42d8cab033e146431a40519a5633ac661802b09ea0e7405c903a800f000402680071a5e35dc01584f1198e33bc018c1970a261062003c09700c60c8c000800b04a20134059863d02aa26e4018831321a21484003839f17e62fec5ed8bd709e20142003c15500c614040008007009a34ac262918d19b632cc19780530ef5025e031825101660ad41558097098a15dc66d835f03fe32cc0f68a16812f018c191800104a2013431e81550056025c6bb803106264344675850b0a42330c6bd81d983da010204bc001005601c4031800b077a0e2c128804d016618ec27890350e1e3fbc2cb876706be297404b911d098d025e278835f00c6)) (q (ReplayFast.packedGroup 6 0x32ca084c2b50546000408481db09ea34cc65980cf099a305a27ac59b0b9a32cc0008c8d09e60ad415581e703fa061c68e918522dd042627a82b505562a342cd8d33196607fc0f68a7a806700cc695810909eb048c8c441099a560004646819b1a5e071427b8d2108ba11bc1da82b5054607745448a070742069c28d8be28067117423783b50002042427a80330a12181c34a86b7016235843998035033615343a79185200a060468a46b780261a54000863f0c7a0e741b98b2b0a9a220c2ce8ca309d2147c64a8ca70c56184c59646958026000415a82a303ba18fc31e8c991aae07141ce8a89151e20ec1b3859d233a13a2303c01308ba11bc1da8001056a0a8c0ee863f0c7a142c27486071932355c0e2839d1075181e28785130c0e32ec1ce88828067042422e846f076a000415a82a303ba189c2b780330a1e144c3038cbb073a2a240e28c808c0f0dcc8c291890622358a2b7c1231acd00ce27a845d08de0ed400082b505460774019836906e60ddc0588733175600d40cd874f0d9a1b442cb87730c0e0e8c5f580cf0ade307a303c73321ae181c2b7c26b197500ce27a80010a9a02c41ce8a8903922f4c019819f01aa2e3a019c0010c723ab40198f8d1869153627a8035038a3932084c0010c72356c64e8d77006a13ec0cd83730ade189c2a681090ece40140b082290ae915be6bb8d890a9a000464e84fb006a18e408487671ad63fbc80285190c56002c0b085b3166914be0e48bd28a4f2d54560857d16d5146601a8fef200a002c2da816089c713f42e244dd83da020226ac01305e606cc10d8fbd184e04dc150803f00423f1c0fe44ab85e2356223ac2ad053e091a024c0490d3a3a1470d40818336070c04043fd8026028482d41d983b2233a1dec00f0f050c96107830886470fc47d885a68643175486342139f66450a0a2c2dd092211ec37d4097818e0be47fd404f88f61aa200dc3fd0965004e3ee84dd0fda123c19283210036115c23a910109661d4c7db8013076e0ed43ff80a70a8a084a009c4dd0fda11d43f98695091e4404259801b0ea21e842978013028a080426a40138fe6137400d87ed08ea146424791010d2a004c25987531f6e1d443d08323064212ac35b80970f0a149c40984e3200e2e541e788710d163db4363877f077a013a293c4dd0fe61fb4880852f058219242a2859c88eb1fcc293801b09ba1fb4009814f028a129c23a83d90fad11d6297832308ea19dc21f8f83079e3e4a23ace410cee10fa04bc75b0d4a1d447d987f309ba1fb434a852f102e401c2d38b95015a217c43982f3040606cc42782bf2175006e04b84750fe61c4c3ad86a50ea21e8428c84dd0026053c3f686950a5e201400d82dd05f2031c10181b30ade1eea389c4dd0fda123c25946d585ba407235bc78107b20b6c80388990792429a04bc7f309ba1fb434a8013029e1b540998fc1012e031c3df880505ce17ae2be90a6812f14bc04b45b985f23aa22b7c2bf0609146600987d089c7146444e44d580361f72009c0130fe50f8617583e0898b09bc80840138d06004a20ccfb91d55004e0a687ed0cfe1a543fc88050922440425987510fba05343f687a11d560fc400987cb0f7e1b1c2dc43e184de3b521eec2e90e550f0e23d914c869b0c5c796432f9fc617ac0cd818d1e19013e41c888521a6223200dc80507e21efa009c01b029a1fb4192832100260edc1dc84c508ea121c2a28695065e0f7425940138fe605343f6869500360f8440287dd002613541a6817906ca0e5c06883c3096e02c43a88fb30f420c8c06a81490f6629fc87783cf1e6e372c0cc804e878705343f686950cfe0f84402801309aa0d340bc832301aa05243d982e908320f0c1e48e191c5a366c53e819920a5106640287b305d24404853404f86460c847b68dcb1c7a221c01a804f1d9d0f863e983e109c6106435b44e380360f8406a84c5864a0c841db8713077110660a687ed07b6226a1f0c7d307c20534341844487bb1d4c7db82130ffd0cbe24887708427192416387ba803705343f6832f07ba138c26a801b0ef615ba00dc01b065e0c8c1908f871eee3e641b4877b1115006e00d818b065e14bc262867f111610640a687ed06020c8c19088950efa3c54450832b1ef23db4788806103da084a00dc32f098a19fc445801b0d6d13163bd84c488330cbc3bd83211eea2254445832b11410cbe26a832300260c841978385083202c4041817888331edc3bd832f0a5e10647a181c5108d10663db832306420e143bd832f108e07340e28df11e6e033c20c8e2e8f6f138c26a877b0ade0cbc18b8f5a8f5b07340e18f40865f05343f6832f0ef714bc27184d50b3a19fc2b94733800202c40e28ce28e2b0ad438a415186da0de46e1409782a2025c6af83cf183d054629783231a92054469d471f88fe0fa407787388caf06640c6819b1b6917ae77d81911e5914be29784dd0fd914be297877b0e3e15dc4498657225617aa32bc71f112614bc3bd85770e6517ae38f88930a5e1dec248857716ee12d417482e70cae17ac40688550f23031c6784785a2564504406452f8e3e1e143bd8577029214bc449913c87bb1e4444883dd11111e461ec83db11091e163bd871f0aee1e041748893214d1e0640883d9101d1dfe21d8bdc8efb0c8c19083dd1e7e3ccc1b48f368ef71fcc34a88048ee3) (ReplayFast.packedGroup 6 0xe52009c013098513a60098aec89c7004c5ea44dd802636c2235c013188d11960098bfc8883004c69443a180262e121bbc0130b150d460098c008557004c220426b8026301a0c0c013173d058600985e48247004c2c140f7802617a205bc01322450106009912c8063004c88a4029802642f2012c01320d9008600984e88017004c0104007800e060400580f701a62e6c1bc8d02800f0d440c0812301ee002c00082b50c7a0aac0d281fd016e001c0128cab181a07bc66585e1083600c2012c63d005230440fb8cf30bc2106c01240298c7a07ac01485e108360102003c5d1001603dc003812300020a8c31c863b056228945118a2104d605841248a0f0b5e0dda135c00b01ee09ac0c0437786ee12fc50e437788f6124438e84b305164302135d18b19fd02de15a82ab03fa00040d280070c7218ec158826504d602dc6578cd7097e0ddc50e8a2514462884508847b22250dde0f58c1706e6307a135c2ab056a07f400081a5000e09ac5108cd7195e07ac6094351801603dc003812300020ad415182ab0c7218ec158861f0c4a099412481a503fa0d446578c1319ae12fc0f58a25144628745078a11142611ec162916686a30ad415581fd000206940038683195e304c66b81eb143d06060058001034a002c0c080f6862311ec248871684d7344c3098d16847711fc39c41c5807a0cea0c0c00711a9058677b82472105048e0058d04821300046448d13045630f205dc001017632145ed81cd19dd03de0058d08817300040cd851a81130004642400b8016022205bc63d0c724052059c6930e0902260918ce680a32d0c382402599d6338c1b68cde8017002c012803d215e002c012803d08de117406a83bb0675010660f836d183500c66618cb706da32ea014c46f08ca117423581eb226900960058051000200940148031008202c464c8109171d010600080411aae35dc5da8d4309ee06641b780f6806300a4028863f0c7213fc843856d0b3600c40448d57176a2fcc6a18d7b033215fa044c0310002010611d819b017100c6000804080530144000863f0c7200a427f90870ada166c0188041816232645c78c9117a632840cf857e8063070c5f98b7f0e4e2f9a014c001016600c40148c9d1aee1c9c6a34029802600c405d80430002071464c8c9106f2067c276895b0a22015482a87651bba009c1e28c35181202240d38c81103e02dc2618c5a804b002c0008025008200c40148c99038a35da018c001171e07145dc40298016009402080b300020de40b08c9d09e600a40188cc682c302cc1bc819f000213b40e281a71902292c8b6859d030e3022059c7331ab501061a18001016605840588bab033600a4020874e82c302cc0008051004a05845c7819b0302061c2ce81a714190606059800100a205845c7819b1706000415a82ab034e07f43568b9282c30004084c379033e02e60d38a06816702cc01280010c7e18ec64c8d77176a13dc0cc8029206e1b443b986ef0422079c842839721ae45f46bd40b3804a0144237845d077602ec0598d571aee2fcc1d08a8f21aa1672059c0250176117423783bb00a2000405c8109033602cc5dc8b7f0742069c50440b386f202ca084c001193a2e3c5e983a106f22a2205dc001017614bc64e40bb838a070c5fb40b3a1aa02ca05cc343000202c45d58beb03361b9c020c6cd0b2e2b9465d402580a2000431f863909fe421c2b6859b034e02e401280b117d6357c26e8cba804b0ad415581ff00820654012404180022e4c6408ccb0f0e2f5a012c0010a2602ec0848b8f19422f4c1bc81ed004a0102084c4f3038613d45bf40bb940e28141bc81ed177902e60008c99176a2fcc6bd8cc30cae02660e1877880a3000415a82a303b6421c38a403399320634661400b8ade00cc000863f0c72002c0588d21006a13ec0cd80511abe143404c80b9224a1c843b38397200a15cc0b084fd1ac22cbc28c83511aa502e600080b1033601446af850d1a4213ec01a82ab056246148c48377062218ac5d580b90dce05845f58229019e307c65d8ee713c610741808ef48173000405884fb0c7a18e480287670a5206042718d6081330004058819b1a4200d40df874f0da21bbc65d81ed042101466908001016218e431d859b01722eac1bb8051037e15c4781839703ce221c3878597017501461bb859b000202c401a86390c7602643a783970d9a01442cb81e701770efc65d40b98172000415a846f0546117431c80ba801700cc00082b508de0a8c22e8639021209ac005859b017202ee1db8cf48173033c05d400b86e600040058ca103360354284400b801602e228dc195190102e600081231929002e28683730c7e18e40cd80b90e421ddc1cb8767200a12540df857309fa03542788035200a05847f7800b08de119422e863908d62ffc28c85b306a21dba284c001194202e45fd426b806609ac08443518c562cd2135c37300020ad4155863b034e09ac640819b149629442cd8351199509ae1b984f100020ad415581951496166c0ff8a1503da32845de8035006104260008c8d09e604240e18be3196609ac5d084f586f200a4018426b9966000464684f304d645b40678c1684d732cc2898001191a13cc0cd8639230a4624033862b062234dc0678c1704d6165c3b285290c2634d426d8ffc8213000464684f302122e841bc80290062))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16bc3c5870c8ef708fc7524779801e003408f4777826a00a4150477383be2e941dc477185e6411a3b7ce69024a36f23b2c7ad1be11d662b485e32126077a3a7c2f71c450e8613983a083af00040eb432189220c8239cc13319490d7e1b9835e8a370a9487144c5894e146a158c2fb05610eb617584c483eb0db40fa426b854e09aa046c3ad01191c5615187148e4f155c5cc43a185e60e82390c0111b29193e0008cc8846f000411b426b856a09aa2b9c4a520320fcc28c42238446150a1a6c2d10ad23e8a187c2d10e4d0bc60538c64831f15cc0ab81590e420b2c88685450046063c1878732831f1ce4165910d0a8a008c178815702aa076c1a6864f04de03540c7464f8fea052432742f182ae056431d82f105710d36165827d06991ce63fd815702aa0b2c0ed910d0a8a1f0c16280a70faa1204324879d0e7605343f481490d5a1eba390c5730e42443416887358d261f32390c5730f9a1c843f747338c723be2390c55f0d2515ce05c883503ee20641068845105a195c2b946cd8e4242ea2c1c1570e6515ce05c88350e2615cc426880702ae160c42486cd05e61cce0ff81fd0aee1cd22c1c733107e127c0ac85831936153441980fb0bea1bea399c583181d00be0178c87206d1c9e2af910c8e27055c85446fb85e609b2363c69310c518a61278629048d1ade13890108237052c08d46938d6e200416e86928d6f1adc3f287130d8e1f1c16b86938df61a4c3fa47138df61fd43d782db0d251ade3fd82c10d6e303c3d746b782961fec16087e908f61adc3f28c0f22a61ebc3ad86a5060a0b6432b87bc8d6f1fec3f4916510020b040ac86b70f8e1b1c17b86010f5e09b416d80fb0e251ade3fd87e908f616dc384873b0d6d1bee3fd87ef0ade1fa4335880105ba11ec160815702aa1dd40a283110eb61bec2a286a51f5e45543e147218e061b467d987a10da11c5e16090ba8df71bec3dc471389261532387cfed22a51bee10781f70f6915fe3138eb6888f124c81643c388f6322a1cdc8070d5a212a0fbc1f70afe1fd20fbc1f70b523adc05c84d709ce18441cd85c704e20f0c3e685a91d3e0b6c18287030e0a3ecc7db87b90f8e1fec816844722990f0e3e68e9f0f5e052c3dc87c7192e1c147db87fb07861fa22f4c5d90c290c560998314873702e42f48eb7029e199c1cd82710c9d1b4653f8d7921dd1b3641988070d722132327c7af0f8e1ae4400439b83ee18441cd45e981721f3409981f70bd2193c18a45e98cae1b422c1c2bf0f7107de2f481f702961fa20fbc1f70b0617a432b86cd0da31ee43de880104160c2438187a107e21f62366c6650fdd1b1e17a8159022a2efa2c1c4ad0bd204cc2bf80b90b060b4c18a868a8b0717a432b81f71d6e09c42c18e9f060a1c2439d87fb08f61ade259848f0fb117a63d7857f0bd21fd2356c4930d2b11ec25945e983ee17a416d8011003e05640aa80f3049e0b3c349c7df1be61fea2f4c4fd03ee17a416d81550c6e01c40d341f781721f320f7c1f703de3bfa2bfc0b90afe1f3232bc15705f217922bfc57f0ade181e05c814e8bd30af415f88308aff15fc33b87ee8aff3adc13f81330ade02e416983150d1a04cc05c8eb704fe0b4c18a856f0fd2055c0ac8155034e020c00382b905aa0be43fd84e509be2aac2a285990b390c5631d82fd1fa109ee5fc8d8c81730c3c05c41099c4e38d412a8e0e81730c5431c87fb062a02e413d814d003e0044078814909ae139c31c85c70c760c5c084886910ce21b4404847b05d21ae45db886101f615fa13dc317062a1a0c0198eb7104d02e613d80b9062909ee13d8eb681731ed4019c155006633ac6428191195500ce0aa80b900650e6e26b84e70b950c562f4831502ae00640ac839b057117a60ab8159062a0ae418b8155164e41ac3da458b8b1622ac43585b31149162e2c588650b5a21a22f2c0c703f9173675381951dd516960aa8ef31e4606347a7458b8b5e16d4451458385ae0b64428457f82b216922b9c2db05ba20522b8c15905ea04542fa826c876b0b741da883c89fb13f43ef456f8d021fba27ec0ef0f8511be23784fd1ce20dd473644fd86d60dbc737446f9b42367c1b38da288bb2a1476b41a99d6e1ed20c7c155031e06a43da43b58f3e1a948aa43518cda053a1a6c011003e05640aa80f3048d03e607c830885631624330412f826a04dc005812f224d00fe17681b3007e1174150403f807e0344206403f807e0bb47dd81b30592076c0b782b108d603040fe42b185da031482340bb81760d346a28eb081772da4764819f1b5102be1018d6906a100fe17682c9029a052401f82b10002092431f82b50c7a18e42e2868301761c5405781da81770ac400082490c7e0ad431c8d75076a02ec22ec0d103f90ed631f87b911ea22b447c83a108ee2e54476403f85620004123824908de117431c863b0a06170427e86870e2a0ed42ce803f0aee02ec48088f5115a23cc47c88f108ee0ba41ec8b76807f417c01f914a8a9b215c09e45378c6211fc37e43f383760fca297cfb50b4d0c0e10583028a531234276451b87de043421845198bfa17dc01040f981f212ca284c10319d1075e0ea81d70571072e28e8759039513de34e904f077113d6035900289e714dc290802089db11dc25944c385823bbc3ae85b681cb010c07283410a06194a046c539011a) (ReplayFast.packedGroup 6 0x195e31e90128cab0b7416d89fc8c0f26741f8897c86330c643a345f1836a05522f6c71b0bcf034c0d545dda05a24e2057c2f90266158416681b316fa3a145f08715015202e461380ae8b9f0be42c48fda8a8311ec2a086ac8b9b05fc1068efa82b70b3c2a2864b02b5171e2be8d6c8b4b0b7415f83f104163eb22c8c69f0e19162e7778fed09d9160e1ec857d2255073e16d820b218a169a0adc24f02b6073a1b1c52306c515fe27380208ae718041f045718bea0f821b1cff906c601ac1d7456f8be2179c01045198372055227ec26f007d13a617b85f90cc1139e1f6884289ab18041584411818e0eba202c4a70082051a1eac1b7036a387a0e0cd6d03822aaa1b0c2bd0b6613a4182431f891e164218ec2b10d2104fe1ea86a3027d0c6e869820b1bc50c6626a87eb082213543f58319092218cc18f831d06c20c6c0a487ce86c313543f5831909220d8218dc4050f610c6626a87eb10060c643d887f1063619943fe441188ee1f8218dc49308210c663ed84d50fd6123c18c84ed0fc10c6618c87e709aa1fac3f8848f02921f3c18d831d0ea21d6c39486a509fa15dc1ea80ad19e2139a27ec4a518fe139e3e486650b6e1ff221ac0c3017e002a208c131063a0c7c318847b0dfa1d4c34a440582621cfa18cc3190fc10d8618f831d09660d843a88291051e1bfa1ffc47b0e1e1c321b0c31f063a006c14a82970e7d0c6618c84d50fd50c662028497080e135418c831b08ee10441b08d231a3210f41bf83ff17390d86202841108ee125c20384d5063610d421e8d3d06c20ffc5d64435880a104423b8497063610d41ffc4b306320c7c18d87510ea61cb439b8413024a0ffa21ac4351a7a0e045d1443586f60df45d6436180ce0d8421a441188ee125c319831f063a1cfa202c40509aa0c7c18d831d0fd6200c3d8848d082214a42e8875117661ca43968577082603ec1d780ad07aa1f6a208c31f0636104439e8528893303bc273440589aa0c7c18e81310932040c20287431fd61b2c09e82970e8a11dc3f544d589aa05343e744f3a1de0f2453f44e98e02100a273c5b308051396021870a89ab1fc43f086810fee135433e87fc89bf086c64f44dd9036135e381871689ab0c6418f85ad08fe41143554405863e0c6c08184128807100c2248404898304a46ed8614889f13042e644418b523edc1e143fd8436177211dc83d04761e74227873b09d90e862428652873737fc3b2437795ba2b8c5b085b516e10d46179827521e90c562be8b76861f15847f342ef8ef2423a11cc1b9012508ae06382008193150c22c84690776415a008c011019107de008877683af00442b941cd802213ca0d4c0110a31063e00884d4830300441fe40138022004a0b0c01109d1056600884dc82af0044899415580221102091c011074103de008837681e300440c040bd8022058205cc011024502de00880f680bb004440e4041802202da019c011008100c6008803080530044014402180220082005c0110015007e0eb817880330174861401180221fbc33e80b90e69004600c81a9002205540c78cdd0066056418a80b9003e02f406a802d029e0bd47e8815704e603c427e823882af0c5405c81a903161ebc34840bd862a02e405e8157031e189c177867702b209cc0d4815519ba004400f80d30d8e03c40a782390ae208ac00241c18a8a30b20abc1a902aa063c66e83150172062c14480d301aa07040ab83091069055e18a81a9031602e41448155031e337401980d50382139426b84e709be17b403887070e121afc39d812b01f6055c167868b075e0e6a0abc3150352062c05c828902b2055c372814e8383055c0aa8fc2817b06a40aa818f19ba02e40e080d3029e06a40aa818f19ba006418a818b006602e414480d5002202141b2815904a6055c3728cf1017a0b3c00282ef0d161e7c32a865f0b3615bc0e68df50b9e37da0e0c67702b20c5413981bf035205540c78cdd006602e400c80d5005a181c17a87ac831f056405c818f03ee0c3c17987130cae22042c1880a82b30c5405c81a903160a1c0ac86770e6905660d4818b0022055418a80b9050e189c140801f02b20d4414d81c08adf06a40aa85a51d7a0644782435183520c540c580b9050e15bc0d4818b062a02e4143835100661884140813317663f44167814b0d190d463c5865706a23b822b7c56f029d0d4618a81a9031602e41a88286861f02e4187431583520554197430f831e21f20fbc18f03ed0bbe0d481551d823c1c0c88f5083f315f40fc4239835205547278e570322397a0c7c1a9041e063a0fbc1a910a608240c741a98f6a05540d48317034906a63db814f0afe004400f81f70d16162c0d48315047203c20fbc1330f6e1ed40fb815702b20c3c17787328b171edc0a7857f0f661ed40fb84d709ce1a2c18a82cd0b8e13f42c58e608aff1ed40ab81f70f763f1405c815503b60b443638011003e03c43d9857f09fa1a4c730887f0b6a21e23ddc7b502aa1ee23dbc15502ae1ed40fb87b705a2076c3dcc0d5034d1ede0a687348f671ed40fb81bf031d14be297900e8f5f0b3c144402f810e00ba3d6c2d31fa11e7e3458d81050d1e2e27284df0b251e1e23d900910791e16166819c819705bc23540c98196032400584411ed51e0e0d5803b03491e0611087988eff141c296445589020e3c22a477d88f6)) (q (ReplayFast.packedGroup 6 0x208c3e385c7167e2d044108b3a8b8f208c247881f1212171c4bc48238cd625ca40fc2c112ed1aa613382050eca1aa459e8aad167e0b646f98b388d53099c1028765091e1aa414582d915662ad42c58aae8d5326d424786a912ed099e102896b0eca25cc33282670f8f0b6416e8ab684cf24244bc857d216a429a102c267040a1d9440f83d9130219ac3e38985130e208616084910381207e13382050eca0f644c2898312160b6440ccdf312f5099e133820507b219dc4c04817857a006a133c2050eca205c1ec87c708f21f544c387750eb61a948aa89830eea1d6c35291130612242c4908935041a082c08a88d904ce23ca40bc2050cca1f561ec89808f6702d453e4765840a25241ec89468c332c0c1ec8b0689830af46b6449991ce24042f98942865b0fc44a4432b88ea16a407584c0845f169c4644035858616cc07784990c2a1864117812d21da00d4196832b0a1e3e6a133c55f04361ecc0b18271054e06dc35a82670c0600c236ac75b0d4a40fa29bc1b5036e0e52102c20516650c564aa8957092223bc3a68946840b14dc18a82050daa2ad43ea8aad091e12d43a9875b1f6e1a942db8a9d155e1aac11d8ab309be2a6a36ac537062a081436a848f12d51b564da82d9096a1d6c352901d12ed14de10283150a6d1af648b90d311d114de29b86bd121611e424786990eb61a9448b86d512311af616c881905b211e42c18817136114de35e881f121611e424786990ea21d6c39486a50a6e1d9240fce9f103b0b645e546bd8d7a242c16c8819930a205e1608bca8f5b16dc49e46bd88f2123c34c87510e5214dc3ad86a50d7a1d9648b85b712091af623c848f0d321d6c35282d922aa20143c58305058224b447289a90f5a31b218ac315040a1af4484896b12f215f485a912a8d7b0c5410286bd08f21d94485848f0d321d6c35288e91232205615f8eae8ecb11e43b288f3130e0afc10590248ecb0b6423c848f0b061a643ad86a51202082c18346bd88f20c5410286bd0f8e242c4c0898709222b8425a85d10eb61a948aa89210cee260c89d8419041a24d446c82f5022a1d9235ec479062a081440a86bd0abe2464616912a8d7b157c23c848f0d321d6c352858305b24554497913b041a239c63681630146027c3b086bc902b244c23c858313550c5618a866513010c5618a88138cca25ca18ac479091e1a643a887290a6e1d6c3528205062a204c48288e9057e325a409c3150cca081489d8811841623ea18ac315101719944894315840a123c23c86990eb61a943a8838f05b24554332892905b219944028639094e04cc89d820d00360a4414786ff11c20f9c6368fc5036a1942102c949120e08144058b05062a12c63358950840b25244a38907101608142478b0509620e8e3a98fb722922552102c48f10162c1410286990ea21e841f88956840b202c582880d100a201c3d6838f091e12c43a887290a6e081414183a2901f25544a990f312390e8e82b87af0aea3da46fc83a31ead201617e80a3013e1af606884048a6f129c63f8cf10aee2012102c80b095a12244a582cd160a12c43aa86a10ea63edc3d682fd0c76129c099895512a616b43238615051e174429b8bb307ce16142c084730e261af4102480d895a1a42405c9471016241a401c80312ad202e404847912920c5618a8956901319944a8431585ce0c52181c2bf0605201e3d681de86370b0418d4805815a1fda401c93112a61066248841890032c24585911315cd1ffe66a85c100411ff63f880b08ff700f41a047f981f615ca3f0c5f50fc1096e2fd860304b51fde24790168feb00940ed47f19e361fc23f9ce151c66064471347f19dfe064479f47efa22628ca328c6510aaa387a3f6c0691ffd1f4e11b81da84b7096c3e943d38c760f4a3f5c45721491fa615680e90049164e86485928fcf129463f47e5856a076a3f1c3ed07511f8630086868e1b1c3448a47b7836a024a2c9c7b70b251c3648b870d12051f7e2fd80208fb70fb43ed47dd86aa01ba3c0c10f0f011f6e2fd8222889f113c75c8f0103223d122b5c03d20d1041e26781068a7314e42b541259cea37440928e968ae303ec2b847d983c214040ed47d78cae155a3eac47b08f22ad23e9cc3700411f4616289548f9b16b44a945ef8b7e1f342f747cf870600f41c447cd9b2240ba3e5ca83205d1f260db854e8da70b3436947278cbe1c9a3e3c2dd05b22af23e2c48702b11c9e39381a88f8703dc0eb44d5894a13523dfc47712951dce2be894882cb0b044d840a9815205943b947bd807a13223ddc1351a491ede0db81e083273c240c98f288d83124c36047b5822e043c00547b382c63eba3d8c48f0b1508160f081df036a05c40b780210082009420283ed04091ebe3d78ad3164616d458847afa1122b542d68ace8f5b15442ad81a90f3f166c5d9478b841a0c2226fc27309bd1dde2bb90a68ecb09c476a4747843609b22abc5670aae00821d3c6030bf60e9a3a2c5bf0bc51d0e312862b0495186e30d862104951cf60008cb886e3374c1af83711ed91cd60898041004a024a11dc0ef04751c4e00e83ef1c3d1c3e2c483308deb175c37a8eaa8e03174469882008d9731343a8436181de0d82363c5650aaa00822f9c2790b7e17ca303c607121d1a7e249869e8d4726646df899c8d3f123c4f8469588fe3f4a349c49b1ad9) (ReplayFast.packedGroup 6 0x129c15885890cca0be409980c70b720ebc88c81bb084a0e5424483d28d6f0f9c37f41ad82d206b2117c0350272031c678822f0d6e200c4d5847911f60afc8b3893c9003031c82346b7806a08bc321c14912a108be01a8139100608bc32183d9130e11e447982bf22ce00d409c80c719e224d2321c22f027200d40638cf11006190c48082bf109d190e23c912b062b15dc115422f845e0f6401a8149129108be09c8035029208bc4018677062918c604180d6845f00d409c82f9018e33e4089810d19e211e442486b7100208bc1ec8631130e0afc23c85468c630be40638cf901f633c442b8a95051a23b431888fc845f11e411782bf109e0afc23c84910c8508be11789008d6f00a435b4849806a04e40638cf108f2200442483d910063a7c2a3898690af151c54a485585ba006a424c8031d3e2124427cbcb109b0b5c4a1484985ba2f2a401c0c705f2411a400c035027205240638cf108f2200423c880290030f6440048478b0e080241fc71b040206ec0f286030b1d1c36179906287c30f644f940c581820314005430b84f209de04181aa806b00d459940ff84e6063a01ac03504ee0c2c33d89a8806b0c2c461830b04ee00d44d48669135500d6249830b02720bb4386883f0ea21d4c3aa8fb30d7e1a84816893d0f4219642e88fb31b1a03fc07d87370de20f844d381b311f624a401a898c907f124c414c47909650c2e13b830b100f19fc463430b8ce609dc18586a98cfe26c2185c49308f212cc09c86d10ea10a663b880d10d6d09de18582990272230c3378493100e1aa47d9902d127a09dc54b89aa8d531e4c35448078cde0bb40d989ab0e1b124c76f87510d322602185c683053304e414c89a70616230c35687531f6e1aa686988fa8617230c23c8b95061600fc137893c86171c343a98fb721e624a214cc67302720c2c14c86a88f6711e43568b950ea21d4c7db90d321e61ecc48046a98c8211e43548491222612cc3a887531f6e434c87988ad0f6723b4475826f152d0a6623c82990ea21d4c7db90f30d8223244589113007e09bc45946c183660bb476f884b09fa24ba185c139061626bc36089828e1b11e425986ad091e27ca14cc479096612dc24882988d8312441ec874d11f90c2e18582ed0d821a644c146c183661d444d78edf11890c7e4c0831f11f51aa64d88987063e2402134d0f3123d081624782c70b1504e6354813915621b043548139040a09a423d8b490cd22d2a134c6c10d5204e410282690cde2d2a134c20502721b041348149117109a617282690f66201a134c2e50f662cf45a086ad172a2edc3a98aef01f63edc30082688d831aa409c8ab1027208140a4896b064622e2354c13912121b0410281390e1a20a40a486a8905320a433489b4905319fc5a646a9840a04e4360870d100e19cc4f782e50d51201e5a08669167d1c360a4870d064619fc4f6470d8cfe2cfa360c139040a1b04556848f0e1a19cc55b470d8d0611ec55984b322261d443a98a9d1f661e847db88551b1a196487980fb0ba20f8454d46c1840a0524360820502721c3433989ee8e1b1b0423d820502720b9438686730d511c363398b408d8308140a4820502721a0c173847b0d8217ac4f446c185ce11ec1918b3d0d721ab483c8bb715de1d4c2e880fb1f6e09a61f090f315ad04e6134813907b2242a134c2690faa04e2134c205100e04e41348683040909a61ec898504d20a661ec8673130d09a61ec8479092212cc3a98fb70ea21e844c18eab21e6211c83c85d120fa03ec49a83e1124108be47e841911d904f6247849113ed04e609e813910a608120f9c21b189a246209ec1391226081409c883f03e6124c23c84b50ea23ecc172813d01f6180418b826883e7124c23c84b50ea23ecc2d388288273201c10281f3027221520f9c205100e04e44278205100e052425b87510f420fc445d81398d0604e40f98673123107ce09c884d08f2124c25a87510f4219642e88fb31b1a03ec09c875307c21c3209cc6830ce607cc23c883f092612d43a88fb30b4e1d4c09c822f1f6e21220f9c49308f212d43a88fb305ca04f407d86c10b4e1e8441f865921de0bac2e881f3062e0f8414c4855829222ba429c14911851c367db870c90a3156c5e8484f829219cc464484d88f220aa425cb95128520fe23c883e90932d7456d90f316bd0a6631981310e761d446268217053226141628920845f3ecc175867304de08ba423c149108b0fc445d422f84363134117482b972a2412414c829130d07be41581ef1c5e07b4714406f81ae01bc014483f896e1d447d985a710772e5449a4839858a22c241bc07d01ad1c3623c870c906b11e4419c8c3105b2e5449e4829896e1d443d08830845f08bc4c34807840a201c33f87d4900f20a410288070cfe12dc3a887a11f66244c416883187e22602416ca030b4e2d6a415cf431e3a07ac72148298cd20812403c14904091fde40288068deb04d47e5463185c61bd22c1c4790b0511563188454803f140400f469988f21a6205dc31701751cf61ec87f68487090c39e47d1857a1f4235bc2d11fed153617986b685530b6c2a6412f855204ba0c7c2cd031d194e168855f0ca5209e16c82dd05b62732411c0eb1a81208615f801a8f8f0b5c49e476588ee205a354c7b3156d171e2bb8d6c84cf0b6c00d42059666099c10287650d52))) (q (q (ReplayFast.packedGroup 6 0x254c4a583d9073105c631d82cd0dca06d417b821b026630dc0b8816f01e205543a34349911e00c42ff90108657095c07686730292230c23c822f1225095e0768673006a265a09dc25701da00d4195894d08f2123425987511f660d2405680c7027622d21a4c1b30c5e2542195c25701da00d4195814901da11e424684b30ea23ecc0d9867305ee230c70e813a865719cc4cb425781da00d412b832b04ae052425882570292247423c848d09661d4c39b895312960d1e2d98fa6865705244a6425788f2095c19588b5045e241a195c32b068b19cc461432b88f208bc339891284af03fc0fdc69f105103fe3a88fb301fe22fa0c7c3d912f903fe48785a712f903b607f825708f200d40c780ed133a250c480848d05ae2082076c03504ae03fc0c78479133a123425987510ea61d6c7d98fb70d4a450c464890121a60c0c4d88919018e03b41848639059e1b940dc821b02660bd4696820f11ce26ac138884703f61c840aa40ed88f2063c4ce848d09661d6c3528901060624643a88fb3228623243aa86a10d7e1ca44979155064a0a5414b88e7045600444c38577135e0e3c1ec83d10e7e10241a48345068e102c30a8617025604a42d880ed1f3509e6246832a831f11e413c818f133a123425987511f66450c24c88c91006246224cc48d09661d6c35287510de60b643c5832b051a250c4738259185626ba195c6d50965063e4ce848d109a063a13cc47904f2086c4ce848d09661d447d991430656126431c88c90e72246224cc479091a12cc3a88fb322860cac3a98fb70436232448c89b10e720b0432485450e290cae259875b0d4a1d5435086bf04360b3412981bf0f1612bc31c88c911ce126417a86e502c609c4447832b135d12be16c804f13610c5610d82f502661ccc0da82cd186e0c5213cc47904f2267424684b30ea23ecc8a189191192031c3b8427988f20b644ce848d031f12cc3ad86a522aa24ba07fc257031e03fc25784790eea1d6c35285350bbe09e440a88ec860f0ab414f824a84f311e43ba875b0d4a14d42e882dd04f223ec18183071226083c2a688e084f311e43ba875b0d4a205413c867708f214d42ea88fc84f311e43ba875b0d4a3a7c757418f81fe095c01a818f0e121cec248865a831f205447b40ff84ae00d413c80ff031e11e429a85d50bbe24f433b893e831f11e40c789968bbb1a645aa445f8bba22fa0c7c6770d4614d207fc279095e095c01a845f031e11e422f87750eb61a9429a85d50c7203fc23c85350baa269c2f988e081ff1e2c48980ff134d063e2af867708f21dd43ad86a50a6a17542e885f1031e238c3c5891488bf11e44cb855f0a6a1dd42e8875b0d4a063c2f888dd0f16243a0c7c6391f7a063c22f8c7a8be3058c1388c6d0da61d84051902f1da9160e2f8878884f3095c01a84790c0e0dac23c87750eb61a9416e90a70aee09e416e83050582245c04b88c684f311e42c182791309181e24886070e121cec354c69909da2d3a32dc4ed1311181e16e8519860a12de160899a895f095c01a84af096e146449484790a6a175433b892a8a33249425bc49105ba11e440b44af84ae11e43ba875b0d4a3b34496847904f30b74257401184f21e0c008871b0a3207ea212c5df217d0e963808fe085332a8481689c884af095c14c89aa862b09cc2df8c311b2202dc0aa8ed48533095c01a89510292265c23c836b1185095e23c803504ae0a643418b1912ae25341d284b30ea21d4c7db831511de434c20cc67712a90c5639487a1018e0be431984791ff625242bb838f07b2196c3b483d1052a102437f429984ae11e401a82991632255c4a68953074a12cc3a887a1062a1d2a14cc14908f210644ce88c9135e0a643d986a88533454c3a8884b05321b041ff89b08833451423c8419084a0dac25988ad0ea63edc8698806884b22fc4cc87b30cfe266a20cc2ed08f206cc20c836b118a444c45984fd053222c41ff88c6883322fc4be8edf0ea21a621e4cbe10171095e23c803504ae0f240a48957120e0f4e1738773214d0f2623c8683074b255c4a688b506d70ba4357425788f200d41d2836b0292255c12b894c86d70e941b5914509661d443d083c91a0e32f445743c9a28a12cc3a887a10c0d0e964248915133208bc462425784ae241a1b5c99d123208bc46442578baa41e2117c2e50d5d072e247902283831354348413985b62f3a01ac03512e608bc33b8139045e1c3c01a81cb12f212444a382dd103e07044bb422f806a25cc2568139006a095c11783d312f1095e09c80350396095c11780c719e2251c4ba893311e20afc134ceab13ea3aba12bc139100608be59981cb839600d44b941cb806a072c33989788397052401a896b117242d417481cb214e0f2453e41cb8d06052401a81390ce625e4248867f136a12d43a88fb3039608bc8168932845f27ac20c89de8397124433f89b5096a1d4c7db81cb0ea209bc54b88b8839725dc1348974806b072c1178035027212b41e987d48397213c01a8139018e33c4212822f10b2072c15f87c71795072e06383af01f633c4203913b096e1d443a987550eb61ca437987250d7e1a940958129004e23cc247838f11da0b5c64b828d0402095c2bb885707a202540e5836b0749216601a88030271215e465812a909f00d42128642909305244a94425845e00d409c84ad07a7) (ReplayFast.packedGroup 6 0xa1c2af86b5046612d4212855f05a2253c1a3897088af12bc25a842505a218e410d82f50dca06d422b84e902de1dec0aa826289d312d425782f5084a0b4422b86390dca06d42af81df0146055427486bb096a170c2de84af05ea10942af813305a21d1c12d85e10b3913a610d824104c5115e31c82d10dca06d417a821b0abe194c22c845709d205bc0aa814701861fa411e826289d3077c79280a309d1142677d8c1d1275058e21284b502c6267c2af87b918d913a681784e781a2051a257c4af029d138658d8ac5041a29b225ac40b095f19fc4cf440b884a102c401814e812311cc32880908817253c205892712220b748aa87030f420fc44bf44978cfe053a212c8f9133e19dc212418f892e063a212c99f0cfe109212ccb1d15d22c5c24b8258884b253c21289a1057e102c16e83050e061e8449d85d718ee431a212c14f0816109448880c719e2268416e82bf060a1c0c3d0909d1329126617485d50a1111e62bb820088bf030488c44558f760602224c20f04162872212c5a512fd102e4cf8665134909665878b1707d20962204c10318a10f0e243854d04e20e8c1e1913e8803031c38d8fe1045606ec7ee43e1837a121c1d78bc301a2154c1dd43d9a2b21a3a1e1c2fb0b860f0a1e8c4e109d1075e0eb85530ac61f0c0d485bd09cd075e243913f17221f142e1858d03ad0f0e808865f07e603c21d1c5530ac603c21ccc5630f890d26871826c868f223c12488df20ae08347938f2f073a3ca2195c64b10810c7e4ff8ac506462d62170c2f7202107462a590d303a21e6a16fc49f026218cc35b881a85331a9422a428f851e0d6a059c2d9043202cc18142978436093a0fcc20b03f10a5611a8b7285230a243868286851f13d4146c5210401099e2ec8105091a3eac07c870308921a9a07ac0f508922e52076c28d04ce03b4409428d81da25cc0768267006a0a344b78947136a454c3a88fb3228622e44bb848d009e0b6412b8908851b03b4133867312e509e624882e30bbe0964224871c84cf03b40d1897281eb0b842ec80f484b31e3c082842483f71a9476641a3a16a068c076803503f625bc4bc85350baa19dc4ba41fb903e25bc4bc848d10a9068e07681fb0345090e0dc800a83f705244a341a3834603b485a91530ea23ecc45c83dd12f1068e01a80ed12dd063e08285df1f7d04ee166813305ea09cc10d90b91b22092461b8c31048602dc2c140ff84e23332076c18f01fe04ec0768035034611e424684b30ea607ec15f86651302006c1c78295052e1bf41f4898c83f7199447d41a388f223dc4be82bf091e006c0d182d9121e095c4cb41a3917e124c133418f81fe04ec0768479006a07ec0c7848d09661d4c7db81a30d7a095c18f89a884af031c2c4820083473a7c23c8278831f25f424781a30d3103fe07680ff0cc6063a0c9c2fd03f9063e01a80ed027603fc3328257031e11e424684b30ea21bcc31d819302660a344d389130e723ef410b893d05ae0962146c479091a12cc3a98737134e24a41a3898c831f11e424684b30ea23ecc8a188c302660bf43ea8479091a12cc3ad86a505b245544948479091a12cc3ad86a50f160b643a886f305a2269c4708bcb051a09640c7893c84af19944cb418f843630dc1a440ff827603b401a80ff031e095c4d48479091a12cc3a88fb322861d6c35287531f6e0f0c2d48291051e230a148c48d12521f543c3898c851f1eb4099878504e605c46024257831e04ec180880c831f03b4335818e83f7064c09d418f831e310c076418f806a03b409d80ff031e245c23c848d05b226141c7801b05220a3c39f83e91321063e23c803501da04ec07f848d09661d4c7db818f122a1aac486418f88f2063a0c9c3011665063e24684b305b21a6a07fc99701fe11e42e7818f0326123c5ab8ab9058220720c9c4b50eb61a9428c82d9121d03fe0fd8997188603fa09dc13b01da00d40c980ed0276095c33483d108f2123425987531f6e23ec14c90d307b2261214cc74d1351068e3a98fb711ee434c4cd4193901211e44a6848d074612ca09dc13b06560a640768479006a2ccc0c982df129a123425987510e5224c40828399059a0f840b1827f03450f8623c894d091a12cc3aa86bf07c2234c095807119b201c431590db22a10e661d780ad0c32252474b873d0aee1b3a16fc0ed16660bf4400803503260b3423c894d091a12cc3aa86bf05be0e641f0c10515d50b7e23c848d09661d5435086bf0ea21bcc1438aeb020a0f845098a3d05be302c2f4825901d616a45c043e1825601c466c419381da00d43358479129a123425987550d7e24c4082894907b20e640c941a3996a068a1ccc12b00e22f920c9c28711a6064c095429982920a6418b803e85330a641e883991166041401a811d07c20c5c74943d18ce603b214cc0ed006a0f440a4803505310cae0768035065625344a8866b0cca11e424684b30ea63edc407432b82760cac0768149188620d21e8cc4302921a7c2ee87511f66117a195c13b006a03b4195867310a60e6623c822f10550cae0a482998d3e1aa43a88fb3053225f42d388be827703b431d84ad0276086c19584fd0e72053a195c32b027600d44a6839901d90d2610d82f704e20d221ccc9510cca11e424684b30ea61cdc10d82cd16660e640b88249048e16a4075840112950e6613989551292)) (q (ReplayFast.packedGroup 6 0x413453e80b5176e2e5407d857315e507ce4f9857d140504f60b180f90082230c339813c83c70b1c2c588bc827b230c33f81b1027a12cc3a887a1108a23220eec99b22ca26720e9cb5106462d920e5c47713260c8c4bd41bd88ee22f20d8c47b08ee27e20d1c477131905c623b890c81f3240c02080f902c619ec33788af122e11ec24984b302e21d4413e82eb03e505c645789170dba241207cc04102c6245445780f902e20bac10d826f0926243448c86cb09d905c648286b9123103e64578669092605c45ca8917120a03e414586af176e1fe448740f5820603d20b8c47b08ee2afa0b1c041166504560ea81d3077103e608a89148083052407c8041120d03e60a480f9008224720adc3630f462eca07cc0f90082058c32180ed02920bc410581710cd61efc4a4848f09661d443968953129624c40ad894c82c7190c0b18665029225544a488ef12a608144a54163829212c20adc3e9020a176420a413b8afa2c1a07cc041029203e2094c8e30b5a236a07cc957129611dc1e9409f85ce42744d340418082240c04f80411251027e04f82d9008224842478665009e24b204fc041125e0b6449089230afa453a020c041013e03b407c880b01f20c04256891905ba243423b8547057e23a4152840a81f3245c16080f9121e123408ac58b121903e61a38917058211ec08a890505ae006c247890a813f010448a812901f2243c246891912260b7404f40f981f204a6335891281f3137c48c89130922241416b809f8cee013c48b4041827603b40d1804102c6027c05385690bc631b42d48129061226343828e8308ee1cdc1948f5301f104a610688e0813f0b3c04f848702c612a431d8133102204a40ce83d107c206f40858cc0825324f413389968083027c0b183010346010440882cf090e0bf431d82d902660c2438187050e0e1c2437186bf0e762634276845108a6123c47982bf03621be410b82b907c206f407d810d022604a40c080eb02b60eea0d1c163060212b4308869082c703b416c809f0c2219940b181cb091e0c0402781a30ac20bc40538c6d02e20a1c47285cd1281068e24782d91d3e068a0e5c97d130a123402741638cca0b6401a820b1d3e058c24781a3a09a006a0b1c665022a24d44c284c312f5027e1808611095a1a3c0d181e30396157c04f82cf0c2212b405384870bc60bc47d28c3f077631b40ee8235047e0a9c0da8469046609640aa843f1c1a3cac2bb820d11ba239c46d816311a1078e0b782d903c624044c982bf08ee006a0f1c1e308ee23d42d2897a83c70b6400d90a7057e15f447941cb8c220c04256868a82df124424789868277072c09d40418bc6029c2b48c6d02de170c331866509520bf408a8727050e01045d9416f814e1d62020c0a70ad20b3c0f1816f069a164c0da85210081072e0e58663088319944d341cb839626a416c804f084b123c4c041cb839603b433582f102e2082c4d68999048e24fa105c2cd1f4a06d42b0809f1d06029c42887c905e212a417e81a9080a036c020843506f613120e5c66b05b23a7c4d6898311fa11ec247820b2045045617e8601022a1d1a09dc1cb0275102e243856907b1072e20581cb060212b4347874501d9102e0e58677135e19dc18182d9054a03b20e5c1cb06b326ac33b89ae8397072c47d85a51301072e33b88fd0b4a260a09dc1cb05b20d6407689b1135e11ec205899d22a6091c3a9813b1285102e4d88aab0a8a26ac66a80a7059a3e9442881b7036a15bc0108e0d0a42129c16681e1013e0a9c020c405008210dc1f7843486b3072c076840b08f60b641ac85eb13010d661608358881712444c283f10f521cec276899086b312442e38e0c854b1ddc70641cb85b23a7c0e588ff120223cc23d85ea83970b6410582a51362261c23d81ca854b16941528984868f245c8b28918863f11ec49643158baa1c72181c477131d04ee220813a854b0c0c384873b08f61dd2123c48d00d30b5c027404b80d24034025418f9b8e37420bfc07f00f6002a037c42505a201bc05385691f9e05fc334867f0292063a122cf8b1f3a391c38c8f92831f0c7c5b7417f80de121c21285e30ad2029c0a7817f069a077c15682a7036a102c3a2809f047e091461f83bb08d208cc12c8155048d05fe212814f00de0b4405385691f9e178c33281df02fe31b40b8823f09c214220bfc42505a201bc05385e30ad23f3c0a786630cca077c28291110b96164c2d08bb280df10942578803095e05240374163831e1d0432e406f884a12d40b1806f095e0c5433b84e11222237c49d817f1df618ac780425982661ccc11981b50081091e304843f054a2bdc7b0907115f908ce0748435028d0776849902f03ba077c15384e6813f028c5dd406f82c6109425a899f0abe199422b8287127608cc3268235048e05bc84984af054a12d4212823505a2096415381e1013e01043cc8029086a035403787dd06b211147298f0a84b30a942578133084a1ccc0da853700820962152c60916ce10fc7b0425984b2129c099863908e6051c21a83ef04b1091e21284af026612d4168863903ba077c1238537014644dc8178473094e0966304843f1e1508ce21284af02c612d44cf86651222115c49d82870abe0b4435a816f0466092c15282ad043a078421a809f080a307412c8efb041a237a119c4b5084a058c4cf891108ae) (ReplayFast.packedGroup 6 0xd40fe8243040208a404f86270c56161c5e3826b0c42089201ac229013e005406380af05f200d4114809f0062005406382ce82c308a404f8031002a06ec3138273018e035c052811f02c20a3c256843d015e19ac31081d30b721674156829f0ab242bc37483c9220606644af41d3802a00c40dd859b0c42074a0ccc45d04b20adc0cc81ff206608fe1bc836f1f11074e114809f006200540dd862704e6031c06b80a5023e058414784ad087a02bc335861105f2074c34e823f203607fc81983db11b108fe256843d12be406c81983db14bd074e256843d22061fac0a3902f12be07fc86d823e837708a404f801505f202bc06380350452027c00a80c701ae029408f803102c20a3c256843d0cd617042dd870b017216e40dd81232206257c0e981fe82c3031c06b80a5023e02bc17c82cf05ae18ac1c583890d3a0ecc2ce81fd0f460ab414f816085af031c16780af05f200d60fe82ad053e301401a88410d3a0b5a167c5c10b76099e05c820084b337646d2840f1b9907fe517827914a1074e25681d283e3116485541d3887a43a20d6c26b03fd05ce06a84f682c3005c127415b8076407a096c1ab034a035404190fa823f031c17c8cf902260434202818102c502f603e81ac802b00c4114809f095a052400a853304e6086c401868d059e121c1ec84010655005600a8229013e031c09683af0062198c40182f902c207c469c81fd055a0a7c127902f216e00e406b40158452027c0968b910062005413f80c7075e056c05e8bb301ee16ec66a82250c5a047c84f834682b709fc63490a1171100d66c88dae802b08a404f82f9018e04b41d781fd053e00c44018611095a05cc3bc815b002a00d481781d3087a0bac30d8627211e093c34e9103047e436c470423f86c639720e9c1d301aa07f40bf84f7053e428c64941d387120e14315862518e505ce5c883af05f233541988113021a163407b82430ffe0cdc0b9412d895a0524346848707b2158c114809f006216fc1678803018e0be4871825904ce0e8c315827f0c42074c1e4814708c6122c09680d5047e42ca096c3d1049e03ac09680d70766440c4af88d5056e066422e43d19372035a1e4c779205e05e412741d38452027c40180c705f204cc1c487cf03a601c406a84f7028e093c24580eb025b04b435f875509da0d144c443a38452027c25681490d1a121c12c826705f20f6406390e3006216fc16788030656031c1d184ad087a18b45bc822a8747020c1eb863084b308a404f82f9095a0524346863902660b3c24383d90ac6031c87182b90372154c0188cd519f215bc202826b0bde0294315828d21ca096211fc0a5047d0d8e79a8f4b19ca3d321a3c27f006a0ebc3a1851503550b5e3f58146812f0be409981b316fa0b341e48096852300ec84a4243848607f2018c03101d908d674b840f1f0500c625680310452027c16b825702921a2a103c54d0f2e08020c9c235040100c601880ec806b0ab40c940318452027c0638035080e12b421f81490d22121c114809f0d1e00c409982f9059e0f0c1d790e3052244fc2b1877902b6081c817824f0342074c875910312c50d16294898c840f08a404f84ad02921a3c2088141006a101c114809f095a0524348868f00620f0c17c90e30ef2081a148c5c30b7a03dc1004207859e40bc6308206806308a404f80c70452027c25681490d1e1a441678309006a101c09983af02b60d1414390d90522086c0858111176606e40dd800b0b1a00c421f8181068e113c127911f00720e1c8818a4a868f00ec06b4345895a1a3c1d78691059e0be4401820705d6086c19543098c7618e434343018f1a37f2175c77921c636ba152d0e909ee113a0eec31719b100d60a480ed0452027c01a82a505ae095c0ee894c85af0b3c2ae8d0b0b8616f405c859c854b031c17c8cf919e2044c086818102c6035c202807d007600e4143827d88ea07f2133c0c705f208ac11ac1fd1fb23f5c290826a845f01b4111c7a3045505860f88d74806b203407684ad0d1e00d4114809f095a10fc0b08207890e44fc2e185bd01ee08aa0b0c0c7075e056c16784a905f204cc32585630aa608bc111858d02c21de410382ad0469088e167864b0ac6154c11780c7075e056c24382f90266008410f8235014a1de41d1822308d2096606b823f807a0eda11ad02f21d6093c125801f0342440c4af422f845e1634115422f818e0ebc0ad82f9026600845fa821f03a5056e036815a83a740bc127824b003e06841c440358452027c01a81d7095a1a3a0b1c1b91db904f629d856c813f04f40b180f90082027c33d8235045e11ec23b866f03a508d60b1804101f204f404f81b18d06230a04fc1b105ca1cac11786c90f5211dc826867f0cd2027c4c940f581ea341c57a41b1918619fc0d891530ea21e841a288c5197a232210bc10513c104f609e804101f2058c11a86730cfe085c45f4235827a265a102cb9515f5072e4d58323130104f607c8163027a081433981ca842f0b94249823508f6085a11ac985064626c20e5c1cb0469081610280f8841741345ca8940840b0814105423585ca124c10bca7d096602d43a8883b05d6086c1378c4d130d082e10580b50926072c25987510f4220c44c3420b85ca072c53e4205840a082c05a847b05ca2edc07d85731075082e10282e508f629f2102c66905ca)))) (q (q (q (ReplayFast.packedGroup 6 0x75e2d98dab1f4d074e24682dd0b920c0c00d40a9815204be33f89ad1362341c0a488c6815302a44aa89ad0b9226c2054c4ad0152053a087c10f1a0e18344a9410f916a172446240a9891a02a44ab82bd01fe006c075c477132502a6114840701da09e4097810f025a02a40758930821f0b9c0e981d712a6169408741d788ee17244a541d3891a12cc18a875b03f6254a096c12d11dd04be097890681530bd4243855d014e02a41a68c3f07760ab40da846902aa002411941c983e6272a0e3c9d313b61ec44ea41bba2aa1d7487941ad855a0a5201bc0371b15056616d8158813f08a404f419d84be096a0ccc47f0bb5027609a87128137043439a4003813a000c04d4193873602c20bbc177138207246f541779dda0fd47a341639eaa3d7c1fd8e6882c3089c155415b841e287a0acc2e905ca2a9a0abcfb30f4213ca097c12f01f1043e08789868167112c22680b2825f243c2e48914825b23f42e48900824f0bdc13641178432381a075c5c901d624fa087c5c9130503fe16c82dd123103d6497878f123503ae3c789f50ded03761ca8c188183151401183a8817b030449b40af8f9a252a01fc4a90639005623d89ac802703b42568229013e0054009814f059a06cc176803f014e0a843e940a1a14e1c7453e81c7176d00d616e804e802700d405e80a1002608a404f849308f612cc3a98fb70ea21a0c057867304de2a5c4d789011a1e264a057c67f092611ec25987531f6e2e5449b80af018316b449f40bd8142004c34180150ce6231400a88c90922078c45640a1802619cc05080130cfe08a404f80bd04de124c82684b30ea22a5c4d840bd8142004c33f820a8143004c33f8015118d004e00a84ad029e0054009866f014202f446189a9135611ec1b58996817b004c33789ab002a004c05088c305d226a423d8b95176e15c449e40a1802619ec01ac0151665004e00980ec806306e406083930142024a009c031002a08a404f803505f602f410d80dd0786153407f82711c260ef48708d5d025e004a06ec0bd043608a404f803505f612b4018843f061203ac34882c9062e0eb42fc85ff02ae238487480d509ee037412440eb806a12b400a8c3a81bb37a428183b8817b12b400a8035187600548268832815f41341058b95229a23b201ac4ad0d1e0c5c114809f0062005401a80af0bce081a057c21b059216ac1de8dae806b03740188609095a1a1c09684870d1e0c5c114809f05da0b2400a80bd035601c40698079010603540c98163025e43ac23583b9076e34b46f484691086092c01080eb0a4a15dc057803508ee0c0c07a8988806b00548a28229013e12cc3a887550f421b4435f8035040902be0de80ae81bb00c4256868f062e005421f812702b611dc53a87ef14e502be50189e122262802018c4ad061208a404f803103ae1a441648317015e1f9c2b9874f021e045c052870c815f08a404f8031095a075c3488317002a02bc0ac844501ba0b2425281d7017a06ac069807901aa42340b1846b00160fbc216842f0f96346a0acc0af0452027c01884ad03ae1a4418b827682af17141558c1502ee0922057c229013e00c425681d70d220c5c0578445024e2382057c0af066608a404f8031095a075c34880dd062e058410e8157077237a4280824d01e601fc25681590d21055e26884d301aa06041aa815682c30ccc2568691062e0b240b08841077203540ac41618a0a0cbc47040af8452027c00a84ad0062075c34882c905f60c5c05780dd094a066425580f707da10c40b0844483330bec32f85f703590586114809f002a0b2417d8317015e129425580f707da10c421b837f02b3077447040dd8b1a17f42554031895a1a1c34783170452027c184803101ba179c41f40dd862e086c096848705da0b241958dbb0b7a0eb430182ab004204d423884b90776418406e40a5830200b2018c229013e12b43478317014a00c40ac8687025a121c1648015017a43ac0b080d300f203540b183b9076e11ac6f4824b0f9608047ef90fe82c312b434783170355056600a8229013e049c4df815b09da1d444de86d111cd00c6256868f062e09dc05284ad0d1e0c5c018812799b2035415240a5895a1114347831704ee12b42228687025a121c3478317059208a404f80a504360cac09383f302b2180c1d6412784360b2409383351b5e16aa093c12716f60ee2096c4cf09a20e62052c229013e12b43478317088a1a1c2438031014a06646dd812d02c10666176845f043a05fc0ee40a5862e0bb4052812da0860772018c229013e0054256868f05920bb418b8687090e26fc0ad84ed0ea21d4c39b89bd025a00c41568dbb0b52058419483351046100a0b0c64b07720344100412d802a056c2bb812c82b728c45328a690d7226ea096c9bf09da1d443d089bd21de239a052cfd9014a05e4093838501a603540fe83b91bd23012093c35308b612e42c740a5814a01fc1dc81cd070902be5418daf055a1fb40fe401385f6086c1fc819d0a9a03fc0dc80131a3500d6093810308da04143a589e480633ecc76f8a34802b03b40188229013e005401a827f018e08042cd812c806b0054114809f018e02bc01882f902c200d40cc862703fa0ab414f815b010a005c0b9824e8333066404280171b0a33820ccc03b007209f201ac16100620054114809f018e0be403f807b023e) (ReplayFast.packedGroup 6 0x18cc35690a70b161c745db8a7d06221d442bd85790ba603f41e5854906320fac37f408f814e0c3a027c015003624b40049165125d00d600a892880370054004892f01da010407a88eb125202a433b867f124a24ac48e82dd057e24847578bcb04d21c0c0ab891b0f2222c200ac01b002a023c04f8035029206c407f4035811e005400d809f092201043e8803505c6013c06380a1162611e46b640a1811e006c00a809f09220282027c8c7009e22d201ac491128200d4498409f813e19fc429409f892218cc020809f089a02cc171821901d60be406387bf057a3b346b687030aee06ba075c04101da03d445688b5058609a44628677118502ce04f8477126d027e076804101ea124400484b30eb61a94766893111de444c161810f0cee254200ac08f013e03e4826801501661a0c416401581d62e5435c801481d72504075893e8167124c3e880b3096611ec5898c9b128103e604f808f1bce19fc33d893d0d72269a059c7510eb63ecc35284471d9a24c204fc08f013e00244a186dd1361027e02080ed01ea124c00489431202040416182a901f1023e04780b3013e05240b188c681ff231407588c6813f023c00d904d013d02ce047801b09224134050c0b30965023e047867f10a6023c33f801b0346027e17480a10081023e047801b092201045998791129a0b744c487651299023e00d809f0cf603fc0a4808f118903fe1b58d070605027e054801b068a1d6c3528ecd12a1006e04f8009003603e64ab867f1355006e0048359001203e44c985b302de006a04fc009132608ec4d8406983660bcc32b80b905e63f6a020c0ff00d2027c020812f0922058476687090e7613b4486416180d2241a097c069025d02ce3ad86a51d9a02ca034c09f029201a404f8041092205c4276894b02c225ea0b8c7510eb61e8435283f11d9a252207fc149013d03e6077899280d3027c0a480690012027c020895705b205bc40b409f81f222bc07c809f01fe22c40b1c23b117903fe07f80f9013e06f417384911162205c45a8807118505862be84c081ff03e400488c881f303fc0b080f9047624320b0c16101fe05c417480f90926245c40b89070cfe244a0b0c0ff025f002448c40ff81fe04bc04f8323124208ec4bd40ff813e04bc23d800901fe08ec4c940ff85ca002407f412f825e0c8c0b08985095a125a0b0c009039504be00482e500d229f405a898681ff29f405a8ada81d711ec248859080d303ac004c01302c600240348257008101a60b180090152070409780ff02c2276c4eb89d309aa123c03489ce82c3058c05481c1025e03fc24982db009e002449640ff82c6002407f89d115aa2b4423d84d5037504be00480f9025e07044ed81c705b2013c24789d2825f124c0e382d9009e124c0e382d90382002409780b502c2401a0e3c1c1001203fc4e88ad508f60b9400480ff14fa02d456641c18cca058a0ddcb951595058e00980091251058623b8ade825f013c56c4009801219ac0974145917e243c4be81cf11ed04be0a289a90cc60022059c9550476252a004c0b308820022059c0090cca02cc4c6866501de16cc212801a8167199407f8950803711dc15e84ed00361d4c14986f10459023e0e988bc807f11142164009801200fc11d898e807f002423d80ff0efa43cc2e8879d0e7612cc245848f129206ec16a82d90cc2242c2c48980801326b4076822901fe12b40eb899b025e00240e0803f10060b4a004c1c7001205844c8891706520b641b040098452002425680ff01da071c0eb899b025e1f44169808f016505860768e830ac226a201fc229050600242ba82fd026618ec01f80c7023e17f42fb83af001e058420f833702c62642047c2fd026633c43f38781011e034421a86910a9e195c2c2859b1de20082059c8ff130a245c4a0848f05b202cc00d41d7815226a20e3c0ff12a904be59980ff8cd2004c07f812e828b08ec4c6412f8ce624a2096c1b305963f9c15087d681ff19bc0a480ff0ce6230c2a089a681ff19cc4d4400581a6001207ac0a70ad20b447e740a981fe19ac09780a901ea1234096847b09661d4c7db80ff0cca004c0a286af0516191c33987ae828b199441c81c713b104be05480f5091a04b423d84b30ea23ecc0099143116104b607f86650152004c49640ff815203d400988b1125e0dac23b892281eb02a402082570152004c0a4891d091a02a40208803002603fc33b892d08f612cc3a887a1018e24bc47580f5028a0e9410788ce81ff052407f80a90026247207fc0a9002624ac05480411006004c49788eb06420b743d540a981fe19cc599814901fe19ac054847b091a12cc3ad86a507fe03fc4a9915505b2095c48a40ff815211ec24684b30ea23ecc1ff80ff025a1a0c46283dd135d04b60eb848d09661d6c352836b1d9a22d207fc149015211ec24684b30eb61a943a887a107fe0b1408780ff100604b44ab8901048e0c944a1801111cd04b6054847b091a12cc3ad86a50e3e3b344a540ff825a255c07f9154825b3b341968906821f254c2a389ae815302a4332810f0cd626b2087c0a90cca074c4c840a98152043c20c867f1362052446382e9209a1aba087c0a9057a19dc4d8904d0a8d02a609780a9025a043c0ebc9570c1a2322096c12d135e264c0e9c48d09da11dc0eb412d900604b4161848d03a6254c4a587bf09da)) (q (ReplayFast.packedGroup 6 0x19ac08b812301aa08bc1c441238ef240bc0a4814b00de031c17c81e70c6207f403181b300120a040ba8e5b1ca239ac0408de0822f052c05982f9045617942c381b917ea055206ec149029602cc03782570d1502a60b0816f03ba045c0e94097908e1a2c63480a90b760c1c0fe406385f2031c871806305760a7c2dc8577038205c2031c12f018e0be40998d2d012e07f415a8062812f09cc09190b880c704cc17c82b90372050c69680b3012e031c3bc8d4101ba031c17c81fd053e438c3b682ef009e035c031862900d1018e031814081bb05e405580d71962039c06e417982f2035c27b90a282f303543a1862717da0e2a0a0c3850282013a0aec2d9033104b60cb8531077d00260048160811f19e4037404f92c6013c4b3867d011d013e047804f029a2512027c963011e013c3408964809f04b44b482dd009d04b6047866d12ca052c45b82db009d038603587a2814707dc05140cb893e0aa2061c2c1058e06f205dc161057a05c205bc28d211901a6819823f0362373200ac01502f229da022c14d019605240e7804502de06ec05b85d10cb21e947db80e0808b02dc32f86730c0201a402282ed1fb60c5c037810f0176439c0ba80c316c6082a05dc10f01760574002406984ea04b413a806f016e0114034817d0d0e0c2c30f81a50db6071c047417d84ea02dc2f682ad210206e40378069008a1a0c0be85e7040105f628f81a50f0605f43da90dc825b179c1fc4069816e0bb416581b3081a3f6c068851f1fce1f6409680692159066e242806e82f3190400a8a650b6a28aa05bc317016d038641e813a819701140b040c39e5e3d8c0cd819f1d9600ec6e040b7829a0bcc0f281fd01a6030a022c3ad03f60534037814904de086c16484fd05e6333407081ff008a197c10784f920fe27741de8e7d049201b40fe853f02f21a1c30f80b70a0e032a0bcc65f0d0618140d584d302f1083e32f82f3199a01bc10d85f50bf610ac20f86870172083c069803903fa06e43da420f8712032c2838f48808b086c137814903f605340378d5d008a1f8483f41ff8a3e180c6ae907e83f70b2410d83ad0c3609bc0a6806f03f501160a6806f04de0b24341804503f60eb2022c14d043609bc6ae814905e6117c83f87b5008a00e402381ff06a202ec08741ff8856107c065c387019507ee10d8d1a83af0bcc1a441d1873e036477481e280a30afc0288304838f3d547ac83731eb90706076869302dd06ee03781f2835f159c0d741b186da37520d7c333211503c60788264816b02d4483418f86fe3b9a009c013164105ae4db8a13146e0c8c51f416985120b3414b4151849e086c143414182820dc41af815082cf140c1d0414186e205041ba83671b9d05066e4836f1ee103fe15983d481fb25444d3899701df184407780fd00de071c30581fe81fb03bc4d388c305b6450c7d986c90e061ea484e89ab0cce1c5c4d440ef829602ca04ac095115a052c0c7409591f6025447a40bf9d3e303a04ac09511de0b6c0c780bf11fa37cc33e88fe817f1a040c7409b81de18d204ac14d031d022e0818216807f0bf4253814900de04cc33580bf028e03ec089810d03822ecc3cf82b10b0a160404d803f011606940d3828300e2035403e808301fa002c1dc8edd223e1c2c7e4408b850e022c19780d5035e06c410c8d54807f01bc01f8287011601c406a84f701f9022e03780d719b202540c081af0376068c07f81d1036100fe01f80d70356022c11b8282807f01bc06a80831ffa00fc0b386db077205a207ec12b0d7e1c1c0a080fc82cf05ac2bf403f8a0a00842d1803e8137129c0e08bb30b0216143cf82fd017e051c0868113029219ac03787f7100a035c01d802501360784234829d059a0a0c0b380210aea150a0b3c03b09d6059c2828085041e0d947988f0f1c7245b47b241c1829219ac2e8806f03e604bc0b882c1184204ea0b4c163028307cc0c780eb063605c207ec1fb03ae16dc0e040cba20606ac66c80fc817f034c33580bf018706ac66c810e817f05040a480d3017e030c1418287034e08c411e81690f32002a051c2cd0572119406580a304670a74662422d864603b2114c0a70ac20ee2004c0091d8d089e004824484330024224406f801201ba107c00906ed0576004815c841700245a2420780122bfa102c0090e31080e00483de83ff00245b641fb80122d1a0f9c0091345078e00483e483bb002449d41d780122bc20e9c0091329073e00488c0838f00244ff41c180122c020dec009150d06ee0048a1c8363002450541af801228e20d1c00914e1063e00488f882e300244a7416f801226920b1c00912e105860048926827700244c5412f80122682090c00914c5043e00488de81ff002452a40fd8012292207cc00914dd03b6004897e81d7002448840b38012267a034c5450ab6008c0344093812605fa054c0b904d6080a050c63d0c7e008204fc29b1c2d023e0048960809f37cc4ae4041890613ba01ac035104a3d9201ac5a90eae20947b3401b831e006c7c783751ef5006e1bc9120802b005453385af145100562d685b31459004e09d8aa48013004c0208015001224bc00d831f006a02a4492804f116205244018791123a04848b3891a809f0054027891d006a002449787c100360c7c49680a9008203b4490808f11d6027c341892a813f0b1c17481310922) (ReplayFast.packedGroup 6 0x1ba0a7c4bd00dd053625d806e8297120c037402b805607a2091c06f0f6a048a0a4c06f09060734010853d02220eea0a3c4c700dd050e0a5806e828312fc037413b80de12fc031413381a63362097c32f02f63362065c2c1019504b66f988bc82470fbc23341218b3a075c2cc40f981f22eba08cc273152d04461d88454808b053402240b5929202d445a410f82a20a2207ccd5101ca359207ad0270e8d03b6462815d115d03ae46683230a5e29e206cc2bf0129033e0c980948167006c7d4844e80df033c076800901d602cc0b7857d008a05c403781f305821a4a059c0b30cd604bc0228171001203ac16c806f03e637cc09d40cf829e01160a480d9008a073c06780b281b31a0c0594045808a02ca067c12f03ba1ae406740458292073c02280eb045a033e339816e811b0a6c86f408981ce0462008c011077101de11a8f9680ab3924708840f1c7d00ae0078106804f39540854005800a3ae200cc05b078a043c07a4005897e00ac0138eb31d7602c400287671fde03640688de4800b00ac02a80051d6a3aec0138eb309e2006403b8ec30836038475f850d022101de75d80271d6613c402a910f003100ae02a80271d6600640028eb506fe369c0158ebb09e202c40448c831c2a08540a98397073a424403780d71d7a1dac7588077087e0234244841680ef006475d86110c4632b42878ec280ab00640028eb506fe3372002c027068605040028027068605042038eb301623aec02a8e1500b6256406a8de480ab101c75d80cf1bca25640308e9c804f3ac431580190702369c1bd8eb500aa3aec288843f080e042c39190cb0d62069c6d3805500323a7466e812101f21b7c129828500de068c2d68ec10482393c01380768033006475d8da701ca02c200ccebb0162013c0798eb31d6a426401e871100ce3b040428e9d1d86184c2cf818b031e3aec2898407083a39fc00c82550ebd043e828810e808f006c0238096823f1a7422189b91fe1046e1638094822f25ec4c18df313090316062823882273cec78b818d1db101de1b2807682230d94295410f86ca080a086c36503c5042e1b2834e81ff0d9483340f586ca0d2a027c373009d01ce039804e81e70db402740f186d2013a077c367009d03961bc804e80fb01f47c440dd85ee03c2063c37303a1030e05084e281773b9c00d40918cda19ac059407d9d32103c7d0407997d20a0a03ac7db0bf640c487f83930f6901a60f88c3f077610c41c887de80a3108c21483a8805300a43fa400f80de12fc007806f0cce052c33e80f50073244c0e588c2801f01bc25d807501a603540cd82d10c7202ec01c807d00f2020c005804f001e03fc0ed81a1038d00e605d806f097601d406a814d011e066c168863900720244028828700d20e840f0856b036a06dc04e817f018501a6047806f029a01d401c809100a20a1c25d819b05a218e42aa85650c9602743fd806902f6092c10f86c7220a030e0e3804e80d303540ed806900f60092048c07501aa01bc0a6808f05a201fc01d803d03be08cc3a4806880a301d401c878100de12ec06980d5029a023c0cd863901220ab415381b5036e03fc01287b502fe0fb4033833b0866098c30183a705121b1c028910881230a8416881e103b61f64325817b07fa067411b825d086210cc033800a807301bc25d80d50542066c1688639007203cc89b801d0121025e3b78e9480eb01d404b801a817701bc33e814d0157023c07e40a98392040c293407580ea025e25f806e80eb066c1688075014e039203ac2d100ea076c1a6905680eb01bc06b814b036606d4066806b00c5006e00d838b009d01a602784bf038d014615082d10c72192c0ef809f035a141475285bd09c500fe5358a3b01de29ca007c4c902ce0cf2006c00d001e046a005c46907de1edc00540378f2a1672019c7e30065004602481de80130be4063814b00de02cc0a4801119e233e401f8113021a01440c0811f01ae01a441b80b722c200f401b85590d1602cc0048cd504cd002614080091cce37847328e63079a3822028c011018e0be467c810d02260374028804f087601a4189824280a3031c0a580b300220be467c811319e206ec086803f029201d40148171040e0254028816280eb031c06b80c700220be403a8837012e101203ac0c70296004417c8cf902260d9406e810d19e205240fe824322c20a44087832f0c4e3f24140406981ae01fc121406580ea013a031c38900d100460a581bb05f2031c008814709160ebc0a4822b0bca15dc0d980c302e235b40b740118292052c059806f03ce019421f843d0c2219ac1b280110ef2048c81780d50152018c00482811b3a39640968e6a815318ac0d540118222088c008814b00ca042c21e80c705f205040bf8097837207f2008c14b0166019421f8011018e146c08581110cd6184421e814900de0be4099911f0702018c06b80090052060402182d3015606e43158c3d057101960a4814b016601bc12b868b00ca042c088814b0166095c08b876d009e052403780c70c22004404b80d7216e060403190850285025e0a580b300ca00443088257022e0524037807122c2018c05d800902e205bc16e863680cb045c0a580b301f6052403780c705f21de4817815500ca021406e866b015209fc04b4155822e1db4034c069009d050e004846e822f052c05980dd0c22))) (q (q (ReplayFast.packedGroup 6 0xccc3e780d300f6002434e801902aa023c00e81470c420cba00ec46907de07c409e8052803300440c583830f9e0ccc06a80d300f6002434e801908d20fbc89b81f100a60a7c29d8021003a062c1978525021e166c1e3401d867e3f240394019831606040a390d9065d00260b7800f003a002c26c804d028e06a4344851f1c1900160378005070201fa002c06f000a003419980b901a60802002c0d300fe0804002818b00de00c400c817e800b052c008806f007a00c41c0833302fe01ec03680f700be005c0a5801100de00f40188381066605fc03d806d01ee017c004811d15160014022808f01a600ec03b807d00aa010c0ca82051d15017e0b783ef024644a40a3856f1fa900160c5806f006205fc0048005023a006617980190702113a00cc001174a309c34e400581a6002403783810022020415b83330316079c1cb808505e6001434e80a7003a142c049808700be042c00c87232196022a049c0351d1d022e08481891c4d021e01a8e8c810b01bc1c08011056e062c1cb81fd03661a74002c0050ffa1fcc00c811303223bf2040c06f066603dc0a5851f004240041c88e2480e7062c144812e80df004403f81410705019e4cc86551be6266a02bc041117a2c345888d07162901064a6895712a6126445a401382363a7c4aa401180fe004c008837b031601cc80d401380fe004400981410035004e1bf844e8023062c009869d014e062c009869d00fe0ccc00e835306ae004200ec14b0042155c8af40118316004c03f8011066a0dec0398ff902da062c34e877f174a0004020801d064e053408f40418286035c0668fbd023a436c7f4403b929a12dc4d586cd13f5004e0c5807f0022004c26783530a5a00ec2a289b900ae05c423483930282006c370817f02f6050c10e80e90c9e097408e40138316004c010850100770ee40a080588027052c1c884b9137205c2008c00100fe062c0228141028601bc00780a7002205f466c806706fa00ec0208229022a3a0c83b83930146155c0e680d300263cb47948def018e3c9a009c52301020b840428013016a38da042c20d1225020617f809101e224541068b1e80df1a740b9801a802301fc0c580a7002205f40e6813304010106037837d008101fe0a0800c80e7019c858406d826a0292003c0a10666001a02fc06100be3a22035c155130601ac0a9894880d7058c0b0815500d62d7c16e811680d70584035814313ee0b6c6f98b5280d70b7440c40659336231c20489b080a70354069809280a3035403f80c502fd013e305812c808f0ea41a04015802a076473c8e0b1cee08147394035806a041408188b28087022c57c810113f500be4e180d9181e0512016c0d91ad9003601780db001a00bc01e80d5215e00b201bc22101b900b60ef802c806b02cc49c402d82ee025200bc04501f90036017800d01ae00dc0218045031a0eac06d84e521d6133c03180f91ffa056c1ad801700da001c2108097005a024414480f5050d00b6006802f01ae010c03190eb099e3ff400b806d210e063406d84e509a2056c1ad83ab01f200dc0038421005a3fa405380451fae08047158106805b01140aa816102420a1c01a8cd911c500360318187001a03446dc8dd7005e36cc06d81ed0101003600680e500ca03440318187005e036c7a28f9d1c023c7c04c8eea801b019403980d100c6061c0178f3d1bfa3e4c78c80531f2213fc00680df024900367c88d5301a201ac016802f09ea0144006403782964212017c01b005e109c00d802f01a639140278e3a805f006c0778067006e02dc017803b010a062c02c8047010e145c3ca8f9d009e3df202cc0d5003500be05b8037017607ac00d8059013a113c079850b030a1b5c802802f01aa011a017c02f0dce3dea079c01b211a03ba01bc0b7006e006c077908d015a3cf47c7819503d614841008f93099a287c7ac81a104a102de78c8f13009e3c7a017c4fb038600ba01bc01b01de019c05b803681773d140278f34813b02747754037801a00da05bc0ef0036034c06a8071028601140b08163045205c484680bb1cf602dc234846302aa10c407d84db01e604ac35f870702d202be057895482d3209c0afc0d90609056e84681a6829f20bc0f581950db21bbc26540819b3236b40408dd4820f2a940ad8a808167041408088be801b063c0a08197001a192c846810702aa136a04ec04f1da100be1cf802e80f33e3c79e8e41105e3c62023cdfb009e3802006c14d029e0504003819302a605540b1859b001a40a400d806701aa034c02381bf0aa2423473d809d00f2142c01a87631f5202cc715819b0dda1bac802859702be094c0c18ea7092a3c4a0afc199050d01e61008e2b1229011e0af8ffc801b00340af835a801b3b9c00d86971c0a13240d3800d008e05a403c419b9c56084479a8f45009e3cf20ccc35d0505064e0a08193032f063400d4193805642320c7c14101de1ef409d418d8672071419d84cf055e018a08fc14b026e3f32079cf951f3e013c7bf40f18a46136c01a40ef81de3dcc7b780f31ef503be0778f8301e23e3a077c0ef009e3e22037c11f00dd0606233806e801b0034037417d835e01ba020c04100dd05e6333806e82eb1e9c03741719fe201ba0b7c4a100dd059e21c806e82c719f403741618ce201ba0aec4a300dd0556340806e82a71a1403741518cea) (ReplayFast.packedGroup 6 0x269c0038179135237cc4c6400780fe011400280fd02ce05bc4a88001134e000c16d8973135626041c7898d08fa37cc16f89a9001e1c0c0af4005808a2544001808f13520b040028c0f132d0016000804512a2023c4d4800312e604c4048800513560f9c24f871705322602002c04512a2023c4d48141000605bc04884dd1355000e0a188c302860022000c00300020114002855d12a100160228003028622d4000854500fe2554005801112a6005c0b0856112ae004c6838645129a1e4c0b78167000e3ecc40d8a7f08d20fbc00280b4802f000c02289508023000c02280108017000c022800b002305544a8400b800601140574003802e000400c855d02aa05842a28003001600542d6801b0021005600a899a80371a542d6879304262662001c07f00320554000855d002e16a42b080d90286001c004808300d6127409c801b0252000c05e401b91ca2504001c7db0005005e00c8143001200042a2807f003205840aa855d0ac2025406c80450286006c4d689911362126400b90bb02ce001c3818083209e09440ab806a8037187481e40198286230c16d898d0032269c6f989a9001e05e406c8095135626040fc86cd122500660a188c30002151404889ab093e023c4d482c1076a1a5401c813912521e4c08c893c800f01fc0b3816f00021514011807f003635f40038032802b050c4d688c7093226c2008c143118900060a08000801701140a188bd129600444c44001801600044c640118c162642000c00108fe002c4d48011001601140554011801601144a8800108fe002c00f801c8003002c0a188c30002005400582db002205e400c8df31351007e0088179001626a200cc0110122002c4d340118016050c4d58039002224f40808c9b0196036400789a8801b059400780d88003002c4cb8019002a007c24e813100fe0034199800b008a050c8a183e90136040c36186c51fd6104c1a18001078a0f0437e863318de308c08e804b1cfa03f44d5892904e62e4401b401f801600760a188c28033002c4c04015808a002c4a84011806201fc0068333066a00543da80d501a235f40508010802b052c82c83bb0f6a01a430190fe802305bc03f80d507561f74088400d80b20ee2005c1630022002c7418045002605540b081430012003402b4011801601fc1dc80d502ce006a005c14b028601fc199859d0aee05340b180090022002c1a1852106fa028400a835500d601b40a4849d07da11cc867838d01ae02b409f4015828600240aa8161008a038406b80a700ae02fc03389888017058c0a180090b3a15dc005801102aa05840228143003a0062005c14100c601fc0a580d520b205fc0f883bb00f601740a680d30106058c2ce8333066a05540b0804500be01d40c090e51f020a1c8178ff300920cbc0058014803b01140818b8d18a23ecc4ab816507c500460b0804505d20b6c4ab400d981e0062005c201011a31745ec906e800300040a0801d00fe018c0698f8f1c82144402d80ff0e46432c03c4001828200047ac400580a201fa000c00101621fc40a0806301a601140a1800b000a009c03f80830076003400880fb040215dc473849b18a200b44db401180ee10cc535400d8b2a07bc50f400b8002050403183f70282018c06a80050076002c31380452199002e000800d028201fc1c187cf09fe05d40078005004e00ec010802f0016053423980c10a71003615187e4801708cc03f838309fe003c031807b01061f3c234804501a61edc005817f044a039c07187fb21e2000c14086fb00210006002802700fe050403180830f9e0e0c01d8021005e00045d2877f2042141c34e823102ea003c0a180d5001a007c0ea830d0d1209cc012846108d2022402986f5006a3a5a012c021005e0534023400d974a08c434e85070092027c06485950a4a030a002c02700fe0504031807b01061f3c1c1803b004200bc048815105120a1c10d82f7000a1dfc81085070d3a08dc01281270f02039c015803e800b05040318021005e00ec03f83830f9e020c048815105120a1c10d8027000a0bdc06a815d0c7601ec01e82cd03be458c014800d01ce049a01ec14100c600ec03f8383010602440a88287004e001406a817920f6033a013c14100c6007479e8f8f1e3214440ca8045003a050478c80611e7a01fc3108083050e094c13080271d2e034c06a810306023902013c51d004d00ee0a08063003a050406a80d31e7a39046fe83cf1f26166c7c78f91029e3c62017c07f026e04d40bf8ba880430504010402b9086000c1a0402180e2018a00ec1411f050046008815511c10046022814302d61a2403582f1001200bc075400d818200aa004c163008a22d4463800d117a002416e8df2801b0584464400982aa2312001c003002204ea002c15d2055000e0a1800500e20024001815502c2058c00e8045001a22f40ac810317f21caa006c06b0082209c0068e0d0aee019402782c10d2626ba00ec009000605540b1804502c200664c4801780ce0102006c0130316019c60789b301da231a001c011028201fc0018f3d072e043439790391e8a3ce406981f51c61000e0698005001201fc0a0801100e2000c00b80910b2a3c8411389cb158e02a413d4003872e390408687310d66062c0228003012a08240834003872e06fc05380031bbd00260a0800d008a0354008818b0706)) (q (ReplayFast.packedGroup 3 0x2403f800502c2000c0078989132625b40b7816702c6264403584810015003e003800305b600140b08df3001e058c4d8400f800e000c16d8df300221ae40074011800a00040b18976801f11f4002800300d60c8c1c78163000e01fc002815502c2000c00a8941122e05bc0b382df0e0642ec65480d88013001c03f800502aa0584001800112ea26bc4c7847d001226640b7816702c626b4035800b871e0b7c26b4009800618cc00380050c1e01aa003c07f000a05540b08003000201144a3895712a61ae46838931129a05bc0b3816312aa25242408323071e241c16f879321a632a404a4005800601144a882db000a) (ReplayFast.packedGroup 0 0x1c0028161000600240008c0f1a0e0032000c0070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29744 : (runProg 6 (evenMask 217) (s29744,get4 s29744 0) p29744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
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
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h44 h56 h64 h72 h76 h78 h80 h83 h88 h103 h104 h106 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4186 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1197 u83 83) u88 88),(R Z5307 u56 56),(R (R Z1197 u83 83) u88 88),(R (R Z1197 u83 83) u88 88)⟩,⟨(R Z2159 u44 44),Z6094,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3044,(R (R Z7016 u44 44) u116 116),Z3044,Z3044⟩⟩,⟨⟨Z183,Z4550,Z183,Z183⟩,⟨(R Z1460 u76 76),(R Z5427 u56 56),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2337 45),(R Z6352 u83 83),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3307 128),Z7311,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z5101 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1606,Z5720,Z1606,Z1606⟩,⟨(R u113 Z2555 113),(R Z6500 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3613,(R (R (R Z7571 u44 44) u83 83) u88 88),Z3613,Z3613⟩⟩,⟨⟨Z957,(R (R (R (R Z5168 u14 14) u56 56) u78 78) u103 103),Z957,Z957⟩,⟨Z1859,Z5958,Z1859,Z1859⟩,⟨Z2815,(R Z6666 u116 116),Z2815,Z2815⟩,⟨Z3848,Z7761,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4276,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1292 93),Z5337,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2229,(R Z6142 u44 44),Z2229,Z2229⟩,⟨(R u128 Z3085 128),Z7090,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4660 u56 56) u106 106),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1487 93),Z5526,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6388,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,(R Z7491 u83 83),Z3333,Z3333⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5749 u56 56),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),(R Z6540 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3649,(R (R Z7614 u44 44) u83 83),Z3649,Z3649⟩⟩,⟨⟨Z1029,(R (R Z5184 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1940,Z5992,Z1940,Z1940⟩,⟨(R u113 Z2921 113),Z6755,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3880,(R (R Z7821 u44 44) u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1349,Z5373,Z1349,Z1349⟩,⟨(R (R Z2292 u76 76) u106 106),Z6196,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3158,(R (R Z7145 u44 44) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z5068 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1504 29),(R Z5573 u56 56),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2490 49),(R (R Z6426 u83 83) u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3460,(R Z7509 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z5136 u14 14) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1763 u106 106),(R Z5795 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2726 113),(R Z6578 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3722,(R (R Z7662 u88 88) u104 104),Z3722,Z3722⟩⟩,⟨⟨Z1101,Z5208,Z1101,Z1101⟩,⟨Z1978,Z6020,Z1978,Z1978⟩,⟨Z2987,(R Z6834 u28 28),Z2987,Z2987⟩,(R (R Z4137 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4422,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1396,(R (R Z5393 u56 56) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R Z6246 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,(R Z7235 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5084 u14 14) u56 56) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1565 29),(R Z5643 u56 56),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3527,(R (R Z7540 u104 104) u116 116),Z3527,Z3527⟩⟩,⟨⟨Z907,(R (R Z5152 u14 14) u78 78),Z907,Z907⟩,⟨Z1815,(R Z5844 u106 106),Z1815,Z1815⟩,⟨Z2776,(R Z6620 u104 104),Z2776,Z2776⟩,⟨Z3773,(R (R Z7716 u28 28) u44 44),Z3773,Z3773⟩⟩,⟨⟨(R Z1145 u88 88),(R Z5254 u56 56),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),Z6062,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3021,(R Z6906 u28 28),Z3021,Z3021⟩,(R (R (R Z4163 u14 14) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4202,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1202,Z5318,Z1202,Z1202⟩,⟨Z2203,Z6116,Z2203,Z2203⟩,⟨Z3048,(R Z7042 u28 28),Z3048,Z3048⟩⟩,⟨⟨(R u65 Z221 65),(R Z4560 u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1465 u76 76),Z5464,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z6360 u28 28),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R u128 Z3312 128),(R (R Z7320 u83 83) u88 88),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z538,(R (R Z5106 u14 14) u78 78),Z538,Z538⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5729 u103 103),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2574 u116 116),(R (R Z6512 u28 28) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3618,(R (R (R Z7580 u28 28) u83 83) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z962,(R (R (R Z5172 u14 14) u78 78) u106 106),Z962,Z962⟩,⟨(R (R Z1869 u104 104) u116 116),Z5966,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2822,Z6680,Z2822,Z2822⟩,⟨Z3857,(R (R Z7776 u44 44) u116 116),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4304,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,(R Z5345 u106 106),Z1307,Z1307⟩,⟨Z2233,(R Z6148 u116 116),Z2233,Z2233⟩,⟨Z3094,(R (R Z7099 u83 83) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z292,(R Z4716 u56 56),Z292,Z292⟩,⟨(R u93 Z1491 93),Z5542,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),(R (R Z6402 u83 83) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3351,(R (R Z7495 u83 83) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R Z5123 u14 14) u56 56) u78 78),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨Z1712,(R Z5754 u106 106),Z1712,Z1712⟩,⟨(R Z2650 u56 56),(R Z6546 u116 116),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3680,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3680,Z3680⟩⟩,⟨⟨(R (R Z1039 u83 83) u116 116),(R (R (R Z5188 u14 14) u56 56) u78 78),(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1956,(R Z5998 u104 104),Z1956,Z1956⟩,⟨Z2946,(R Z6795 u28 28),Z2946,Z2946⟩,⟨Z3885,Z7846,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4358,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1355,Z5377,Z1355,Z1355⟩,⟨(R u45 Z2298 45),(R Z6204 u104 104),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3182 u64 64),(R Z7156 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z340,(R (R Z5072 u14 14) u78 78),Z340,Z340⟩,⟨(R u93 Z1527 93),Z5585,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),(R Z6434 u83 83),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3465,(R (R Z7516 u28 28) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1783,(R Z5812 u56 56),Z1783,Z1783⟩,⟨Z2752,Z6588,Z2752,Z2752⟩,⟨Z3737,(R (R Z7669 u44 44) u88 88),Z3737,Z3737⟩⟩,⟨⟨Z1111,Z5229,Z1111,Z1111⟩,⟨Z1987,Z6032,Z1987,Z1987⟩,⟨(R Z2995 u106 106),(R Z6842 u116 116),(R Z2995 u106 106),(R Z2995 u106 106)⟩,(R (R Z4143 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4458,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1410 u83 83),(R Z5402 u106 106),(R Z1410 u83 83),(R Z1410 u83 83)⟩,⟨(R u109 Z2322 109),Z6258,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3294 128),(R (R Z7241 u28 28) u44 44),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z455,(R (R Z5088 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1569 29),Z5658,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2521 113),(R (R Z6470 u88 88) u116 116),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3542,(R Z7544 u104 104),Z3542,Z3542⟩⟩,⟨⟨Z923,(R (R Z5156 u14 14) u78 78),Z923,Z923⟩,⟨Z1821,Z5856,Z1821,Z1821⟩,⟨Z2780,(R Z6634 u44 44),Z2780,Z2780⟩,⟨Z3795,(R Z7724 u28 28),Z3795,Z3795⟩⟩,⟨⟨Z1149,(R Z5277 u103 103),Z1149,Z1149⟩,⟨(R u45 Z2084 45),(R Z6070 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3029,(R Z6951 u104 104),Z3029,Z3029⟩,(R (R Z4170 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4224 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5328,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2210 u44 44),(R Z6124 u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3052,(R Z7061 u44 44),Z3052,Z3052⟩⟩,⟨⟨(R u65 Z239 65),(R Z4592 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u29 Z1472 29),Z5478,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2385 45),Z6368,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3316 128),(R (R Z7336 u44 44) u88 88),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z555,(R (R Z5110 u14 14) u78 78),Z555,Z555⟩,⟨(R u80 Z1644 80),(R Z5735 u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2578 49),(R Z6520 u28 28),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3633,(R (R Z7589 u83 83) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z993,(R (R (R Z5176 u14 14) u78 78) u106 106),Z993,Z993⟩,⟨(R u109 Z1905 109),(R Z5978 u83 83),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2835,Z6694,Z2835,Z2835⟩,⟨Z3868,(R (R Z7798 u44 44) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1335,(R Z5356 u106 106),Z1335,Z1335⟩,⟨Z2238,Z6162,Z2238,Z2238⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7111 u44 44) u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z315,(R (R Z5060 u14 14) u78 78),Z315,Z315⟩,⟨(R u93 Z1495 93),(R Z5555 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z6410 u83 83),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3359,(R (R Z7501 u28 28) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5127 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1736,(R Z5775 u56 56),Z1736,Z1736⟩,⟨(R Z2654 u56 56),Z6554,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3690,(R (R Z7640 u28 28) u88 88),Z3690,Z3690⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5192 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,(R Z6004 u44 44),Z1968,Z1968⟩,⟨Z2961,(R (R Z6807 u28 28) u83 83),Z2961,Z2961⟩,(R (R Z4123 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4374,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1359,Z5381,Z1359,Z1359⟩,⟨(R u45 Z2304 45),Z6214,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u128 Z3198 128),(R Z7204 u28 28),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5076 u14 14) u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1535 93),Z5602,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R Z6442 u83 83),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,(R Z7524 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5144 u14 14) u56 56) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1791,(R (R Z5821 u103 103) u106 106),Z1791,Z1791⟩,⟨Z2764,(R (R Z6602 u44 44) u104 104),Z2764,Z2764⟩,⟨Z3758,(R (R Z7675 u88 88) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z1119,Z5236,Z1119,Z1119⟩,⟨Z1998,Z6046,Z1998,Z1998⟩,⟨Z2999,(R (R Z6856 u44 44) u104 104),Z2999,Z2999⟩,(R (R Z4148 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,Z4508,Z141,Z141⟩,⟨Z1441,Z5410,Z1441,Z1441⟩,⟨(R u109 Z2326 109),(R Z6268 u44 44),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u128 Z3298 128),(R Z7257 u104 104),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5093 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1583 93),Z5675,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2525 49),(R Z6478 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3564,(R Z7550 u44 44),Z3564,Z3564⟩⟩,⟨⟨Z927,(R (R Z5160 u14 14) u78 78),Z927,Z927⟩,⟨Z1828,Z5866,Z1828,Z1828⟩,⟨Z2784,(R Z6644 u44 44),Z2784,Z2784⟩,⟨Z3811,(R Z7735 u116 116),Z3811,Z3811⟩⟩,⟨⟨Z1160,(R Z5286 u103 103),Z1160,Z1160⟩,⟨(R u109 Z2128 109),(R Z6078 u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3033,(R (R Z6974 u88 88) u104 104),Z3033,Z3033⟩,(R (R (R Z4175 u14 14) u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4254,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1255 29),(R Z5332 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2220,Z6134,Z2220,Z2220⟩,⟨(R (R (R Z3078 u28 28) u44 44) u64 64),Z7086,(R (R (R Z3078 u28 28) u44 44) u64 64),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z270 u8 8),Z4620,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u29 Z1483 29),Z5507,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),(R Z6380 u116 116),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3320,(R (R Z7377 u44 44) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5114 u14 14) u78 78),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5742,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),Z6533,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3642,(R (R (R Z7605 u44 44) u83 83) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z1001,(R (R Z5180 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1930,(R Z5986 u28 28),Z1930,Z1930⟩,⟨(R Z2839 u103 103),(R Z6724 u44 44),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3876,(R (R Z7803 u104 104) u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4332,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1345,Z5368,Z1345,Z1345⟩,⟨Z2273,(R Z6184 u83 83),Z2273,Z2273⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7125 u28 28),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z5064 u14 14) u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u93 Z1499 93),(R Z5560 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6418 u83 83) u104 104),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3384,(R (R Z7505 u44 44) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z724,(R (R Z5132 u14 14) u78 78),Z724,Z724⟩,⟨(R Z1759 u106 106),(R (R Z5789 u103 103) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2713 113),(R Z6570 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3710,(R (R Z7653 u44 44) u88 88),Z3710,Z3710⟩⟩,⟨⟨(R u93 Z1082 93),Z5198,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1973 u104 104),Z6012,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2970,(R (R Z6822 u44 44) u88 88),Z2970,Z2970⟩,(R (R Z4130 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4390 u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1383 u28 28),Z5387,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2314 109),Z6228,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3234 u64 64),(R (R Z7216 u28 28) u83 83),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z406,(R (R (R Z5080 u14 14) u78 78) u103 103),Z406,Z406⟩,⟨(R u29 Z1555 29),(R Z5630 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),(R Z6454 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3501,(R Z7533 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5148 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1811,(R (R Z5828 u56 56) u103 103),Z1811,Z1811⟩,⟨Z2772,(R Z6610 u104 104),Z2772,Z2772⟩,⟨Z3763,(R (R (R Z7705 u28 28) u44 44) u104 104),Z3763,Z3763⟩⟩,⟨⟨Z1140,Z5244,Z1140,Z1140⟩,⟨Z2032,(R Z6054 u88 88),Z2032,Z2032⟩,⟨Z3009,(R Z6867 u44 44),Z3009,Z3009⟩,(R (R (R Z4158 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4526 u106 106),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1448,Z5417,Z1448,Z1448⟩,⟨(R u45 Z2331 45),Z6280,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 Z3302 128),(R Z7280 u116 116),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5097 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1593 93),(R Z5694 u56 56),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),(R Z6486 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3589,Z7559,Z3589,Z3589⟩⟩,⟨⟨Z932,(R (R Z5164 u14 14) u78 78),Z932,Z932⟩,⟨Z1837,(R Z5907 u88 88),Z1837,Z1837⟩,⟨Z2801,(R Z6658 u116 116),Z2801,Z2801⟩,⟨Z3821,(R Z7744 u104 104),Z3821,Z3821⟩⟩,⟨⟨Z1172,(R Z5296 u106 106),Z1172,Z1172⟩,⟨Z2154,Z6086,Z2154,Z2154⟩,⟨Z3038,(R Z6989 u28 28),Z3038,Z3038⟩,(R (R Z4180 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4187 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1198 u88 88),(R Z5309 u56 56),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2160 u44 44),Z6096,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3045,(R Z7017 u44 44),Z3045,Z3045⟩⟩,⟨⟨(R u72 Z186 72),Z4554,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1462 u76 76),Z5432,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2357 109),(R Z6354 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3308 128),(R Z7312 u104 104),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z5102 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5721 u56 56),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2556 113),(R (R Z6504 u28 28) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,(R (R (R Z7572 u83 83) u88 88) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z958,(R (R (R Z5169 u14 14) u78 78) u103 103),Z958,Z958⟩,⟨(R (R Z1865 u104 104) u116 116),Z5960,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2817,(R Z6668 u116 116),Z2817,Z2817⟩,⟨Z3850,(R (R Z7769 u44 44) u104 104),Z3850,Z3850⟩⟩⟩,⟨⟨⟨Z35,Z4280,Z35,Z35⟩,⟨(R u93 Z1293 93),Z5338,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2230,(R Z6143 u44 44),Z2230,Z2230⟩,⟨Z3088,Z7092,Z3088,Z3088⟩⟩,⟨⟨(R u72 Z285 72),(R Z4662 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1488 93),Z5531,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),Z6392,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,(R Z7492 u83 83),Z3335,Z3335⟩⟩,⟨⟨Z564,(R (R (R Z5120 u14 14) u78 78) u106 106),Z564,Z564⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5750,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6541 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3651,(R (R Z7618 u83 83) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R (R Z1036 u83 83) u88 88),(R (R Z5185 u14 14) u78 78),(R (R Z1036 u83 83) u88 88),(R (R Z1036 u83 83) u88 88)⟩,⟨Z1943,Z5993,Z1943,Z1943⟩,⟨(R u113 Z2927 113),(R Z6756 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3881,(R Z7825 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4352,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1350,(R Z5374 u103 103),Z1350,Z1350⟩,⟨(R Z2293 u76 76),Z6198,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R Z3179 u64 64),(R Z7148 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5069 u14 14) u56 56) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1505 29),Z5574,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),(R (R Z6428 u83 83) u116 116),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3462,(R Z7510 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5137 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1765,(R Z5800 u106 106),Z1765,Z1765⟩,⟨Z2731,(R Z6580 u116 116),Z2731,Z2731⟩,⟨Z3724,(R (R Z7663 u88 88) u104 104),Z3724,Z3724⟩⟩,⟨⟨Z1107,Z5211,Z1107,Z1107⟩,⟨Z1983,Z6022,Z1983,Z1983⟩,⟨Z2990,Z6839,Z2990,Z2990⟩,(R (R Z4138 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4426,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1407 u83 83),(R Z5398 u106 106),(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨(R u109 Z2319 109),(R Z6248 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3291 128),(R Z7238 u28 28),(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5085 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1566 29),Z5644,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,(R Z7541 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z920,(R (R (R Z5153 u14 14) u56 56) u78 78),Z920,Z920⟩,⟨(R Z1817 u103 103),(R Z5845 u106 106),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2777,(R Z6624 u104 104),Z2777,Z2777⟩,⟨Z3774,(R (R Z7718 u28 28) u116 116),Z3774,Z3774⟩⟩,⟨⟨Z1146,Z5255,Z1146,Z1146⟩,⟨(R (R Z2055 u8 8) u56 56),Z6064,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3023,(R Z6946 u83 83),Z3023,Z3023⟩,(R (R (R Z4164 u14 14) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4210,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1203,Z5322,Z1203,Z1203⟩,⟨Z2204,(R Z6118 u83 83),Z2204,Z2204⟩,⟨Z3049,Z7050,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z226 65),(R Z4576 u56 56),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1468 29),Z5467,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6362,Z2382,Z2382⟩,⟨(R u128 Z3313 128),(R Z7323 u83 83),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z550,(R (R (R Z5107 u14 14) u78 78) u103 103),Z550,Z550⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5731 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2575,(R Z6514 u28 28),Z2575,Z2575⟩,⟨Z3619,(R (R (R Z7581 u28 28) u44 44) u83 83),Z3619,Z3619⟩⟩,⟨⟨Z989,(R (R (R Z5173 u14 14) u78 78) u106 106),Z989,Z989⟩,⟨(R (R Z1870 u104 104) u116 116),Z5968,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2828,Z6681,Z2828,Z2828⟩,⟨Z3860,(R Z7778 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4308,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1327,Z5349,Z1327,Z1327⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨(R u128 Z3097 128),(R (R Z7100 u44 44) u83 83),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R Z298 u78 78),Z4722,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1492 93),(R Z5543 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2433 u103 103),(R (R Z6404 u83 83) u88 88),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3352,(R Z7496 u83 83),Z3352,Z3352⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R Z5124 u14 14) u78 78),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1723,(R Z5757 u56 56),Z1723,Z1723⟩,⟨(R Z2651 u56 56),(R Z6548 u116 116),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3682,(R (R (R Z7636 u28 28) u44 44) u88 88),Z3682,Z3682⟩⟩,⟨⟨(R (R (R Z1040 u83 83) u88 88) u116 116),(R (R (R Z5189 u14 14) u56 56) u78 78),(R (R (R Z1040 u83 83) u88 88) u116 116),(R (R (R Z1040 u83 83) u88 88) u116 116)⟩,⟨Z1957,(R Z6000 u104 104),Z1957,Z1957⟩,⟨Z2947,(R Z6798 u104 104),Z2947,Z2947⟩,Z3886⟩⟩,⟨⟨⟨Z87,Z4362,Z87,Z87⟩,⟨Z1356,(R Z5378 u56 56),Z1356,Z1356⟩,⟨(R u45 Z2300 45),(R Z6208 u44 44),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 Z3195 128),Z7165,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z343,(R (R Z5073 u14 14) u78 78),Z343,Z343⟩,⟨(R u93 Z1528 93),Z5587,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),(R Z6436 u83 83),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3467,(R Z7517 u28 28),Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R (R Z5141 u14 14) u78 78) u106 106),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1787,(R Z5813 u56 56),Z1787,Z1787⟩,⟨Z2754,Z6592,Z2754,Z2754⟩,⟨Z3738,(R (R Z7670 u44 44) u88 88),Z3738,Z3738⟩⟩,⟨⟨Z1112,(R Z5231 u56 56),Z1112,Z1112⟩,⟨Z1993,Z6034,Z1993,Z1993⟩,⟨(R Z2996 u106 106),(R Z6848 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩,(R (R Z4144 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4462,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1411 u83 83),(R Z5404 u56 56),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨(R u109 Z2323 109),Z6260,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3295 128),(R (R Z7242 u28 28) u116 116),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z459,(R (R Z5089 u14 14) u78 78),Z459,Z459⟩,⟨(R u93 Z1580 93),(R Z5659 u56 56),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2522,(R (R Z6472 u88 88) u116 116),Z2522,Z2522⟩,⟨Z3545,(R (R Z7546 u44 44) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z924,(R (R (R Z5157 u14 14) u78 78) u103 103),Z924,Z924⟩,⟨Z1822,(R Z5859 u56 56),Z1822,Z1822⟩,⟨Z2781,(R Z6636 u44 44),Z2781,Z2781⟩,⟨Z3799,(R Z7725 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z1154,Z5282,Z1154,Z1154⟩,⟨Z2107,(R Z6072 u104 104),Z2107,Z2107⟩,⟨Z3030,(R Z6952 u44 44),Z3030,Z3030⟩,(R (R Z4171 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4248,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5329,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2211 u44 44),(R Z6128 u28 28),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3054,(R Z7082 u83 83),Z3054,Z3054⟩⟩,⟨⟨Z244,(R Z4596 u106 106),Z244,Z244⟩,⟨(R u29 Z1473 29),Z5480,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2386 45),(R Z6374 u44 44),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3317,(R (R Z7345 u28 28) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z556,(R (R (R Z5111 u14 14) u56 56) u78 78),Z556,Z556⟩,⟨(R u128 Z1645 128),(R Z5736 u106 106),(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u49 Z2579 49),(R Z6524 u28 28),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3635,(R (R Z7590 u44 44) u83 83),Z3635,Z3635⟩⟩,⟨⟨Z995,(R (R (R Z5177 u14 14) u78 78) u106 106),Z995,Z995⟩,⟨(R u109 Z1906 109),(R Z5980 u83 83),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2836 u103 103),Z6696,(R Z2836 u103 103),(R Z2836 u103 103)⟩,⟨Z3873,(R (R Z7799 u44 44) u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4322,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,(R Z5359 u56 56),Z1341,Z1341⟩,⟨Z2239,Z6164,Z2239,Z2239⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7112 u88 88) u116 116),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z316,(R (R Z5061 u14 14) u78 78),Z316,Z316⟩,⟨(R u93 Z1496 93),Z5556,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6412 u83 83),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3373,(R Z7502 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5129 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1750,Z5776,Z1750,Z1750⟩,⟨(R u49 Z2682 49),Z6556,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3691,(R (R Z7644 u88 88) u104 104),Z3691,Z3691⟩⟩,⟨⟨(R u93 Z1070 93),Z5193,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,(R Z6006 u116 116),Z1969,Z1969⟩,⟨Z2962,(R (R Z6811 u44 44) u83 83),Z2962,Z2962⟩,(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4378,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1360,(R Z5383 u106 106),Z1360,Z1360⟩,⟨(R u45 Z2305 45),Z6216,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3209,Z7206,Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5077 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1552 u78 78),Z5605,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2508 113),(R Z6444 u83 83),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R Z7525 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5145 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1799,(R (R Z5822 u103 103) u106 106),Z1799,Z1799⟩,⟨Z2768,(R (R Z6604 u44 44) u104 104),Z2768,Z2768⟩,⟨Z3759,(R Z7680 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z1127,(R Z5239 u103 103),Z1127,Z1127⟩,⟨Z2001,Z6048,Z2001,Z2001⟩,⟨Z3000,(R (R Z6857 u104 104) u116 116),Z3000,Z3000⟩,(R (R Z4152 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4512,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1443,(R Z5412 u56 56),Z1443,Z1443⟩,⟨(R u109 Z2328 109),(R Z6270 u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3299 128),Z7262,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z5094 u14 14) u78 78) u103 103),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1590 93),(R Z5685 u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2526 49),(R Z6480 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3572,(R Z7552 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z929,(R (R (R Z5161 u14 14) u56 56) u78 78),Z929,Z929⟩,⟨Z1830,Z5867,Z1830,Z1830⟩,⟨Z2785,(R Z6648 u44 44),Z2785,Z2785⟩,⟨Z3813,(R (R Z7741 u44 44) u104 104),Z3813,Z3813⟩⟩,⟨⟨Z1164,(R (R Z5288 u56 56) u103 103),Z1164,Z1164⟩,⟨(R Z2133 u106 106),(R Z6080 u116 116),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3034,(R (R Z6975 u44 44) u88 88),Z3034,Z3034⟩,(R (R (R Z4176 u14 14) u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4256,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1281 93),Z5334,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨(R u128 Z3079 128),(R Z7087 u104 104),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4636 u56 56) u103 103),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R u93 Z1484 93),Z5512,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z6382,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3326,Z7390,Z3326,Z3326⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z5115 u14 14) u78 78),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5743 u56 56),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),Z6534,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3644,(R (R (R Z7606 u83 83) u104 104) u116 116),Z3644,Z3644⟩⟩,⟨⟨Z1002,(R (R Z5181 u14 14) u78 78),Z1002,Z1002⟩,⟨Z1931,(R Z5988 u28 28),Z1931,Z1931⟩,⟨(R u128 Z2868 128),Z6739,(R u128 Z2868 128),(R u128 Z2868 128)⟩,⟨Z3877,(R Z7810 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4334,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1346,(R Z5369 u56 56),Z1346,Z1346⟩,⟨Z2276,(R Z6186 u88 88),Z2276,Z2276⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7130 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z323 u8 8),(R (R (R Z5065 u14 14) u78 78) u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1500,(R (R Z5562 u56 56) u103 103),Z1500,Z1500⟩,⟨(R u128 (R u80 Z2471 80) 128),(R (R Z6420 u83 83) u104 104),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3385,(R (R Z7506 u88 88) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5133 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1760 u106 106),(R (R Z5792 u56 56) u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2714 113),(R Z6572 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3713,(R (R Z7654 u88 88) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5201 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1974 u104 104),Z6014,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2976,(R (R Z6823 u88 88) u116 116),Z2976,Z2976⟩,(R (R Z4132 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4392 u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1390,Z5388,Z1390,Z1390⟩,⟨(R u109 Z2315 109),Z6240,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3235 u64 64),(R (R Z7227 u28 28) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5081 u14 14) u78 78) u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1556 29),(R Z5631 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),(R Z6456 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3503,Z7536,Z3503,Z3503⟩⟩,⟨⟨Z883,(R (R (R Z5149 u14 14) u78 78) u103 103),Z883,Z883⟩,⟨(R Z1812 u103 103),(R (R Z5834 u56 56) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2773,(R Z6612 u104 104),Z2773,Z2773⟩,⟨Z3764,(R (R Z7707 u28 28) u104 104),Z3764,Z3764⟩⟩,⟨⟨(R Z1142 u88 88),Z5245,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2035,(R Z6056 u88 88),Z2035,Z2035⟩,⟨Z3011,Z6876,Z3011,Z3011⟩,(R (R (R Z4159 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4532,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1450,Z5421,Z1450,Z1450⟩,⟨(R u45 Z2332 45),Z6286,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3303 128),Z7285,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z512,(R (R (R Z5098 u14 14) u56 56) u78 78),Z512,Z512⟩,⟨(R u93 Z1594 93),Z5697,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),(R Z6488 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3591,(R (R (R Z7567 u28 28) u83 83) u88 88),Z3591,Z3591⟩⟩,⟨⟨Z933,(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),Z933,Z933⟩,⟨Z1846,Z5935,Z1846,Z1846⟩,⟨Z2804,(R Z6660 u116 116),Z2804,Z2804⟩,⟨Z3823,(R (R Z7748 u44 44) u116 116),Z3823,Z3823⟩⟩,⟨⟨Z1190,(R Z5299 u56 56),Z1190,Z1190⟩,⟨Z2156,Z6088,Z2156,Z2156⟩,⟨Z3041,(R Z6994 u44 44),Z3041,Z3041⟩,(R (R Z4182 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4188 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1199 u83 83) u88 88),Z5313,(R (R Z1199 u83 83) u88 88),(R (R Z1199 u83 83) u88 88)⟩,⟨(R Z2162 u44 44),Z6106,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3046,Z7029,Z3046,Z3046⟩⟩,⟨⟨(R Z191 u76 76),Z4556,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1463 u76 76),Z5441,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u109 Z2358 109),(R Z6356 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3310 128),(R Z7313 u44 44),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5103 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5723,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2557 113),(R (R Z6508 u28 28) u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,(R (R Z7573 u83 83) u88 88),Z3615,Z3615⟩⟩,⟨⟨Z959,(R (R (R Z5170 u14 14) u78 78) u103 103),Z959,Z959⟩,⟨(R (R Z1867 u104 104) u116 116),Z5962,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2818,Z6674,Z2818,Z2818⟩,⟨Z3854,(R (R Z7770 u104 104) u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4282 u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1299 93),Z5339,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2231,(R Z6144 u44 44),Z2231,Z2231⟩,⟨(R u128 Z3090 128),Z7093,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4666 u106 106),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1489 93),(R Z5538 u56 56),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2420 109),Z6394,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,(R (R Z7493 u83 83) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5121 u14 14) u78 78),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5751,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2626 u83 83) u116 116),(R Z6542 u44 44),(R (R Z2626 u83 83) u116 116),(R (R Z2626 u83 83) u116 116)⟩,⟨Z3672,(R Z7625 u83 83),Z3672,Z3672⟩⟩,⟨⟨(R (R (R Z1037 u83 83) u88 88) u116 116),(R (R Z5186 u14 14) u78 78),(R (R (R Z1037 u83 83) u88 88) u116 116),(R (R (R Z1037 u83 83) u88 88) u116 116)⟩,⟨Z1946,Z5994,Z1946,Z1946⟩,⟨(R u113 Z2933 113),(R Z6772 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3882,(R Z7835 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4354 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1353,(R Z5375 u106 106),Z1353,Z1353⟩,⟨(R (R Z2294 u76 76) u106 106),Z6200,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3180 u64 64),(R (R Z7152 u44 44) u116 116),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z5070 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1507 29),(R Z5577 u56 56),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2495 49),(R Z6430 u83 83),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3463,(R Z7513 u28 28),Z3463,Z3463⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z5138 u14 14) u78 78),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1770,(R Z5807 u56 56),Z1770,Z1770⟩,⟨Z2734,Z6582,Z2734,Z2734⟩,⟨Z3733,(R (R (R Z7667 u44 44) u88 88) u116 116),Z3733,Z3733⟩⟩,⟨⟨Z1108,Z5213,Z1108,Z1108⟩,⟨Z1984,Z6024,Z1984,Z1984⟩,⟨(R Z2993 u106 106),(R Z6840 u104 104),(R Z2993 u106 106),(R Z2993 u106 106)⟩,(R (R Z4140 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4442 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1408 u83 83),(R Z5400 u106 106),(R Z1408 u83 83),(R Z1408 u83 83)⟩,⟨(R u109 Z2320 109),Z6254,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3292 128),(R Z7239 u28 28),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5086 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1567 29),Z5645,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R (R Z6466 u44 44) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R Z7542 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z921,(R (R Z5154 u14 14) u78 78),Z921,Z921⟩,⟨Z1818,(R Z5852 u106 106),Z1818,Z1818⟩,⟨Z2778,(R (R Z6630 u44 44) u116 116),Z2778,Z2778⟩,⟨Z3793,(R (R Z7720 u28 28) u116 116),Z3793,Z3793⟩⟩,⟨⟨(R Z1147 u88 88),Z5257,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),Z6066,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3026,(R Z6947 u88 88),Z3026,Z3026⟩,(R (R Z4166 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4212,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1206,(R Z5323 u56 56),Z1206,Z1206⟩,⟨Z2206,(R Z6120 u83 83),Z2206,Z2206⟩,⟨Z3050,Z7054,Z3050,Z3050⟩⟩,⟨⟨(R u65 Z227 65),Z4584,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1469 29),(R Z5469 u56 56),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),Z6364,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3314 128),(R Z7334 u88 88),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z551,(R (R (R Z5108 u14 14) u78 78) u106 106),Z551,Z551⟩,⟨(R u128 Z1639 128),(R Z5732 u106 106),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u49 Z2576 49),(R Z6516 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3620,(R (R (R Z7582 u28 28) u83 83) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z990,(R (R (R (R Z5174 u14 14) u56 56) u78 78) u106 106),Z990,Z990⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨Z2831,Z6683,Z2831,Z2831⟩,⟨Z3861,Z7789,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4314,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1330 u28 28),Z5350,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2236,Z6154,Z2236,Z2236⟩,⟨(R Z3102 u116 116),(R Z7109 u88 88),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨Z300,(R (R Z5058 u14 14) u78 78),Z300,Z300⟩,⟨(R u93 Z1493 93),(R Z5551 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,(R (R Z6406 u28 28) u83 83),Z2435,Z2435⟩,⟨Z3353,(R Z7497 u83 83),Z3353,Z3353⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z5125 u14 14) u78 78),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1729,Z5758,Z1729,Z1729⟩,⟨Z2652,Z6550,Z2652,Z2652⟩,⟨Z3684,(R (R (R Z7637 u28 28) u88 88) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R Z5190 u14 14) u78 78),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1960,(R Z6001 u44 44),Z1960,Z1960⟩,⟨Z2958,(R Z6799 u44 44),Z2958,Z2958⟩,Z3910⟩⟩,⟨⟨⟨Z88,Z4366,Z88,Z88⟩,⟨Z1357,Z5379,Z1357,Z1357⟩,⟨(R u45 Z2301 45),(R Z6210 u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3196 128),(R Z7202 u83 83),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5074 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1531 93),(R Z5600 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2505 49),(R Z6438 u83 83),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3488,Z7522,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5142 u14 14) u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1788,Z5816,Z1788,Z1788⟩,⟨(R Z2757 u56 56),Z6594,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3741,(R (R Z7671 u44 44) u88 88),Z3741,Z3741⟩⟩,⟨⟨Z1114,Z5234,Z1114,Z1114⟩,⟨Z1995,Z6036,Z1995,Z1995⟩,⟨(R Z2997 u106 106),(R Z6849 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R (R Z4146 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4466,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1412 u83 83),(R Z5408 u56 56),(R Z1412 u83 83),(R Z1412 u83 83)⟩,⟨(R u109 Z2324 109),(R Z6262 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3296 128),Z7248,(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z5090 u14 14) u78 78),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1581 93),Z5666,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z6474 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3546,(R Z7547 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z925,(R (R (R Z5158 u14 14) u78 78) u106 106),Z925,Z925⟩,⟨Z1824,(R Z5864 u56 56),Z1824,Z1824⟩,⟨Z2782,(R Z6638 u44 44),Z2782,Z2782⟩,⟨Z3800,(R Z7733 u104 104),Z3800,Z3800⟩⟩,⟨⟨Z1155,Z5283,Z1155,Z1155⟩,⟨(R u109 Z2121 109),(R Z6074 u44 44),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3031,(R Z6953 u116 116),Z3031,Z3031⟩,(R (R Z4172 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4250,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5330,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2212 u44 44),Z6130,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z7083 u88 88),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z247,(R Z4608 u56 56),Z247,Z247⟩,⟨(R u29 Z1475 29),(R Z5487 u103 103),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2393 45),(R Z6376 u44 44),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3318,(R (R Z7346 u28 28) u44 44),Z3318,Z3318⟩⟩,⟨⟨Z557,(R (R Z5112 u14 14) u78 78),Z557,Z557⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5737 u106 106),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2587 49),(R Z6526 u28 28),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3639,(R (R Z7597 u83 83) u104 104),Z3639,Z3639⟩⟩,⟨⟨Z996,(R (R Z5178 u14 14) u78 78),Z996,Z996⟩,⟨(R Z1920 u103 103),(R Z5982 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2837 u103 103),Z6702,(R Z2837 u103 103),(R Z2837 u103 103)⟩,⟨Z3874,(R (R Z7800 u44 44) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4326,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1342,Z5362,Z1342,Z1342⟩,⟨Z2240,Z6180,Z2240,Z2240⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7116 u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z320,(R (R Z5062 u14 14) u78 78),Z320,Z320⟩,⟨(R u93 Z1497 93),Z5557,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6414 u83 83),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3375,(R Z7503 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5130 u14 14) u78 78) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1751,Z5786,Z1751,Z1751⟩,⟨Z2705,Z6560,Z2705,Z2705⟩,⟨Z3704,(R (R Z7645 u44 44) u88 88),Z3704,Z3704⟩⟩,⟨⟨(R u93 Z1076 93),Z5194,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1971 u104 104),(R Z6008 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2965,(R (R Z6812 u83 83) u116 116),Z2965,Z2965⟩,(R (R Z4126 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4380,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1380,Z5385,Z1380,Z1380⟩,⟨(R u45 Z2312 45),Z6220,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z7207 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5078 u14 14) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1553,Z5606,Z1553,Z1553⟩,⟨(R u113 Z2509 113),(R (R Z6450 u28 28) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3498,(R Z7531 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5146 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1800,(R (R Z5824 u56 56) u103 103),Z1800,Z1800⟩,⟨Z2769,(R (R Z6606 u104 104) u116 116),Z2769,Z2769⟩,⟨Z3760,(R (R Z7690 u28 28) u44 44),Z3760,Z3760⟩⟩,⟨⟨Z1128,(R Z5240 u106 106),Z1128,Z1128⟩,⟨Z2003,(R Z6050 u83 83),Z2003,Z2003⟩,⟨Z3005,(R (R Z6863 u44 44) u116 116),Z3005,Z3005⟩,(R (R Z4154 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4520,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1444,(R Z5414 u56 56),Z1444,Z1444⟩,⟨Z2329,(R Z6272 u116 116),Z2329,Z2329⟩,⟨(R u128 Z3300 128),(R (R Z7265 u44 44) u104 104),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z5095 u14 14) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1591 93),(R Z5692 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z6482 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3575,(R Z7554 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z930,(R (R Z5162 u14 14) u78 78),Z930,Z930⟩,⟨Z1831,Z5874,Z1831,Z1831⟩,⟨Z2786,(R Z6654 u116 116),Z2786,Z2786⟩,⟨Z3816,(R (R Z7742 u104 104) u116 116),Z3816,Z3816⟩⟩,⟨⟨Z1165,(R Z5289 u103 103),Z1165,Z1165⟩,⟨Z2145,Z6082,Z2145,Z2145⟩,⟨Z3035,(R (R Z6976 u88 88) u116 116),Z3035,Z3035⟩,(R (R Z4178 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4258,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1286 93),Z5335,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z6138 u104 104),Z2224,Z2224⟩,⟨Z3082,(R Z7088 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z4644 u103 103),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R u93 Z1485 93),Z5523,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6384,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3327,(R (R Z7489 u83 83) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z5116 u14 14) u78 78),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5746,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z6536,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3645,(R (R Z7608 u83 83) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z1005,(R (R Z5182 u14 14) u78 78),Z1005,Z1005⟩,⟨Z1936,Z5989,Z1936,Z1936⟩,⟨(R (R (R Z2889 u88 88) u104 104) u116 116),(R Z6753 u28 28),(R (R (R Z2889 u88 88) u104 104) u116 116),(R (R (R Z2889 u88 88) u104 104) u116 116)⟩,⟨Z3878,(R (R Z7819 u44 44) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4336,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1347,Z5370,Z1347,Z1347⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6192 u28 28),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7137 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z325 u8 8),(R (R (R Z5066 u14 14) u78 78) u106 106),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u29 Z1501 29),(R Z5565 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6422 u44 44) u83 83),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3427,(R Z7507 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z5134 u14 14) u56 56) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1761,(R Z5793 u103 103),Z1761,Z1761⟩,⟨(R u113 Z2719 113),(R Z6573 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3716,(R (R (R Z7660 u44 44) u88 88) u104 104),Z3716,Z3716⟩⟩,⟨⟨Z1091,(R Z5204 u56 56),Z1091,Z1091⟩,⟨Z1975,Z6016,Z1975,Z1975⟩,⟨Z2979,(R (R Z6832 u28 28) u44 44),Z2979,Z2979⟩,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4416,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1392,Z5389,Z1392,Z1392⟩,⟨(R u109 Z2316 109),(R Z6242 u83 83),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3237,(R (R Z7231 u44 44) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5082 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1557 29),(R Z5633 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z6458 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3505,Z7537,Z3505,Z3505⟩⟩,⟨⟨Z894,(R (R (R Z5150 u14 14) u78 78) u106 106),Z894,Z894⟩,⟨(R Z1813 u103 103),(R Z5836 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2774,(R Z6614 u104 104),Z2774,Z2774⟩,⟨Z3765,(R (R (R Z7712 u28 28) u44 44) u116 116),Z3765,Z3765⟩⟩,⟨⟨(R Z1143 u88 88),Z5248,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,(R Z6058 u28 28),Z2041,Z2041⟩,⟨Z3015,Z6887,Z3015,Z3015⟩,(R (R (R Z4160 u14 14) u78 78) u103 103)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4538 u56 56),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1452,Z5422,Z1452,Z1452⟩,⟨(R u45 Z2334 45),Z6288,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3304 128),(R Z7307 u83 83),(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z5099 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1595 93),Z5699,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2553 113),(R Z6494 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3594,(R (R Z7569 u83 83) u88 88),Z3594,Z3594⟩⟩,⟨⟨Z934,(R (R (R Z5166 u14 14) u78 78) u103 103),Z934,Z934⟩,⟨Z1848,Z5954,Z1848,Z1848⟩,⟨Z2807,(R Z6662 u116 116),Z2807,Z2807⟩,⟨Z3830,(R Z7750 u44 44),Z3830,Z3830⟩⟩,⟨⟨(R (R Z1195 u83 83) u88 88),Z5302,(R (R Z1195 u83 83) u88 88),(R (R Z1195 u83 83) u88 88)⟩,⟨(R Z2157 u44 44),Z6090,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3042,(R (R Z7009 u44 44) u104 104),Z3042,Z3042⟩,(R (R Z4183 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4194,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1200 u83 83),Z5317,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2189,Z6114,Z2189,Z2189⟩,⟨Z3047,Z7039,Z3047,Z3047⟩⟩,⟨⟨(R u1 Z195 1),(R Z4558 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1464 u76 76),Z5459,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2363 109),(R Z6358 u28 28),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3311 128),(R Z7314 u116 116),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z531,(R (R Z5104 u14 14) u78 78),Z531,Z531⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5728 u56 56) u103 103),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2558 113),(R (R Z6510 u28 28) u116 116),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,(R (R Z7575 u83 83) u88 88),Z3616,Z3616⟩⟩,⟨⟨Z960,(R (R (R Z5171 u14 14) u78 78) u103 103),Z960,Z960⟩,⟨(R Z1868 u116 116),Z5964,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2820,Z6676,Z2820,Z2820⟩,⟨Z3855,(R Z7771 u104 104),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4298 u56 56),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1304,Z5342,Z1304,Z1304⟩,⟨Z2232,(R Z6146 u116 116),Z2232,Z2232⟩,⟨(R u128 Z3091 128),(R (R Z7095 u83 83) u88 88),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4668 u106 106),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1490 93),Z5541,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2421 109),Z6396,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3341,(R (R Z7494 u44 44) u83 83),Z3341,Z3341⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z5122 u14 14) u78 78),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5753 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2649 u56 56),(R Z6544 u44 44),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3675,(R (R Z7633 u28 28) u88 88),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z1038 u83 83) u88 88) u116 116),(R (R (R Z5187 u14 14) u56 56) u78 78),(R (R (R Z1038 u83 83) u88 88) u116 116),(R (R (R Z1038 u83 83) u88 88) u116 116)⟩,⟨Z1948,Z5996,Z1948,Z1948⟩,⟨Z2942,(R Z6794 u88 88),Z2942,Z2942⟩,⟨Z3883,Z7844,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4356 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1354,Z5376,Z1354,Z1354⟩,⟨(R u45 Z2297 45),(R Z6202 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3181 u64 64),(R Z7154 u44 44),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z5071 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1509 29),(R Z5583 u56 56),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2496 49),(R Z6432 u83 83),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3464,(R (R Z7514 u28 28) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z776,(R (R Z5139 u14 14) u78 78),Z776,Z776⟩,⟨Z1782,Z5809,Z1782,Z1782⟩,⟨Z2742,Z6584,Z2742,Z2742⟩,⟨Z3735,(R (R Z7668 u44 44) u88 88),Z3735,Z3735⟩⟩,⟨⟨Z1109,Z5224,Z1109,Z1109⟩,⟨Z1986,Z6030,Z1986,Z1986⟩,⟨Z2994,(R Z6841 u44 44),Z2994,Z2994⟩,(R (R Z4142 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4450,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1409,(R Z5401 u106 106),Z1409,Z1409⟩,⟨(R u109 Z2321 109),Z6256,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3293 128),(R (R Z7240 u28 28) u104 104),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5087 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1568 29),(R Z5655 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2519 113),(R (R Z6468 u44 44) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,(R Z7543 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z922,(R (R Z5155 u14 14) u78 78),Z922,Z922⟩,⟨Z1819,Z5854,Z1819,Z1819⟩,⟨Z2779,(R (R Z6632 u44 44) u116 116),Z2779,Z2779⟩,⟨Z3794,(R (R Z7721 u28 28) u116 116),Z3794,Z3794⟩⟩,⟨⟨Z1148,Z5271,Z1148,Z1148⟩,⟨Z2083,Z6068,Z2083,Z2083⟩,⟨Z3028,Z6950,Z3028,Z3028⟩,(R (R Z4167 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4220,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1212,Z5327,Z1212,Z1212⟩,⟨Z2209,(R Z6122 u88 88),Z2209,Z2209⟩,⟨Z3051,(R Z7056 u88 88),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z232 65),(R Z4590 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1471 29),(R Z5477 u56 56),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2384 45),Z6366,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3315 128),(R (R Z7335 u88 88) u104 104),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z554,(R (R Z5109 u14 14) u78 78),Z554,Z554⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5733 u106 106),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2577 49),(R Z6518 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3632,(R (R Z7585 u28 28) u83 83),Z3632,Z3632⟩⟩,⟨⟨Z992,(R (R (R Z5175 u14 14) u78 78) u106 106),Z992,Z992⟩,⟨(R u45 Z1873 45),Z5976,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2834 u103 103),Z6692,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3866,(R (R (R Z7797 u44 44) u104 104) u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4316,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1333 u28 28),Z5353,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2237,Z6156,Z2237,Z2237⟩,⟨Z3105,(R (R Z7110 u88 88) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z314,(R (R Z5059 u14 14) u78 78),Z314,Z314⟩,⟨(R u93 Z1494 93),(R Z5552 u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R Z6408 u28 28) u83 83),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3357,(R Z7499 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z618,(R (R Z5126 u14 14) u78 78),Z618,Z618⟩,⟨Z1735,(R Z5772 u106 106),Z1735,Z1735⟩,⟨(R Z2653 u56 56),Z6552,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3689,(R (R Z7638 u28 28) u88 88),Z3689,Z3689⟩⟩,⟨⟨Z1042,(R (R Z5191 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1967,(R Z6002 u44 44),Z1967,Z1967⟩,⟨Z2959,(R (R Z6806 u83 83) u88 88),Z2959,Z2959⟩,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4368,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1358,Z5380,Z1358,Z1358⟩,⟨(R u45 Z2302 45),(R Z6212 u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 Z3197 128),(R Z7203 u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z5075 u14 14) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1533 93),(R Z5601 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2506 113),(R Z6440 u83 83),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3489,(R Z7523 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R Z5143 u14 14) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨Z1789,(R (R Z5817 u103 103) u106 106),Z1789,Z1789⟩,⟨Z2763,Z6596,Z2763,Z2763⟩,⟨Z3756,(R (R Z7673 u88 88) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z1117,Z5235,Z1117,Z1117⟩,⟨Z1996,Z6038,Z1996,Z1996⟩,⟨(R Z2998 u106 106),(R Z6850 u116 116),(R Z2998 u106 106),(R Z2998 u106 106)⟩,(R (R Z4147 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4472,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1440,Z5409,Z1440,Z1440⟩,⟨(R u109 Z2325 109),(R Z6267 u44 44),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u128 Z3297 128),(R Z7249 u104 104),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z5091 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1582 93),(R Z5672 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),(R Z6476 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3547,(R Z7548 u44 44),Z3547,Z3547⟩⟩,⟨⟨Z926,(R (R Z5159 u14 14) u78 78),Z926,Z926⟩,⟨Z1825,(R Z5865 u56 56),Z1825,Z1825⟩,⟨Z2783,(R Z6640 u44 44),Z2783,Z2783⟩,⟨Z3806,(R Z7734 u44 44),Z3806,Z3806⟩⟩,⟨⟨Z1158,Z5284,Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R Z6076 u44 44),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3032,(R (R Z6971 u28 28) u88 88),Z3032,Z3032⟩,(R (R (R Z4174 u14 14) u56 56) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4252,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,Z5331,Z1254,Z1254⟩,⟨Z2217,Z6132,Z2217,Z2217⟩,⟨(R (R (R Z3077 u28 28) u44 44) u64 64),Z7085,(R (R (R Z3077 u28 28) u44 44) u64 64),(R (R (R Z3077 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4616,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u29 Z1476 29),(R Z5499 u56 56),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2394 45),(R Z6378 u116 116),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3319,(R (R Z7370 u44 44) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z558,(R (R Z5113 u14 14) u78 78),Z558,Z558⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5738,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2588 49),(R Z6528 u28 28),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3641,(R (R Z7599 u83 83) u116 116),Z3641,Z3641⟩⟩,⟨⟨Z999,(R (R (R Z5179 u14 14) u56 56) u78 78),Z999,Z999⟩,⟨Z1924,(R Z5984 u88 88),Z1924,Z1924⟩,⟨(R Z2838 u103 103),Z6704,(R Z2838 u103 103),(R Z2838 u103 103)⟩,⟨Z3875,(R (R Z7801 u44 44) u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4330,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1344,(R Z5365 u103 103),Z1344,Z1344⟩,⟨Z2241,(R Z6182 u83 83),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7124 u28 28),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z5063 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1498 93),Z5558,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6416 u83 83),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3382,(R (R Z7504 u88 88) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z5131 u14 14) u78 78) u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1757,Z5787,Z1757,Z1757⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3708,(R (R Z7652 u88 88) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u93 Z1077 93),Z5197,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1972 u104 104),Z6010,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2968,(R (R Z6818 u28 28) u88 88),Z2968,Z2968⟩,(R (R Z4128 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4388,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1381 u28 28),(R Z5386 u56 56),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2313 109),Z6224,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3232 u64 64),(R (R Z7215 u83 83) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5079 u14 14) u78 78),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u29 Z1554 29),(R Z5617 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),(R (R Z6452 u28 28) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3500,(R Z7532 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5147 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1801,(R Z5826 u103 103),Z1801,Z1801⟩,⟨Z2770,(R (R Z6608 u104 104) u116 116),Z2770,Z2770⟩,⟨Z3762,(R Z7694 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z1139,Z5241,Z1139,Z1139⟩,⟨Z2031,(R Z6052 u83 83),Z2031,Z2031⟩,⟨Z3006,(R Z6865 u44 44),Z3006,Z3006⟩,(R (R Z4156 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4524 u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1446,Z5415,Z1446,Z1446⟩,⟨(R u45 Z2330 45),Z6274,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3301 128),(R Z7269 u104 104),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5096 u14 14) u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1592 93),Z5693,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),(R Z6484 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3578,(R Z7555 u116 116),Z3578,Z3578⟩⟩,⟨⟨Z931,(R (R Z5163 u14 14) u78 78),Z931,Z931⟩,⟨Z1834,Z5899,Z1834,Z1834⟩,⟨Z2787,(R Z6656 u116 116),Z2787,Z2787⟩,⟨Z3818,(R Z7743 u104 104),Z3818,Z3818⟩⟩,⟨⟨Z1167,(R Z5291 u103 103),Z1167,Z1167⟩,⟨Z2146,Z6084,Z2146,Z2146⟩,⟨Z3037,(R Z6980 u88 88),Z3037,Z3037⟩,(R (R Z4179 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4274,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1287 93),(R Z5336 u56 56),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,(R Z6140 u104 104),Z2225,Z2225⟩,⟨(R u128 Z3084 128),(R Z7089 u116 116),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4648 u103 103),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1486 93),(R Z5524 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6386,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3331,(R (R Z7490 u28 28) u83 83),Z3331,Z3331⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5118 u14 14) u78 78),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5747 u56 56),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6538 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3647,(R (R (R Z7612 u44 44) u83 83) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z1008,(R (R (R Z5183 u14 14) u56 56) u78 78),Z1008,Z1008⟩,⟨Z1937,Z5990,Z1937,Z1937⟩,⟨(R u49 Z2895 49),Z6754,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3879,(R (R Z7820 u44 44) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1348,Z5372,Z1348,Z1348⟩,⟨(R (R Z2291 u76 76) u106 106),Z6194,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7138 u44 44),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z5067 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1502 29),(R Z5570 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R (R Z6424 u44 44) u83 83),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3434,(R Z7508 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5135 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1762 u106 106),(R Z5794 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2720 113),(R Z6574 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3719,(R (R (R Z7661 u88 88) u104 104) u116 116),Z3719,Z3719⟩⟩,⟨⟨Z1095,Z5207,Z1095,Z1095⟩,⟨(R Z1976 u104 104),Z6018,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2985,(R (R Z6833 u28 28) u116 116),Z2985,Z2985⟩,(R (R Z4136 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4420,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1393,(R Z5391 u103 103),Z1393,Z1393⟩,⟨(R u109 Z2317 109),(R Z6244 u83 83),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 Z3242 128),(R (R Z7232 u88 88) u116 116),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5083 u14 14) u78 78),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u29 Z1564 29),(R Z5636 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R Z6460 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3506,(R (R Z7539 u44 44) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z906,(R (R Z5151 u14 14) u78 78),Z906,Z906⟩,⟨(R Z1814 u103 103),(R Z5837 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2775,(R Z6616 u104 104),Z2775,Z2775⟩,⟨Z3767,(R (R Z7715 u28 28) u44 44),Z3767,Z3767⟩⟩,⟨⟨(R Z1144 u88 88),Z5249,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2052 u8 8),(R Z6060 u28 28),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3018,(R Z6894 u44 44),Z3018,Z3018⟩,(R (R (R Z4162 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4546,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1454,(R Z5423 u103 103),Z1454,Z1454⟩,⟨(R u45 Z2335 45),(R Z6350 u83 83),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3305 128),(R Z7308 u88 88),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z5100 u14 14) u78 78),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1604,Z5701,Z1604,Z1604⟩,⟨(R u113 Z2554 113),(R Z6496 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3595,(R (R (R Z7570 u83 83) u88 88) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z941,(R (R (R Z5167 u14 14) u78 78) u103 103),Z941,Z941⟩,⟨Z1853,Z5956,Z1853,Z1853⟩,⟨(R Z2810 u56 56),(R Z6664 u116 116),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3843,(R Z7751 u44 44),Z3843,Z3843⟩⟩,⟨⟨(R (R Z1196 u83 83) u88 88),(R Z5303 u56 56),(R (R Z1196 u83 83) u88 88),(R (R Z1196 u83 83) u88 88)⟩,⟨(R Z2158 u44 44),Z6092,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3043,(R Z7011 u104 104),Z3043,Z3043⟩,(R (R Z4184 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29744 ok29744)
