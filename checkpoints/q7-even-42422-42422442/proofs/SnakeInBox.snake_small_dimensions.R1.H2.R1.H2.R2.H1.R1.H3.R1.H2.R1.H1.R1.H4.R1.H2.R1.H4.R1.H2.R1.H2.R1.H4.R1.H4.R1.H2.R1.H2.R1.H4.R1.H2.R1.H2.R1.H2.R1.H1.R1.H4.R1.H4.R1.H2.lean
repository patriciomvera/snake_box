import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s19538 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954855485616750622) (lf 57349) (lf 57349)) (node (lf 11745452199) (lf 107762541953080) (lf 11745452199) (lf 11745452199)) (lf 16443547813) (lf 3211577)) (node (node (lf 9740061023700435124228) (lf 6641611587432091074604) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 135801968320663) (lf 6051207673089068548108) (lf 135801968320663) (lf 135801968320663)) (lf 7584210991) (lf 3277173)) (node (node (lf 1237015) (lf 8855401024664405458996) (lf 1237015) (lf 1237015)) (node (lf 15570862216) (lf 747680006884605974) (lf 15570862216) (lf 15570862216)) (lf 8121147507) (lf 92369916264488)) (node (node (lf 88859811120685952352403462) (lf 1130494775464869902) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 2056413) (lf 130857453863016) (lf 2056413) (lf 2056413)) (lf 3326211) (lf 1135039055815114819))) (node (node (node (lf 1335431) (lf 954858784151683102) (lf 1335431) (lf 1335431)) (node (lf 1974445) (lf 1044942876092203076) (lf 1974445) (lf 1974445)) (lf 16577847527) (lf 3162439)) (node (node (lf 1140957195) (lf 9150404810258172526636) (lf 1140957195) (lf 1140957195)) (node (lf 172627352502314) (lf 7231862345302922264590) (lf 172627352502314) (lf 172627352502314)) (lf 132507192107241) (lf 3359103)) (node (node (lf 10067542152) (lf 9298276005921082507318) (lf 10067542152) (lf 10067542152)) (node (lf 184724396580880) (lf 1062939679261130788) (lf 184724396580880) (lf 184724396580880)) (lf 1117028513516142806) (lf 963865983540641827)) (node (node (lf 31338833158153) (lf 1044920335634071572) (lf 31338833158153) (lf 31338833158153)) (lf 16980353237) (lf 3522833) (lf 954855485616750608))) (node (node (node (lf 4630814725) (lf 1117009263874179102) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 1130537662458789992) (lf 29140480991253) (lf 29140480991253)) (lf 16712016103) (lf 3277145)) (node (node (lf 9961448974183116652550) (lf 9298276000423524368428) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 581699) (lf 9529917454) (lf 581699) (lf 581699)) (lf 68727329415253) (lf 116559171977232)) (node (node (lf 1351843) (lf 698134917183275016) (lf 1351843) (lf 1351843)) (node (lf 1098999269653364884) (lf 127554355527716) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 13872496543863466164280) (lf 963870386754863158)) (node (node (lf 7181017131) (lf 16845553686) (lf 7181017131) (lf 7181017131)) (lf 1892581) (lf 3359007) (lf 954858784151683088))) (node (node (node (lf 4764852231) (lf 783718700582027304) (lf 4764852231) (lf 4764852231)) (node (lf 134152566751396) (lf 7305586267904576503816) (lf 134152566751396) (lf 134152566751396)) (lf 68726792429613) (lf 3342691)) (node (node (lf 14161436819) (lf 9150539919346505515054) (lf 14161436819) (lf 14161436819)) (node (lf 1468229558381068294) (lf 91269397528596) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 139104933028053) (lf 95668450738206)) (node (node (lf 99517145063557) (lf 1130533257969762312) (lf 99517145063557) (lf 99517145063557)) (node (lf 1108007568553853078) (lf 130849266335800) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139105000128732) (lf 1117009268907638868)) (node (node (lf 11068532865973856010252) (lf 137999849816102) (lf 11068532865973856010252) (lf 11068532865973856010252)) (lf 7315726437) (lf 3309867) (lf 1135007169977434128)))) (node (node (node (node (lf 548871) (lf 1116985074618007582) (lf 548871) (lf 548871)) (node (lf 16040452263) (lf 16844980280) (lf 16040452263) (lf 16040452263)) (lf 7986815079) (lf 3391803)) (node (node (lf 1122439) (lf 783720899605282860) (lf 1122439) (lf 1122439)) (node (lf 135252212498582) (lf 9395699724) (lf 135252212498582) (lf 135252212498582)) (lf 16175194347) (lf 3309943)) (node (node (lf 47832447049751) (lf 9298239976024551850036) (lf 47832447049751) (lf 47832447049751)) (node (lf 14765555852) (lf 891795194960723990) (lf 14765555852) (lf 14765555852)) (lf 7986896951) (lf 1080971124227833896)) (node (node (lf 6715398561535624495238) (lf 137998239399950) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1826971) (lf 135255903092846) (lf 1826971) (lf 1826971)) (lf 3383707) (lf 92361661333520))) (node (node (node (lf 1597579) (lf 1116988373152940062) (lf 1597579) (lf 1597579)) (node (lf 3691421747) (lf 108862053679174) (lf 3691421747) (lf 3691421747)) (lf 16577781927) (lf 3293511)) (node (node (lf 3020005381) (lf 8855392013067104190508) (lf 3020005381) (lf 3020005381)) (node (lf 1400987) (lf 9076536752677232869390) (lf 1400987) (lf 1400987)) (lf 1990771) (lf 3473791)) (node (node (lf 156136825651220) (lf 1135023662652194900) (lf 156136825651220) (lf 156136825651220)) (node (lf 14430150867) (lf 8560172045895129923620) (lf 14430150867) (lf 14430150867)) (lf 1117028512710705334) (lf 107214061436974)) (node (node (lf 10920940896786378440740) (lf 738675561106538518) (lf 10920940896786378440740) (lf 10920940896786378440740)) (lf 794719) (lf 3162391) (lf 1116985074618007568))) (node (node (node (lf 10000375941) (lf 1117010363385823262) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864357) (lf 1130534364192292972) (lf 64325255864357) (lf 64325255864357)) (lf 136905372803241) (lf 3440987)) (node (node (lf 9346855575561) (lf 810743596881182766) (lf 9346855575561) (lf 9346855575561)) (node (lf 1630403) (lf 1107963581578215438) (lf 1630403) (lf 1630403)) (lf 66528306044981) (lf 6442737680)) (node (node (lf 1351717) (lf 738675560167014408) (lf 1351717) (lf 1351717)) (node (lf 5839151127) (lf 1062940778772758566) (lf 5839151127) (lf 5839151127)) (lf 136905708437736) (lf 1080963977066709046)) (node (node (lf 11611234443) (lf 1130511269615927332) (lf 11611234443) (lf 11611234443)) (lf 1876131) (lf 3490079) (lf 1116988373152940048))) (node (node (node (lf 9597689991) (lf 9150404808059149271080) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 8707610875103090622472) (lf 31339772796967) (lf 31339772796967)) (lf 139104127639725) (lf 3309929)) (node (node (lf 5704425491) (lf 9150548926545760272430) (lf 5704425491) (lf 5704425491)) (node (lf 1892551) (lf 129752305074196) (lf 1892551) (lf 1892551)) (lf 136905641074869) (lf 116553870237726)) (node (node (lf 6641602578041397330052) (lf 698136016963354636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8120967255) (lf 15838576696) (lf 8120967255) (lf 8120967255)) (lf 25636552814) (lf 117660831187030)) (node (node (lf 15906218149) (lf 1130512369261789222) (lf 15906218149) (lf 15906218149)) (lf 7852630117) (lf 3440941) (lf 1117009263874179088)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038942) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071952929991475342) (lf 130852286480440) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 7449927719) (lf 3522875)) (node (node (lf 1006739467) (lf 7822230229749414133804) (lf 1006739467) (lf 1006739467)) (node (lf 66524279136297) (lf 6124985643284297842702) (lf 66524279136297) (lf 66524279136297)) (lf 1080995317913796782) (lf 3219847)) (node (node (lf 12282159239) (lf 9150539923744552026166) (lf 12282159239) (lf 12282159239)) (node (lf 16040648847) (lf 7231871364596804927524) (lf 16040648847) (lf 16040648847)) (lf 113038991888536552793096246) (lf 963864884028997667)) (node (node (lf 8486322024707295297670) (lf 16845488142) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1810525) (lf 3326217) (lf 116553869934608))) (node (node (node (lf 1089541) (lf 1080962874132037662) (lf 1089541) (lf 1089541)) (node (lf 12148170899) (lf 1130533262130511942) (lf 12148170899) (lf 12148170899)) (lf 66528037642281) (lf 3342667)) (node (node (lf 1171471) (lf 8855401020266358947884) (lf 1171471) (lf 1171471)) (node (lf 4094074925) (lf 747675608838094862) (lf 4094074925) (lf 4094074925)) (lf 13651122103080490516530) (lf 92369915805712)) (node (node (lf 1288081172555022350) (lf 1117010363385905238) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 14430134419) (lf 891802891542118436) (lf 14430134419) (lf 14430134419)) (lf 8121147509) (lf 1135002774548742190)) (node (node (lf 15637749927) (lf 137998776074262) (lf 15637749927) (lf 15637749927)) (lf 778271) (lf 3293463) (lf 819749693805658128))) (node (node (node (lf 13221798021) (lf 138546787385374) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025198314593337380) (lf 16510050422) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 7315742763) (lf 3375457)) (node (node (lf 1224988445433233416) (lf 7822239238048180518958) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1459221259480481796) (lf 6125057704176870785044) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 112434528969722038816768052) (lf 131954482479120)) (node (node (lf 29139809902597) (lf 137997836550152) (lf 29139809902597) (lf 29139809902597)) (node (lf 65426781003799) (lf 127554489745446) (lf 65426781003799) (lf 65426781003799)) (lf 2056435) (lf 963886874261880899)) (node (node (lf 8633859947400709554314) (lf 1044925283906158628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1892515) (lf 3162407) (lf 98962489376784))) (node (node (node (lf 13355835527) (lf 9298113868637915480104) (lf 13355835527) (lf 13355835527)) (node (lf 30239992635415) (lf 127552476479496) (lf 30239992635415) (lf 30239992635415)) (lf 16175177901) (lf 3244399)) (node (node (lf 12147925139) (lf 1135002771931267118) (lf 12147925139) (lf 12147925139)) (node (lf 14430036103) (lf 7305649325995941199894) (lf 14430036103) (lf 14430036103)) (lf 134705544077493) (lf 131954482479134)) (node (node (lf 8412526040113556504708) (lf 85221547048972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 189124053745748) (lf 127556503011396) (lf 189124053745748) (lf 189124053745748)) (lf 3162371) (lf 1117010368419266646)) (node (node (lf 1433647) (lf 1130531060959739942) (lf 1433647) (lf 1433647)) (lf 15906709733) (lf 3408175) (lf 1117010363385823248)))) (node (node (node (node (lf 1335429) (lf 1116987273641295902) (lf 1335429) (lf 1335429)) (node (lf 1433769) (lf 1269816) (lf 1433769) (lf 1433769)) (lf 16040927463) (lf 3195205)) (node (node (lf 11476770955) (lf 9297969755648862617644) (lf 11476770955) (lf 11476770955)) (node (lf 1405189058262908968) (lf 6124994650483552600078) (lf 1405189058262908968) (lf 1405189058262908968)) (lf 62129856913489) (lf 3441021)) (node (node (lf 1237141) (lf 1116992771199860790) (lf 1237141) (lf 1237141)) (node (lf 15973728398) (lf 91270471270436) (lf 15973728398) (lf 15973728398)) (lf 136905775440055) (lf 107213927219244)) (node (node (lf 57727112241189) (lf 1130494775867523092) (lf 57727112241189) (lf 57727112241189)) (lf 8389369941) (lf 3244303) (lf 136347495153680))) (node (node (node (lf 4630585349) (lf 1080963973643681822) (lf 4630585349) (lf 4630585349)) (node (lf 1482805) (lf 138004279394384) (lf 1482805) (lf 1482805)) (lf 13282196222757368004648) (lf 3342673)) (node (node (lf 25839664226311) (lf 1116987273641721900) (lf 25839664226311) (lf 25839664226311)) (node (lf 8389107757) (lf 91268994875406) (lf 8389107757) (lf 8389107757)) (lf 16577880275) (lf 98959536447504)) (node (node (lf 303139) (lf 1117024657037197408) (lf 303139) (lf 303139)) (node (lf 5704818709) (lf 1071946878650286116) (lf 5704818709) (lf 5704818709)) (lf 8121131113) (lf 98966986031156)) (node (node (lf 15637749897) (lf 1130531059885998102) (lf 15637749897) (lf 15637749897)) (lf 843877) (lf 3440925) (lf 1080958476085461008))) (node (node (node (lf 2617319431) (lf 774711501327269928) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573477) (lf 8559928836122088685576) (lf 134702322573477) (lf 134702322573477)) (lf 68727060930667) (lf 3539297)) (node (node (lf 1543675923) (lf 9297978763947629002798) (lf 1543675923) (lf 1543675923)) (node (lf 15369674949) (lf 8781388850795878055956) (lf 15369674949) (lf 15369674949)) (lf 139104664576213) (lf 138551552344080)) (node (node (lf 88255274378863047984037892) (lf 85221278613512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1108007568553951430) (lf 13153894456) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1711436585662906428) (lf 1080980466318344227)) (node (node (lf 11068316684945203691532) (lf 1130534359360454692) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 1990851) (lf 3326247) (lf 954863182198259728))) (node (node (node (lf 1122313) (lf 1080956277062631464) (lf 1122313) (lf 1122313)) (node (lf 11437512781245968695334) (lf 639588116658765836) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 9298240007368016167084) (lf 3391859)) (node (node (lf 14295408773) (lf 819754094670823476) (lf 14295408773) (lf 14295408773)) (node (lf 15637979273) (lf 8781388851895389683734) (lf 15637979273) (lf 15637979273)) (lf 9150688575524852891828) (lf 783718705078321192)) (node (node (lf 56628540203047) (lf 1130533258238197772) (lf 56628540203047) (lf 56628540203047)) (node (lf 761939) (lf 127556637229126) (lf 761939) (lf 761939)) (lf 3260675) (lf 138549404860512)) (node (node (lf 1360112928808026126) (lf 1130537658029604902) (lf 1360112928808026126) (lf 1360112928808026126)) (lf 16443613413) (lf 3424565) (lf 138546787385360))))) (node (node (node (node (node (lf 90117) (lf 963862685005709342) (lf 90117) (lf 90117)) (node (lf 11745452175) (lf 138001863180344) (lf 11745452175) (lf 11745452175)) (lf 15369543845) (lf 3277113)) (node (node (lf 1188972292462395396) (lf 6715398563727063498796) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 100617260679318) (lf 7305649320498383061004) (lf 100617260679318) (lf 100617260679318)) (lf 7449960495) (lf 3162487)) (node (node (lf 30238650327059) (lf 1080962874132398132) (lf 30238650327059) (lf 30238650327059)) (node (lf 1486246156182241290) (lf 91269531746326) (lf 1486246156182241290) (lf 1486246156182241290)) (lf 8121147479) (lf 92365419733032)) (node (node (lf 127005875314855) (lf 137998239203342) (lf 127005875314855) (lf 127005875314855)) (node (lf 1810587) (lf 135255500439656) (lf 1810587) (lf 1810587)) (lf 3449251) (lf 1135039060579942512))) (node (node (node (lf 1597575) (lf 963865983540641822) (lf 1597575) (lf 1597575)) (node (lf 1974441) (lf 1130531062973005892) (lf 1974441) (lf 1974441)) (lf 16040911047) (lf 3211591)) (node (node (lf 3020005387) (lf 9297978762848117375020) (lf 3020005387) (lf 3020005387)) (node (lf 1466539) (lf 7305649321597894688782) (lf 1466539) (lf 1466539)) (lf 16175194349) (lf 3383707)) (node (node (lf 1269907) (lf 8855401042256591503444) (lf 1269907) (lf 1269907)) (node (lf 1513271053890756624) (lf 1098968476816965668) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 1117028513516142774) (lf 95663954444323)) (node (node (lf 57728185999397) (lf 1130538756333289492) (lf 57728185999397) (lf 57728185999397)) (lf 2072797) (lf 3195157) (lf 963862685005709328))) (node (node (node (lf 9463472261) (lf 1135023662652096542) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412517) (lf 1130538761970434152) (lf 64324987412517) (lf 64324987412517)) (lf 136905372803301) (lf 3342681)) (node (node (lf 11745222795) (lf 6715425586424339398702) (lf 11745222795) (lf 11745222795)) (node (lf 614467) (lf 891790796914212878) (lf 614467) (lf 614467)) (lf 68727329415221) (lf 116561319460880)) (node (node (lf 1368227) (lf 698136016694919176) (lf 1368227) (lf 1368227)) (node (lf 1098995421161226388) (lf 129753378816036) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 136905775554793) (lf 963870381587324982)) (node (node (lf 3154468875) (lf 747687708499165220) (lf 3154468875) (lf 3154468875)) (lf 1925349) (lf 3408159) (lf 963865983540641808))) (node (node (node (lf 2617434119) (lf 810740298346299432) (lf 2617434119) (lf 2617434119)) (node (lf 134152566751380) (lf 8707601867903835865096) (lf 134152566751380) (lf 134152566751380)) (lf 13429734148749317144620) (lf 3178857)) (node (node (lf 7748434236364146507923) (lf 9298113871936450363438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12027736550504384708614) (lf 9932570644) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104933028021) (lf 98960543219742)) (node (node (lf 125906229469349) (lf 1130534357481406472) (lf 125906229469349) (lf 125906229469349)) (node (lf 9076798001593970114710) (lf 135247849717816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105000063196) (lf 1135023662652096579)) (node (node (lf 11611234469) (lf 882796796832153638) (lf 11611234469) (lf 11611234469)) (lf 7852597349) (lf 3326251) (lf 963886874261880848)))) (node (node (node (node (lf 155659) (lf 1134999473395925022) (lf 155659) (lf 155659)) (node (lf 16040452239) (lf 127553751547960) (lf 16040452239) (lf 16040452239)) (lf 7047274567) (lf 3440955)) (node (node (lf 1122437) (lf 8855220876281263800364) (lf 1122437) (lf 1122437)) (node (lf 1107986125593821334) (lf 127552744914956) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16175194343) (lf 3424633)) (node (node (lf 10256777044238822162438) (lf 9298276004821570879540) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15839297676) (lf 1044917583902015510) (lf 15839297676) (lf 15839297676)) (lf 7986798679) (lf 1134999476013858856)) (node (node (lf 8486322024707362447522) (lf 1062934733740933134) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 2056403) (lf 3178761) (lf 94560953024528))) (node (node (node (lf 1335443) (lf 1135002771930857502) (lf 1335443) (lf 1335443)) (node (lf 3691405331) (lf 138001997496390) (lf 3691405331) (lf 3691405331)) (lf 15503777959) (lf 3342663)) (node (node (lf 9887652990688889487364) (lf 9150539918246993887276) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2056363) (lf 90169483231246) (lf 2056363) (lf 2056363)) (lf 7986913395) (lf 3506559)) (node (node (lf 156136825651212) (lf 9150666041026793046100) (lf 156136825651212) (lf 156136825651212)) (node (lf 16309199059) (lf 8781532974780047196196) (lf 16309199059) (lf 16309199059)) (lf 1112522164304265398) (lf 1080959579020197934)) (node (node (lf 10920940888539839889416) (lf 747682760361295894) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 6510338079) (lf 3211543) (lf 1134999473395925008))) (node (node (node (lf 11074117765) (lf 1135024762163740702) (lf 11074117765) (lf 11074117765)) (node (lf 64325255864341) (lf 16846258284) (lf 64325255864341) (lf 64325255864341)) (lf 16712016041) (lf 3490139)) (node (node (lf 44531361898509) (lf 8855247898978539700270) (lf 44531361898509) (lf 44531361898509)) (node (lf 1728707) (lf 127552879132686) (lf 1728707) (lf 1728707)) (lf 68727329300565) (lf 10939531280)) (node (node (lf 29140078370853) (lf 747682759421771784) (lf 29140078370853) (lf 29140078370853)) (node (lf 7986667591) (lf 11140530214) (lf 7986667591) (lf 7986667591)) (lf 16712122600) (lf 1135007172595253302)) (node (node (lf 15772000427) (lf 891802896575283236) (lf 15772000427) (lf 15772000427)) (lf 1925351) (lf 3522847) (lf 1135002771930857488))) (node (node (node (lf 11208302727) (lf 7896161319033439420456) (lf 11208302727) (lf 11208302727)) (node (lf 31339772698647) (lf 91268592222216) (lf 31339772698647) (lf 31339772698647)) (lf 15906726061) (lf 3342697)) (node (node (lf 3556941829) (lf 9298122879135705120814) (lf 3556941829) (lf 3556941829)) (node (lf 15503909063) (lf 6125057705276382412822) (lf 15503909063) (lf 15503909063)) (lf 139104664461525) (lf 117653516083230)) (node (node (lf 8412526040113757855906) (lf 1130494775330652172) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8120967253) (lf 15972810808) (lf 8120967253) (lf 8120967253)) (lf 25636552798) (lf 1080981565829988387)) (node (node (lf 15906218125) (lf 91269867634726) (lf 15906218125) (lf 15906218125)) (lf 7315693637) (lf 3457325) (lf 1135023662652096528)))) (node (node (node (node (lf 1106053) (lf 963864884028997662) (lf 1106053) (lf 1106053)) (node (lf 11745468585) (lf 138004682096696) (lf 11745468585) (lf 11745468585)) (lf 7986798663) (lf 3350935)) (node (node (lf 2885804043) (lf 810742497369554988) (lf 2885804043) (lf 2885804043)) (node (lf 66524279119913) (lf 666610813934665742) (lf 66524279119913) (lf 66524279119913)) (lf 1974385) (lf 3375485)) (node (node (lf 14429642887) (lf 9298113876334496874550) (lf 14429642887) (lf 14429642887)) (node (lf 15973728454) (lf 7305658340891777351716) (lf 15973728454) (lf 15973728454)) (lf 136905775538391) (lf 94564442800163)) (node (node (lf 1384489) (lf 738675560972320788) (lf 1384489) (lf 1384489)) (lf 6510321749) (lf 3178765) (lf 117653515780112))) (node (node (node (lf 872488965) (lf 1116991671687872542) (lf 872488965) (lf 872488965)) (node (lf 16308936883) (lf 1130534361642156102) (lf 16308936883) (lf 16308936883)) (lf 13282196226605860044900) (lf 3178833)) (node (node (lf 17043571204107) (lf 9150548925446248644652) (lf 17043571204107) (lf 17043571204107)) (node (lf 499765) (lf 8560036925811680657422) (lf 499765) (lf 499765)) (lf 16577896691) (lf 107213658325008)) (node (node (lf 157236471259158) (lf 1135024762163822678) (lf 157236471259158) (lf 157236471259158)) (node (lf 1744981) (lf 8560181053094384680996) (lf 1744981) (lf 1744981)) (lf 8121147497) (lf 1135014320159031342)) (node (node (lf 11342749833) (lf 1130511268676403222) (lf 11342749833) (lf 11342749833)) (lf 1827031) (lf 3326231) (lf 954857684640038928))) (node (node (node (lf 1105927) (lf 1117024657037197342) (lf 1105927) (lf 1105927)) (node (lf 93091568025198314593337364) (lf 16846340214) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16040960235) (lf 3408225)) (node (node (lf 1225023080250851340) (lf 7896026214343152943150) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11953940565910645915652) (lf 738671706507608084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139104933028083) (lf 136350381572112)) (node (node (lf 55528894308389) (lf 882790748243132424) (lf 55528894308389) (lf 55528894308389)) (node (lf 65426780905495) (lf 130853024677926) (lf 65426780905495) (lf 65426780905495)) (lf 2056427) (lf 963886881576763476)) (node (node (lf 1417261) (lf 1130531060825522212) (lf 1417261) (lf 1417261)) (lf 1990891) (lf 3211559) (lf 1080962874132037648))) (node (node (node (lf 11208417415) (lf 963862685677174824) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258023) (lf 134149546344456) (lf 65424633258023) (lf 65424633258023)) (lf 16980484325) (lf 3285391)) (node (node (lf 14295408787) (lf 9150666020136072118318) (lf 14295408787) (lf 14295408787)) (node (lf 15637995717) (lf 738672807629848598) (lf 15637995717) (lf 15637995717)) (lf 9298276040563618513108) (lf 136347495456798)) (node (node (lf 1368103) (lf 1044920335097200652) (lf 1368103) (lf 1368103)) (node (lf 189124053827670) (lf 1044943972181082182) (lf 189124053827670) (lf 189124053827670)) (lf 3195139) (lf 1135024762163740739)) (node (node (lf 25841409253391) (lf 1062940781927301158) (lf 25841409253391) (lf 25841409253391)) (lf 16443580645) (lf 3457327) (lf 1135024762163740688)))) (node (node (node (node (lf 1597573) (lf 1135001672419213342) (lf 1597573) (lf 1597573)) (node (lf 1974447) (lf 2056248) (lf 1974447) (lf 1974447)) (lf 16577798375) (lf 3260741)) (node (node (lf 11476787339) (lf 7822239236948668891180) (lf 11476787339) (lf 11476787339)) (node (lf 1405189058262892584) (lf 675618014800035854) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 62129722695761) (lf 3473789)) (node (node (lf 10134659209) (lf 1135007169977778230) (lf 10134659209) (lf 10134659209)) (node (lf 130856783495310) (lf 882795691481956388) (lf 130856783495310) (lf 130856783495310)) (lf 136905775308983) (lf 878300895061114926)) (node (node (lf 31338833174537) (lf 85222083723284) (lf 31338833174537) (lf 31338833174537)) (lf 761941) (lf 3375377) (lf 138546786844688))) (node (node (node (lf 1409392645) (lf 963886874261880862) (lf 1409392645) (lf 1409392645)) (node (lf 31339638579237) (lf 129752774836304) (lf 31339638579237) (lf 31339638579237)) (lf 13282196226605860044840) (lf 3424599)) (node (node (lf 25840603766799) (lf 1135001672419639340) (lf 25840603766799) (lf 25840603766799)) (node (lf 1024061) (lf 882783596854050830) (lf 1024061) (lf 1024061)) (lf 9224480056519836713138) (lf 98966985670672)) (node (node (lf 319523) (lf 1135039055815114848) (lf 319523) (lf 319523)) (node (lf 7852433429) (lf 11006509092) (lf 7852433429) (lf 7852433429)) (lf 66528306077753) (lf 98962489499700)) (node (node (lf 1400875) (lf 1062934734277804054) (lf 1400875) (lf 1400875)) (lf 942181) (lf 3473693) (lf 1116987273641295888))) (node (node (node (lf 4764803079) (lf 9150359772062875484200) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573461) (lf 78074452492296) (lf 134702322573461) (lf 134702322573461)) (lf 68726792478765) (lf 3228003)) (node (node (lf 10134659219) (lf 7896161322331974303790) (lf 10134659219) (lf 10134659219)) (node (lf 14295801989) (lf 9002749779680795328532) (lf 14295801989) (lf 14295801989)) (lf 139104664576181) (lf 92369915805726)) (node (node (lf 88255274414891845003001860) (lf 1044920334828765192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 999917328870719638) (lf 108857020432440) (lf 999917328870719638) (lf 999917328870719638)) (lf 1711436585126035516) (lf 1080980466318344259)) (node (node (lf 11068532865973856059428) (lf 11007123492) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1990819) (lf 3424553) (lf 963870381587218448))) (node (node (node (lf 22541129293831) (lf 1116985074618466344) (lf 22541129293831) (lf 22541129293831)) (node (lf 11437512780695877238806) (lf 7231763265011608305676) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1957999) (lf 3424627)) (node (node (lf 14295670933) (lf 954862083492184116) (lf 14295670933) (lf 14295670933)) (node (lf 15570878660) (lf 9002749780780306956310) (lf 15570878660) (lf 15570878660)) (lf 9298262528114529304756) (lf 878297596123529256)) (node (node (lf 88859811120685952419553314) (lf 1130538755796418572) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1558297154291384394) (lf 1071984262045827152) (lf 1558297154291384394) (lf 1558297154291384394)) (lf 3285391) (lf 138546787385411)) (node (node (lf 1360147563759878182) (lf 1130538757541249062) (lf 1360147563759878182) (lf 1360147563759878182)) (lf 15906676933) (lf 3359031) (lf 1117024657037197328))))) (node (node (node (node (node (lf 155653) (lf 92365419511838) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 108862053597240) (lf 16040452267) (lf 16040452267)) (lf 1892455) (lf 3309881)) (node (node (lf 1188972292932182022) (lf 7822203208151649861676) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 135252212596902) (lf 90169349013516) (lf 135252212596902) (lf 135252212596902)) (lf 7449927727) (lf 3252619)) (node (node (lf 47830836371475) (lf 1116991671688233012) (lf 47830836371475) (lf 47830836371475)) (node (lf 15906414733) (lf 82468741251094) (lf 15906414733) (lf 15906414733)) (lf 8121147447) (lf 107213658783784)) (node (node (lf 100617059360903) (lf 1130512367651176462) (lf 100617059360903) (lf 100617059360903)) (node (lf 1827027) (lf 134156257230956) (lf 1827027) (lf 1827027)) (lf 3482023) (lf 1135043453861691459))) (node (node (node (lf 1204363) (lf 95663954444318) (lf 1204363) (lf 1204363)) (node (lf 131953073684648) (lf 1130533261996294212) (lf 131953073684648) (lf 131953073684648)) (lf 16040911015) (lf 3227975)) (node (node (lf 1140957189) (lf 7896161321232462676012) (lf 1140957189) (lf 1140957189)) (node (lf 1466523) (lf 738668409583337486) (lf 1466523) (lf 1466523)) (lf 16175194345) (lf 3408255)) (node (node (lf 1269899) (lf 1080980466318442580) (lf 1269899) (lf 1269899)) (node (lf 1728595) (lf 1107975676205924388) (lf 1728595) (lf 1728595)) (lf 1117028513516011702) (lf 95668451147822)) (node (node (lf 57727112224777) (lf 10403086356) (lf 57727112224777) (lf 57727112224777)) (lf 1826911) (lf 3277077) (lf 92365419511824))) (node (node (node (lf 11074084997) (lf 117654187327518) (lf 11074084997) (lf 11074084997)) (node (lf 64324987412501) (lf 16846225512) (lf 64324987412501) (lf 64324987412501)) (lf 16712016101) (lf 3359067)) (node (node (lf 11745222791) (lf 7822230230848925761582) (lf 11745222791) (lf 11745222791)) (node (lf 680003) (lf 1044913185855504398) (lf 680003) (lf 680003)) (lf 68727597867093) (lf 117653515821072)) (node (node (lf 1400995) (lf 1130481580922486792) (lf 1400995) (lf 1400995)) (node (lf 1098999269653250196) (lf 9076870031144286797860) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 136905708437736) (lf 963877534855512118)) (node (node (lf 7181033515) (lf 90170355810340) (lf 7181033515) (lf 7181033515)) (lf 1990885) (lf 3440927) (lf 95663954444304))) (node (node (node (lf 4764917767) (lf 7822239234749645635624) (lf 4764917767) (lf 4764917767)) (node (lf 134152566636692) (lf 90169080578056) (lf 134152566636692) (lf 134152566636692)) (lf 16175177963) (lf 3211625)) (node (node (lf 1220629) (lf 963865984212058158) (lf 1220629) (lf 1220629)) (node (lf 12027736550504384708614) (lf 891794095449096212) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 136905641205973) (lf 100066497314846)) (node (node (lf 99517413499013) (lf 1130538755527983112) (lf 99517413499013) (lf 99517413499013)) (node (lf 6510272597) (lf 655416) (lf 6510272597) (lf 6510272597)) (lf 1139548161054703836) (lf 1135023667417153620)) (node (node (lf 11611234445) (lf 1130511269750145062) (lf 11611234445) (lf 11611234445)) (lf 7047258181) (lf 3375405) (lf 116554675683344)))) (node (node (node (node (lf 548875) (lf 783720896249823262) (lf 548875) (lf 548875)) (node (lf 96218744414351) (lf 138004279394360) (lf 96218744414351) (lf 96218744414351)) (lf 7047274535) (lf 3473723)) (node (node (lf 1384585) (lf 9150368781461153497132) (lf 1384585) (lf 1384585)) (node (lf 31339772813353) (lf 134149814779916) (lf 31339772813353) (lf 31339772813353)) (lf 16040943791) (lf 3449251)) (node (node (lf 12282159251) (lf 954863183003811894) (lf 12282159251) (lf 12282159251)) (node (lf 15839494284) (lf 1071939182068891670) (lf 15839494284) (lf 15839494284)) (lf 7986798647) (lf 783720904101576748)) (node (node (lf 8486285992611741450374) (lf 1130538755930636302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1728667) (lf 3211529) (lf 95660598870032))) (node (node (node (lf 1597587) (lf 954862082686615582) (lf 1597587) (lf 1597587)) (node (lf 7717969971) (lf 1130531063107223622) (lf 7717969971) (lf 7717969971)) (lf 1908841) (lf 3162443)) (node (node (lf 11610988683) (lf 9298113870836938735660) (lf 11610988683) (lf 11610988683)) (node (lf 2056347) (lf 747675607227482126) (lf 2056347) (lf 2056347)) (lf 7852679251) (lf 3539327)) (node (node (lf 1279072875734794252) (lf 9298239993616737894484) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 14295916691) (lf 9076680879959936892964) (lf 14295916691) (lf 14295916691)) (lf 2039929) (lf 1080971124630487086)) (node (node (lf 11342766245) (lf 1130494776001740822) (lf 11342766245) (lf 11342766245)) (lf 778327) (lf 3227927) (lf 783720896249823248))) (node (node (node (lf 13221601413) (lf 131948912312350) (lf 13221601413) (lf 13221601413)) (node (lf 64324987297813) (lf 1130538762373087342) (lf 64324987297813) (lf 64324987297813)) (lf 9150666052579048063144) (lf 3539291)) (node (node (lf 44531361898505) (lf 9150395804158429397038) (lf 44531361898505) (lf 44531361898505)) (node (lf 1459221260487139394) (lf 135249460641806) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 68727329300533) (lf 6442999824)) (node (node (lf 24741763391493) (lf 1130494775062216712) (lf 24741763391493) (lf 24741763391493)) (node (lf 5839052823) (lf 891803991053746214) (lf 5839052823) (lf 5839052823)) (lf 16712106216) (lf 1135007169977540662)) (node (node (lf 11745452171) (lf 1130512369127571492) (lf 11745452171) (lf 11745452171)) (lf 1990887) (lf 3195173) (lf 954862082686615568))) (node (node (node (lf 10134610055) (lf 954855486422417448) (lf 10134610055) (lf 10134610055)) (node (lf 65424767508519) (lf 1062924286098341896) (lf 65424767508519) (lf 65424767508519)) (lf 16175177957) (lf 3244397)) (node (node (lf 5704687637) (lf 1080959575597514798) (lf 5704687637) (lf 5704687637)) (node (lf 14430036103) (lf 738672806019235862) (lf 14430036103) (lf 14430036103)) (lf 139104664461493) (lf 6442999838)) (node (node (lf 8412490009117514285188) (lf 137998104985612) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 189122443133012) (lf 16375513144) (lf 189122443133012) (lf 189122443133012)) (lf 25636487262) (lf 1080981571400237142)) (node (node (lf 130303739076749) (lf 137999850012710) (lf 130303739076749) (lf 130303739076749)) (lf 7852564549) (lf 3506477) (lf 117654187327504)))) (node (node (node (node (lf 1138821) (lf 94564442800158) (lf 1138821) (lf 1138821)) (node (lf 1433773) (lf 138005084799032) (lf 1433773) (lf 1433773)) (lf 7986798631) (lf 3547567)) (node (node (lf 5033287691) (lf 8855247897879028072492) (lf 5033287691) (lf 5033287691)) (node (lf 1405189058262908980) (lf 666610815545278478) (lf 1405189058262908980) (lf 1405189058262908980)) (lf 62129856946281) (lf 3391869)) (node (node (lf 14429905047) (lf 8855401025763917086774) (lf 14429905047) (lf 14429905047)) (node (lf 14899789966) (lf 8560036937906308562980) (lf 14899789966) (lf 14899789966)) (lf 136905775538359) (lf 94568939520044)) (node (node (lf 31338833174565) (lf 1130493676355878932) (lf 31338833174565) (lf 31338833174565)) (lf 8389402717) (lf 3244301) (lf 6442696720))) (node (node (node (lf 1409359877) (lf 1135006070465789982) (lf 1409359877) (lf 1409359877)) (node (lf 16308953267) (lf 1130538759688732742) (lf 16308953267) (lf 16308953267)) (lf 108807751488355205487820840) (lf 3211601)) (node (node (lf 25839664226315) (lf 9298122878036193493036) (lf 25839664226315) (lf 25839664226315)) (node (lf 8389107765) (lf 8707610878401625505806) (lf 8389107765) (lf 8389107765)) (lf 16443662547) (lf 94568939094032)) (node (node (lf 157236471259150) (lf 9150666042126304673878) (lf 157236471259150) (lf 157236471259150)) (node (lf 7852433491) (lf 8707755005684329529380) (lf 7852433491) (lf 7852433491)) (lf 66528440295481) (lf 954870335466537012)) (node (node (lf 15637749925) (lf 1130512368188047382) (lf 15637749925) (lf 15637749925)) (lf 6510338129) (lf 3375389) (lf 963864884028997648))) (node (node (node (lf 1006706695) (lf 1135039055815114782) (lf 1006706695) (lf 1006706695)) (node (lf 93091568025196665124454420) (lf 76974940848136) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 1126030764565946538) (lf 3473761)) (node (node (lf 1225023080250851336) (lf 819750796135940142) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1745093) (lf 7231862348601457147924) (lf 1745093) (lf 1745093)) (lf 136905641320661) (lf 138549404860432)) (node (node (lf 29140078338053) (lf 1130511267736879112) (lf 29140078338053) (lf 29140078338053)) (node (lf 103367511432038389123694614) (lf 134151559610406) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 2072701) (lf 116554675683395)) (node (node (lf 24741897609229) (lf 1062939682415673380) (lf 24741897609229) (lf 24741897609229)) (lf 1925315) (lf 3260711) (lf 1116991671687872528))) (node (node (node (lf 13355901063) (lf 8855401018067335692328) (lf 13355901063) (lf 13355901063)) (node (lf 65424633258007) (lf 5460875833932270125068) (lf 65424633258007) (lf 65424633258007)) (lf 15906676909) (lf 3457393)) (node (node (lf 117110136283283) (lf 9298239972726016966702) (lf 117110136283283) (lf 117110136283283)) (node (lf 13356277897) (lf 8560027923010472411158) (lf 13356277897) (lf 13356277897)) (lf 9298276040563618513076) (lf 138546787147806)) (node (node (lf 30239724216359) (lf 1130531059214909452) (lf 30239724216359) (lf 30239724216359)) (node (lf 189124053827668) (lf 1071965570347958342) (lf 189124053827668) (lf 189124053827668)) (lf 3219847) (lf 136347495694403)) (node (node (lf 61026049810447) (lf 1130533259983028262) (lf 61026049810447) (lf 61026049810447)) (lf 15638241477) (lf 3506479) (lf 131948912312336)))) (node (node (node (node (lf 1138823) (lf 810743593928343582) (lf 1138823) (lf 1138823)) (node (lf 1417385) (lf 1130512371275055172) (lf 1417385) (lf 1417385)) (lf 15638257863) (lf 3293509)) (node (node (lf 765696608578928779) (lf 819749696624312364) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 499755) (lf 6125057700878335901710) (lf 499755) (lf 499755)) (lf 1657386792662171752) (lf 3506557)) (node (node (lf 1237129) (lf 9150666024534118629430) (lf 1237129) (lf 1237129)) (node (lf 62128917192721) (lf 891802890870915108) (lf 62128917192721) (lf 62128917192721)) (lf 135805995245751) (lf 819750800632234030)) (node (node (lf 57728185999399) (lf 137998641856532) (lf 57728185999399) (lf 57728185999399)) (lf 1024093) (lf 3408145) (lf 783718697226534928))) (node (node (node (lf 4630618117) (lf 116554675683358) (lf 4630618117) (lf 4630618117)) (node (lf 31339638579221) (lf 138004547862608) (lf 31339638579221) (lf 31339638579221)) (lf 13282196226605860028456) (lf 3490135)) (node (node (lf 25840603750411) (lf 9150666019036560490540) (lf 25840603750411) (lf 25840603750411)) (node (lf 1597507) (lf 78070694739982) (lf 1597507) (lf 1597507)) (lf 2007157) (lf 100066497314832)) (node (node (lf 352291) (lf 1135043453861691488) (lf 352291) (lf 352291)) (node (lf 1098999269653364932) (lf 9003056033251550101540) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8121131065) (lf 107214464090164)) (node (node (lf 3154485291) (lf 1130537656955863062) (lf 3154485291) (lf 3154485291)) (lf 942187) (lf 3490077) (lf 1135001672419213328))) (node (node (node (lf 1543626759) (lf 7822203205952626606120) (lf 1543626759) (lf 1543626759)) (node (lf 134702322458773) (lf 81372987424776) (lf 134702322458773) (lf 134702322458773)) (lf 68727060930661) (lf 3260771)) (node (node (lf 12013707411) (lf 954858784957300782) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 9076536755975767752724) (lf 1630279) (lf 1630279)) (lf 134706483601589) (lf 107213658325022)) (node (node (lf 88255274414894044026257412) (lf 1130531058946473992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1108007568553951382) (lf 13288128568) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14020088509751603462204) (lf 1080980471888609364)) (node (node (lf 11068532857727317475340) (lf 16845668388) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 8929278100447367282850) (lf 3457321) (lf 100062001020944))) (node (node (node (lf 9740061023700435124228) (lf 1134999473396383784) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617327796375) (lf 8559928838321111941132) (lf 100617327796375) (lf 100617327796375)) (lf 7584211051) (lf 3539315)) (node (node (lf 117110136283269) (lf 8855392017465150701620) (lf 117110136283269) (lf 117110136283269)) (node (lf 13289160840) (lf 9076536757075279380502) (lf 13289160840) (lf 13289160840)) (lf 9298276040562678857908) (lf 810740302842593320)) (node (node (lf 88859811084653856798556166) (lf 10403020812) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1827037) (lf 1108013059601662032) (lf 1827037) (lf 1827037)) (lf 3293443) (lf 138551552344160)) (node (node (lf 1360147563759878158) (lf 11141341222) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 15906676901) (lf 3424567) (lf 1135039055815114768))))) (node (node (node (node (node (lf 286727) (lf 1080956277062172702) (lf 286727) (lf 286727)) (node (lf 11745419407) (lf 138001997414456) (lf 11745419407) (lf 11745419407)) (lf 7449944167) (lf 3359035)) (node (node (lf 1188972292932182020) (lf 7895990184446622285868) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 135252212596886) (lf 91268860657676) (lf 135252212596886) (lf 135252212596886)) (lf 13503521126143666995246) (lf 3277175)) (node (node (lf 47830836371463) (lf 1135006070466150452) (lf 47830836371463) (lf 47830836371463)) (node (lf 15839494340) (lf 10066788374) (lf 15839494340) (lf 15839494340)) (lf 7986896983) (lf 1080956280485314600)) (node (node (lf 127005875364007) (lf 85221681266702) (lf 127005875364007) (lf 127005875364007)) (node (lf 2056415) (lf 135255768875116) (lf 2056415) (lf 2056415)) (lf 3514795) (lf 1135043458626453624))) (node (node (node (lf 1335435) (lf 1080959575597105182) (lf 1335435) (lf 1335435)) (node (lf 1466419) (lf 1130538759554515012) (lf 1466419) (lf 1466419)) (lf 16577781959) (lf 3260743)) (node (node (lf 3020038157) (lf 954857685445673004) (lf 3020038157) (lf 3020038157)) (node (lf 2056371) (lf 8560027918612425900046) (lf 2056371) (lf 2056371)) (lf 16175177961) (lf 3441023)) (node (node (lf 156134677839884) (lf 1117009263874277460) (lf 156134677839884) (lf 156134677839884)) (node (lf 5839167571) (lf 11006312484) (lf 5839167571) (lf 5839167571)) (lf 9150697582724241866934) (lf 95663954616366)) (node (node (lf 57728185999369) (lf 16845537300) (lf 57728185999369) (lf 57728185999369)) (lf 6510338135) (lf 3293461) (lf 1080956277062172688))) (node (node (node (lf 13221568645) (lf 1080981565829988382) (lf 13221568645) (lf 13221568645)) (node (lf 31339638464533) (lf 1071986464089030764) (lf 31339638464533) (lf 31339638464533)) (lf 16712081641) (lf 3391835)) (node (node (lf 95667109314694) (lf 7896017207143898185774) (lf 95667109314694) (lf 95667109314694)) (node (lf 1614019) (lf 1071934784022380558) (lf 1614019) (lf 1614019)) (lf 68727597867061) (lf 117660831105040)) (node (node (lf 1466531) (lf 1130485978969063432) (lf 1466531) (lf 1466531)) (node (lf 1761367) (lf 91264834273318) (lf 1761367) (lf 1761367)) (lf 16712122612) (lf 100062001127478)) (node (node (lf 90068884478223274941366282) (lf 882795697320525860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1876163) (lf 3473695) (lf 1080959575597105168))) (node (node (node (lf 4765048839) (lf 819747497601056808) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 7305658325498614562824) (lf 1499191) (lf 1499191)) (lf 16980484331) (lf 3260777)) (node (node (lf 3556941843) (lf 8855401021365870575662) (lf 3556941843) (lf 3556941843)) (node (lf 1761479) (lf 1071938082557263892) (lf 1761479) (lf 1761479)) (lf 136905641205941) (lf 116559171977246)) (node (node (lf 125906229502117) (lf 16845438984) (lf 125906229502117) (lf 125906229502117)) (node (lf 8120885333) (lf 15570108472) (lf 8120885333) (lf 8120885333)) (lf 210014640652382) (lf 117654187327555)) (node (node (lf 11611185293) (lf 891803996086911014) (lf 11611185293) (lf 11611185293)) (lf 7047258149) (lf 3391789) (lf 1080980466318344208)))) (node (node (node (node (lf 548883) (lf 810742494416699422) (lf 548883) (lf 548883)) (node (lf 131403384938639) (lf 138004547862584) (lf 131403384938639) (lf 131403384938639)) (lf 7986864231) (lf 3506491)) (node (node (lf 1138699) (lf 9297942734051098345516) (lf 1138699) (lf 1138699)) (node (lf 66524279136309) (lf 6051198666989325418510) (lf 66524279136309) (lf 66524279136309)) (lf 16040911023) (lf 3187075)) (node (node (lf 14429642899) (lf 8855392018564662329398) (lf 14429642899) (lf 14429642899)) (node (lf 129757137633420) (lf 747687701855387684) (lf 129757137633420) (lf 129757137633420)) (lf 7986667575) (lf 954857684640038947)) (node (node (lf 8486322021408760414342) (lf 10403037198) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1126021967398977690) (lf 3293449) (lf 98959536406544))) (node (node (node (lf 7158066364012550996100) (lf 98962489376798) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282405043) (lf 1062958374113345606) (lf 12282405043) (lf 12282405043)) (lf 66528037642341) (lf 3293515)) (node (node (lf 94567463469188) (lf 963864884700430380) (lf 94567463469188) (lf 94567463469188)) (node (lf 137450900242586) (lf 7231871352502177021966) (lf 137450900242586) (lf 137450900242586)) (lf 7986896947) (lf 10938990608)) (node (node (lf 157232243326990) (lf 1080981565830070358) (lf 157232243326990) (lf 157232243326990)) (node (lf 16309215443) (lf 107763145932836) (lf 16309215443) (lf 16309215443)) (lf 66528440393833) (lf 1116999921649516590)) (node (node (lf 11342766217) (lf 85222217941014) (lf 11342766217) (lf 11342766217)) (lf 6376054815) (lf 3277079) (lf 810742494416699408))) (node (node (node (lf 11074183301) (lf 136347495694366) (lf 11074183301) (lf 11074183301)) (node (lf 93089501971846011145191444) (lf 1130538762775740532) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 7449976939) (lf 3318163)) (node (node (lf 44531361882121) (lf 9297969756748374245422) (lf 44531361882121) (lf 44531361882121)) (node (lf 1459212463387459588) (lf 6051207677487115059220) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 68727329169461) (lf 13087014928)) (node (node (lf 55528357437477) (lf 85221278416904) (lf 55528357437477) (lf 55528357437477)) (node (lf 7986667543) (lf 11140726822) (lf 7986667543) (lf 7986667543)) (lf 2072827) (lf 963886879429279828)) (node (node (lf 15772016811) (lf 137999715794980) (lf 15772016811) (lf 15772016811)) (lf 1892547) (lf 3309861) (lf 963869282075574288))) (node (node (node (lf 11208351879) (lf 8855392010868080934952) (lf 11208351879) (lf 11208351879)) (node (lf 65424767508503) (lf 9127264264) (lf 65424767508503) (lf 65424767508503)) (lf 16980517101) (lf 3162479)) (node (node (lf 10182981059645083369476) (lf 1116988373153349678) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 15503909063) (lf 7231862349700968775702) (lf 15503909063) (lf 15503909063)) (lf 139104664330421) (lf 131952334995486)) (node (node (lf 8412526037914533249156) (lf 1130512367516958732) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1549304248956272724) (lf 16509747256) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 210014640652382) (lf 1117010363385823299)) (node (node (lf 1062944631225090188) (lf 1044926383417786406) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6778560549) (lf 3359023) (lf 1080981565829988368)))) (node (node (node (node (lf 1204357) (lf 1080958476085461022) (lf 1204357) (lf 1204357)) (node (lf 16174669997) (lf 138005219033144) (lf 16174669997) (lf 16174669997)) (lf 6912794663) (lf 3178821)) (node (node (lf 9597722763) (lf 9150395803058917769260) (lf 9597722763) (lf 9597722763)) (node (lf 11511308765289750364200) (lf 6051207674188580175886) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 62129856946257) (lf 3416479)) (node (node (lf 963870385950048390) (lf 1080963973644025910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15973531790) (lf 8707610890496253411364) (lf 15973531790) (lf 15973531790)) (lf 136905775440087) (lf 94564442988588)) (node (node (lf 22542605918217) (lf 747682760227078164) (lf 22542605918217) (lf 22542605918217)) (lf 794717) (lf 3326221) (lf 131948911771664))) (node (node (node (lf 2483101701) (lf 100062001020958) (lf 2483101701) (lf 2483101701)) (node (lf 8929043885775664726162) (lf 16845946950) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 13282160193960349040680) (lf 3244369)) (node (node (lf 17043571204103) (lf 1080958476085887020) (lf 17043571204103) (lf 17043571204103)) (node (lf 499757) (lf 9076545759876487626766) (lf 499757) (lf 499757)) (lf 16443662515) (lf 95668450738192)) (node (node (lf 1288081172555022350) (lf 9298239994716249522262) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 7852433477) (lf 108862657576996) (lf 7852433477) (lf 7852433477)) (lf 8121147449) (lf 963869282075697204)) (node (node (lf 128104447385737) (lf 1044920335768289302) (lf 128104447385737) (lf 128104447385737)) (lf 1585320401457348688) (lf 3391773) (lf 94564442800144))) (node (node (node (lf 1543577607) (lf 1135043453861691422) (lf 1543577607) (lf 1543577607)) (node (lf 99517816152213) (lf 6124958618387998687240) (lf 99517816152213) (lf 99517816152213)) (lf 1941613) (lf 3514795)) (node (node (lf 1225023080250834952) (lf 9150404811357684154414) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1876165) (lf 8560027921910960783380) (lf 1876165) (lf 1876165)) (lf 136905641320629) (lf 138546787147792)) (node (node (lf 55528894341157) (lf 1130512367248523272) (lf 55528894341157) (lf 55528894341157)) (node (lf 135804116066455) (lf 135251071254566) (lf 135804116066455) (lf 135804116066455)) (lf 1711436585663037500) (lf 116561319559252)) (node (node (lf 59926403915789) (lf 1071946881670430756) (lf 59926403915789) (lf 59926403915789)) (lf 1925283) (lf 3309863) (lf 1135006070465789968))) (node (node (node (lf 13356032135) (lf 9150548923247225389096) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 6124958620587021942796) (lf 65424633159703) (lf 65424633159703)) (lf 16980484269) (lf 3482023)) (node (node (lf 12147925125) (lf 9298276001523035996206) (lf 12147925125) (lf 12147925125)) (node (lf 15637995657) (lf 8707601875600417259542) (lf 15637995657) (lf 15637995657)) (lf 9298276040563618382004) (lf 774711505823563816)) (node (node (lf 30239321546759) (lf 1062934733606715404) (lf 30239321546759) (lf 30239321546759)) (node (lf 778333) (lf 1107994367903793222) (lf 778333) (lf 778333)) (lf 3227907) (lf 136352529055840)) (node (node (lf 61026049777679) (lf 1130534359494672422) (lf 61026049777679) (lf 61026049777679)) (lf 15638241445) (lf 3375413) (lf 136347495694352)))) (node (node (node (node (lf 1204359) (lf 819750793317302302) (lf 1204359) (lf 1204359)) (node (lf 16174653609) (lf 138001863278660) (lf 16174653609) (lf 16174653609)) (lf 15638257831) (lf 3342661)) (node (node (lf 1155085) (lf 8855256905078282829868) (lf 1155085) (lf 1155085)) (node (lf 417835) (lf 738668407972724750) (lf 417835) (lf 417835)) (lf 1657386792527921232) (lf 3539325)) (node (node (lf 1220745) (lf 9298239977124063477814) (lf 1220745) (lf 1220745)) (node (lf 184725470445649) (lf 1044925280483213348) (lf 184725470445649) (lf 184725470445649)) (lf 135805189939383) (lf 954870335063883822)) (node (node (lf 57727112241161) (lf 137998642053140) (lf 57727112241161) (lf 57727112241161)) (lf 1810645) (lf 3457297) (lf 819747494782369808))) (node (node (node (lf 4630683653) (lf 1080980466318344222) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864371) (lf 1062977065811017832) (lf 64325255864371) (lf 64325255864371)) (lf 136905372803303) (lf 3211609)) (node (node (lf 25840603750407) (lf 9298239971626505338924) (lf 25840603750407) (lf 25840603750407)) (node (lf 565315) (lf 1044913185855307790) (lf 565315) (lf 565315)) (lf 66528306159669) (lf 116553869975568)) (node (node (lf 417827) (lf 9298276037806919712880) (lf 417827) (lf 417827)) (node (lf 990909030104334484) (lf 9076843009546522525732) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121032761) (lf 1135006070465912884)) (node (node (lf 3020251147) (lf 1130538756467507222) (lf 3020251147) (lf 3020251147)) (lf 106994141370981130044981282) (lf 3522845) (lf 810743593928343568))) (node (node (node (lf 2617368583) (lf 7895990182247599030312) (lf 2617368583) (lf 2617368583)) (node (lf 99517749035156) (lf 6124994647185017716744) (lf 99517749035156) (lf 99517749035156)) (lf 68727060930605) (lf 3309923)) (node (node (lf 12013723795) (lf 8855392014166615818286) (lf 12013723795) (lf 12013723795)) (node (lf 1468220762288046086) (lf 90169885884436) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 139104933028069) (lf 94568939094046)) (node (node (lf 99517413531813) (lf 1062934733338279944) (lf 99517413531813) (lf 99517413531813)) (node (lf 1108003719927611542) (lf 127550328799288) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 139105000128748) (lf 1117009263874179139)) (node (node (lf 11068532865973856059404) (lf 91269867438118) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 1876069) (lf 3244331) (lf 1080963973643681808))) (node (node (node (lf 1188959098322862084) (lf 9298239969427482083368) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 135801968418983) (lf 81373255860236) (lf 135801968418983) (lf 135801968418983)) (lf 7584211047) (lf 3178869)) (node (node (lf 954862087049461892) (lf 963869282746941492) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15570878600) (lf 7305658333195195957270) (lf 15570878600) (lf 15570878600)) (lf 2023543) (lf 92365419511843)) (node (node (lf 88859811120682653817520134) (lf 747682759824424974) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810643) (lf 1108016358136594512) (lf 1810643) (lf 1810643)) (lf 3318163) (lf 1117024662070427760)) (node (node (lf 1360147563759845390) (lf 16845684774) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 16443547845) (lf 3178809) (lf 1135043453861691408))))))
set_option maxRecDepth 524288 in
private def p19538 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdec31d868d0c910b8620582e0945328a40414c038bb20efc30986609803121c1de851083230ea40c8457f833609b42bf80868ce31a1433846078d46181c1504bff81b22ff619c803f01dd2fee19d837097f312cc2904bf78b22184c31582de961309ac5eb464382862c221a2c51b05110d0e1a1837f068916ce06c833902160dc42d986130c852fd620d844c85c70d341714bf3807e0ce406c82d30216185c2d4c68f0b512fc61a785108d2309ac0bf463f83e2121a043c13b010d186630c83390d2218fc1ba4463889e118a5f7c0d902152fb61038a0897d70f3c1e8802e97d30b0413b835317ae2f465e8862897cf0ecc1c74be58362129c2264ac384fe0aba0c7c143031d1a0e347868283cb012404c81e5015d105609d8059010f10545614085810a00040434be38b6e170a5f0c1cf055d28a6514861897bf00e41b04bd78276105c0bf44138582104c1a582e297ab0824504466b8cd617625e8c64f0bad2f0e210867517270f4c2484b7f87c210e25bec43905c30b845bdc6030cc50d8615f83ed066e0b4a16fc2c105bd0d7e1af838506c12dde194835c96eb12cc1ff83dc96e70ce41694b6380ae042c002808296c300e404145af84ee16ba335c6130cd610d21a9c41306a60b8a5afcb0100b619a4041858f8c9e163a27bc4f3046613da2d7c13b0b5d2d6e09d826d033a05fc4f5843a8b331a142cc4b4d87b60f34103806f031916be206806302fd058633985ae81fb058407e826496730ea4598c56b161b2e2c0994b0b87660b9c1ac4b0980ee2f0a27ec141009605a227bc4fd078a13da582c69b0bd719dc2f54b01881610e2579c40302e12b9e04b80ae95cb0f041e1c3c309212b265c981fc8a53025c06345258a4a0f34294468b85421a2c3494ac78d5a184615086150c2117f634685fc958b05140e4802e958709b40bf4abd80420f72552c41705c30b041704a9b8582019c17146818ce61a0254ac22f055d28ae0a1842507b928a6348858c93d72e5433146338c0618ca310c6210d1e162a25cc3dd0aa212e41c7498988321132345c6a30c0d160e2c1868a85a30afc16846038d1e18822e8c3830611056609c8158896b154425a45cd857e0f9416844b5896a0e3a2d3c3e5087115fe14b85d10d1e17fa04dc09b018d15ee27785608aeb0e7c16a83088ae713ac26c83dc8ac70cec09442998746158a13ec0110aea15ca0c8c3b70ada01ee350865080a70f9c0ac4007819e015c02d80071612001c4f580cf00f6015c02c805500a62a6c5808bd1028610ac504818d161606b45798b050a7e06441888b0c841b15fc2d341919616101c1f38b050872199c2bd86030531001e067807b00b2016c02a8053000e00044c48ac3169a081c0a1820d018e28240128b7304fa2dd42128191031a0a040d68b5b16ee2cc4204853507ce10e433285750b9a056c123811915c909f60298a2b145211ec18983b3022e09f41574a098286107c0d8818c841b026c10680c6931326240678059169d273e1cf830c8a9313a42a4499f845e0a124c4cac704fa0a042158143019e01ec02a8053000e000408c899f157a2b2454a8537131206340d881ad158a2824552498980aa26244c3827d1779267e215814300a6001c00082070622063406381b1035a049404d89cf133e2dfc59c8ae716c22dec504c40917ad273e4e78b5f0a662d8a4e7c53f0a6e2df24cfc99f14120aba4cfc2af133e273c5ea8a38958f10ac0a180cf00f601540298bc9158e063a5eec6730c0527ae067805700b627ac584826700ae016402a805316022f445e449eb84ce033c03d805900b6015402989eb15862d34103814303220624212841f035a04645ba8b7316622d6c5ea8ae497b30ca41c74bd5848e001c00084070a7e0f9c5ea49eb84ce033c02c805500a627ac5e48ab1018e0094173811693d72f6413380cf00b2015402989eb156227b410182e7022e037c1574bdb873e0e3a5ecc26700a6050c215818f019e01ec02a8ac7800e000408c8207152a2af410481b1035a2b1c5628aa50a7e101c5eb45a38d22168a337c68f0cdd2f5e1f3824717ab10e40ad866517a71a442e6409d824a02725dec201055d190633986408b832ef42e04bd19536081c5804bcf873a0e5c45d40f981f217022c4c5c10b1219441db4bcd8852063a07cc6a30ca103ce07980f9005d2f2e1cf833e977f2efc1db4bc9828610ac0c845958d0a16521f5c3e507d6127a2d2c6730b4919b6342866c88e32f2449d847111752f262378477116d2ede5db85a2978f153c2b14bc58d2218625e1c42b031d2f062db86528bcf1a5c2f34bbf8d2a194a5dec6a30d2518f632b863c8c3b187432785ce97770dc45dcc619176f1a4431f4bb58bf21a342dc4bb3801200041f282d108722ec630c86910cc92ebe26382b50ab12eb62298478975717e4346869897530f042914ba78b0e1a7233ac4210a4516162c2867497370adc5cd4ba58d421a4a5cfc2b3173d0a2e14582a304212e8e0a28147055d2e862a784770ac92e7e1ce84c70ab116de34b85b6973b039425e834097370e7422f855a97330e740944b97873a15625cac68f0ba12e4e2b68b918d5217ce33b85f28bdf1a8c2f740db81b600ba5c7c32906811a5634b8694971b1a8c2e04b8b8d56172632b85c88d431a8c35045878b0e16f2069c0a70256034c2db86970b39) (ReplayFast.packedGroup 6 0x126408e811f15de2b5402e834b15862cb21a5c34f17de16b42d886710d1230021a4c52d0d0a2fe4591432187ca19943318bc50b521734166800506ca042a18fcc15176210ca167c41907e212842264095955602541a582f705f20b3c5898b1100c20474575834d05be188c31385a302c2047c5878ad117fe0a3c5f742cf86960254046805f069212ec31186250c4e2f1431b81610c820be417b8b3b023a047c314832106da124c18f836b15be00fc167436d8a5a2cec330852506da0cdc19c8ad315b614dc1f98bf515b914961b5831d0a4a248a190cb3b0a4e0c82330c34d16b62b3c20d8afb0899149e1b4836b0fc6149633b867d067d0dce1f989888697025408e811f0696149c25d862702c2017c342852515ea0dcc58f452580be14b429f8aed15a60d3406c810b04ce14921a5c34b162918ce599853f1639149e342852d0a4e2ccc58f84270a7b14f45fc8b3c8a4f1a14296853f0a722c74591842717f10d2e29f8b0e812b025417b82f906962a745518aa1183a105c08e8a97069a0b943138641023e0dc419c8a8e864312ec31983208697025417c82f706962c4c5888061023a2bac1a682df0c4e190408f837106722b421a5c0950696198408e811f0976189c3208623178a149c1a6837106722b7a293c527159d198625d862702c2017c17c8629823a047c5f98aef15aa0d345f74527807e0ce4167441387e6106c2a1844c869702541a4c2f7166d025604a8349153a2a9c5518bd1183a047454b834d05ca18ac2ec8691153d046e209834b02350d2658c809506922c7c59984bb0c4e058402f811d023e2bd41b9cad7069a2dd21a4c09505f604745e88b3b0692032c593819d06e6198c293868d04d618a4541452795ee2a021b9c05f172a180c34884bb15e10d260468095023e047402f8373033a2c74569834915da12ec1a6862702c2190418b8bef06e2099c19d866116450dce17d87a30f4a0d9416a87a08237189c3208372812b2c6417a8095154e2a8454f840d033a169c6078663151e2e5408d8a97076b018c348409596822cec29382f51636047402f813b033a047c04a434995da2c941448277069e1f6a04acaed057e2b4c06c803f182a0ce430b861b0ae21694320809501222ffc1ba837105660e5c09583b50692303631785b48c33186460a4b1b9652067458d4bf395de09ac58d4b2f87ca304a293c2f5023a017c5a0840d165e198c5ca811f081a149c3488aef181e2b3a597c43907ca2cba59ac60309752bde29f8af696130f8424d84368c530c1402f817f18160f842eb8b350c5212ea293cb1f081a2c6c5698b09182a303c21386170a5a14e45ca8b23181612cc133852697732ee41664be981ea038a5f2c3e30a7610e201ec03d0b992cfe1a78b3e939b27340604bd1881a105c5994b7584d62fba57dc3f507e62bbc57d803f06c12d6e1a58afc95ef0c145bf8af68d1b09ac3464b0996362b4c58f8685181d2bce20d854317f127362cc8576887b06bc035867a88770d3c5f943b9887a0ee421d46a3812209f2342c685164a14cc58f465f8a6a197a1c7c9cb139a0e3a34bcbb10d1f0f9421b468d89762f4457946878a9a12cc2a546858a6e14fc59f467d870a0c5233dc2090cf310940c6467786fa0c52339c5a50021158e1cb85628cc31084608465f881a2d6a069c2b701a519762068c0c8aff01642bf465787e22f92327c2c716e918b60338be886a70b041a9461580ce2c22029c13900a515ee2a7857a82bb04e40ae415b8272056a166c2bf05990b3e15f82ce830304ec0c0417d827605f20bdc13b02f50b9616082e48b9718542e545bf8c2a16fa2d0c6150b41184e32b862c8af3184c2bc45818c2616022cbc6130b2d164630985908c17193c305457d8c9e15f2314c64f0c5116c632785b08bbb19dc2ee459f8cee167a326c68d0c9917e634685f88bb71a342ed464b8d2e192a307c6970c1d178634b85e08c5f1a8c31745fb8d4617ea32dc6730d0d177e34285de8c6f1a1431b460d8d1e18322b8c68f0ae112c633e84b08c9b19ec258464b8cf212c21dfc661077d191e32f83be8c8b19741df46318cb60efa1bdc64d06f518be322837a8c5b192c1bd460f8c8e0dea181c6310605183631683028c1718bc18142a18c1e0a82304c60b0541178e30682a08bc3182415041c78bc2071a2efc5df038d15e62f181c6802315e400845778aee00422b8c571002115f62be80108b0316040084bd787a611e2579c06717ad2a960a08af28977019c55242998a9e0a62071c12301c507462a884ba828b05140e8418d828606320c5c143031505c60a0817082df05040b7416b828205aa0b6c14102d906260a1818888ab154c22a45618a9e15822afc54f0abd08de0a3823682d305040b445658a9e15925cbc2bb172d0a06039828097db01bc5f64bc980ee2f225d0c3a31741307603080671539306e1518284983300bc1e7818c979b0ca41ac417f881a04ec5e6817e84b7096c1574c1787660c6260ac03f16e5304e2048bcd0b5d16f62de82a10cae183a2ecc6130bb11a460ce869093d727ac21b4c11896614aa607c03f0b4e2ec45b94c0d833a14d40438bcd93d610e2140c14305022f325b9c2bf07ca2dca171c2c105c50b4e15f82d2981704ec0bf4691827610343484c0981920202603c3e30a722c02602c03501051926061802e8c77)) (q (ReplayFast.packedGroup 6 0x6744e14043938a06644ef403f8086011402380310326057401f89af1336004c21e8a11080e011c500803116e6185c30182e30426281201fc013008a01e40c981a31352264c4a983e50a7e00fc1a6821313950576152825f136e268450589d112e603641238a2107de26841c1838d067e2ff419c820d0f9a173c053815c842f064c0918383054a0e3409282171342282c040825f13a2065412389ef028601ac5d5802f14420cfc19c8734842f064c09181250102085c0d1819913be050c0358bab177600ba10bc12307120e0c1c681251352264c4e2819d1386050c0358bab005e0cfc4e382c916ea0ce45d8838e842710f41c4842b040e0c62040c04500ef07a457b405380a628ea038c0a70e1901561c48bed17aa0c6a029c38900e20c5410b82f517d625dc10b804d058e01c44c5852713aa257c01b80cd00aa1494109807713e6020402982f3147d01de0918125028601dc017452580e2149210bc383060d084e0c980710a4e27541c4819713e601dc33d831880e30e0c1098071060d084e29389d5042601a44af806f13e6065c517821300d2257c29389d5006e01b416989ba84270e2409280c704160c4a038cbeb12ee01341638bf50a4e2754091812500e2031c017820b040e085c1098a4713e60bcc51f819909321c1a5fac383024a02bc02683068a4f2fac4bb804b024a149a4b8c20700de19ec4b84bf3832e02025f7c95906292fae1c1809f06192f461d881349783049403480c6930f0f840cf843692e30e244ac831292d30e7415d855a92b301dc2154943928625064a080c9019625624a0c941019a25c24a1c94312d2033c4c346738ce603ba515c453054a0fc41678a2b0a2a0a1a169c34d05a52eee164838907060e3408f811d067e266c1ad89af1402281419c8bb1869a1d4a5d5c123024a0b1c023802e95030ec45404b1f809e2c7a363c6c706ca1b0a003c033000d0b6e16d833e9727066c0414b8f824604945f5495392a60144023894892a7254c02289c68af70e842bd4b7d86d61fea232c46508da0f725bac2cb05920d6a5adc2d5060d2d161d483970c1d2cfe194833e963f097458f4b3d89b613b41ee4b33879a0f0427c4659872e2c8a2d0c39716460a765e083b683c3168432c41dd83c20a740ee4b2d8d422e3457e813508f602c418d4b2b87660c6a594c32907660b9c592cb0b06b613fc0808b3896470adc053812a89ef13dc12f4b1f880205c258ec29f04a92c6e237830695db13fc1424699898e0ae422f85570d321a6c2fc85eb15d92c56214818a9627052c1498431163d2c460378188961f06f40ba81fa95ff120457ec3b10ad92bee11d860695f317e41284af787fa05b2541c0e515052bd61e68b9295e314141148ac70ad517d6271826083fb17d40fe416b87fa05aa2fac5c90be92bbe0ba81f895db052c0ed8aeb853e094256ec4810ad12b6e1d489d295b306f40ef4ad789c615820c2c18505052b562be8646952f0eb454b4ad3897a2e5a568c69f14bd2b3e15a84cf0ab12aae240856c954f08bc1314aa389fe04041444aa18762274a1a0c0fb0681299e15a8a670ab11096212818a945314142b58a290a812a5e281856a951f0ca41ad4a83897a098a2f1c22902ea178c2f981fa950315ac5c58134896b12d427c45798af20efa533cbab04a529863528695175d297e2628b969453160c35349d98c261aaa4ebc50f0ad5274e282856a8c7b18f435549c9880205aa0b4c04f02d1265608084ff050d18861fb816a80c71884031806700ca297a031c62114ce018c530462180ae016402d8afe85a7016420b80830c420b9201fc339007e2eec169469787ee1636022816c81b701b406d4007800e020a21dc5f30bc50d8601c8a2906c1083e037820e82b7103429f85a680a70f9c01b840d00aa16342c58bd3172a014c0ad843b181608a415881f30c0e17940ef4691809605b211bc4b7046d1a2601980551811001e00380848d0b07dc21d468381f6098a33ccb350b15164e0e980aa885710ac0c645718ae2164c0554671880205ba29cc5390cc9198611782868c6703ec5c740e3821e038a314c3f702d918761948be68b670fbc0ac861d05a516c6201816e8b472b1c2b445958b2a15da29ec40302d914e65e9815a8a4f079c05744878cca2f14168443b881a067c0be44338fe21fdc1b287e886970c241be8312841f083c33c403d8d2e00f2171c06505c506be26983dc812b2aac0d7809500d62f540d782f7062d0afe2f585e2835f0afc16e809500d606bc33d8316869308bc12f43218852063218fc1cf07b90afe15f852d012a18cc342842b063e14f458f431f8a7e14e41a442bf812a01ac0d7867b023a0c5c04a806b035e047c17a842b0c8606341338201057e274c4e88af515ae2ca402e85b315862cfa15fc09500d610ac0d78643031a08040f88b3b023e19ec1a583e5057e017457c8acf080e126418f42bf84ce01ac0d7811f0cf62cec15f83e504ce01ac0d7811f0cf62cec1908527080e12642198665178a30544c9899515850c861f28b4515fa2b7420384990c320c8421942bf87ca0afc2438af908762b62243c40907ca126421986650cc62f143378683182a121c56783bd17e1149e4eb89d9158514961c4831486db102c1f28b7c86970254035842b05ea2cec4e489c7035e19ec321818d1656099c0f88201080e) (ReplayFast.packedGroup 6 0x9bc5ab836f023e31c4637436f93fa27fc296823915c231b406c81e703c62a1c157803b04b22d5419d80ef176e0dba55cc101023a2ae463e8825076204cc2e185c90d2a1aac5698b4f98261a5a55cca6b18de079c4bfca87019e2d3a029c05318f631e463e8b03169627f41378b5712fe31bc63a8257024125fe4fe89ff023e31b40f182af04660964295841b0a99014e08e8052819326044bf82ae80a731ec63e8a6b13fe31bc4fe81e703c62a1c15780c90462014c55c4c81843a31fe1108c7698fb05d463c4c7b91aa239441283af875e1d040848b0c98f3245c630883698ef218443c8c61100931d663a82af03c609846378af3033a066c5384c7592ce066c4ff47698ed20eb46344c738e0a1c044ad4c7183c6168e12b82ae83e709b40f985a298df2d2c53581a1163106ae21681aa97232e442b74c6d96962c6413281a30a862d42635cbfd12b531a62b587450d49319e27f856e83ff02ec5f5848103fe171a632c851042a088463188f097ab0abc5ea80f71589318e630893a986b30d45374c6189022fac5c58afc98bf0cec2ac4337866e2d6262ec3ad1555314e2128c5298b7071424181fa98b319f41ad4c57844e097a62acb1517920624039835e98a72f245888316988f2fac42845d981ca311a0bdc5d902f5307e60f891a98a306b410841fd890207f2621c81517d622222fdc8ef17d6213a13cc5fb0d421a5c6218278989f13fc34b4c4d902a1c1c41e4c4b811a0482624c5b70251311e04f8126988b2f8c5f54add8a0a2b72621c82502ea2012620c4470a9930fe2748342987b13a407d826498771c1c4944c398b6a1c1a61bc079024130d64e18b4a9867138c5d04c3187461582617c0e501f604a41cd892893c722bc1d789e2985b073c22a4c2b85ce0bf2614cac116222d2a613c457053130960a482609847039407d8129024e0e6c05388a6984322dc383892488df11bc14c4c1f90fa05d44784c1d90c202ec4024c1389fe151a608c81512e62132607c973122d2fe65fc889c85db0bb41af4c09862e190c10849958d2e26540994c0186fa0c32505ca0b11d92ffe2a981cb055d2ff60b384e704c1279e5c685ef13ce181a5fcc8b9154220525facbb117d70ec44e54bd988be06f40ed41ff8be607fa515ca2b11d92f56157825f02ca2b125dfc4e7088615325ddc987115d2ec64c388149757261c4444b93930e22725bac09f139d19261138606818b03143244b7384be12f40728b3f873a0aec5758128934302ec4d04aeb974e2e5a567c5eb0b752af616a8b3e954b27ac1ee81bd0e512a0e3a285c2948f01cc0c64a3f89e6098a51dc53d04bd0d0e132853d068528be22a83dc945702ec4264a21930e22da508c44b0c51282e4b98888940b08bc3a24a01927225cc45c49e3913a22bc4f1881485530a8c154831e83a308cc0e849f3846627be1308263009e05b24f5c7150e320f724f3c1f904e204ba297c2b9073a14bc4c349e3821204ca4efc38317ea0c3218fcba3063e0aba4ebc04b0c51275611982ae93a30b1c16482fa939702ec09a49c791de02ec42749c5855e2e8c0e583dc938701ac0c449bb873e2d6a4dbc32b067926be25e897693572e5c07284bd068526a604f85ce93430ebc09a499b82120ebc099499785aa262e07d8342930f0e74591497785aa0d0a4b9cb9b073a2e9c591497187ba256c0c3828492bf03945cc495b8a2a14641ee49538912122c1ee494f85ce0d7a4a5c051015d1a66206898687c701645c9438f87c60e3a342c2930d31056e0ce815a8b6701643424041808216ca0e3c13d038d177e09e85de86070b0c181460b8586182a306c2c30c191a5e1d8856a8b9f0aec2e7465787322b3a1a9c41f0cad019603283528a7b014429e41b7836e1a5a4a4c05115491d3e57581d88e8b0aec1ce85b70d2a04a45418b968e830eb44eb47358a2a1464232470787362c8a33dc3b1171a1a84099826f0ad519ce048803b0ce5174603d856a86830df41c284e90681173e1ce812a8b9b04ac297c5bf0d3e156a293c397076d149623b8298887b162409a442b84d207e2203c39f17b10fbe1cf861c871f10242978438867319945e285cc85eb27ac0be421784d605fa109c4e10ac1014e0368116808f014c024804683db008c55e40818942124203bcbbf0ab5010e0258042807f014c04081ed00ee00fc1064077832601dc0f5804b0ba107b60c9838912e20c6420f867b0412008c0398a2b031507ae02880768103014c01f81eb00ab020402a81ec8103253c040895a83d700fc0c9807702ba064c009867b03d505760ae895b129606744a7420d841a25244a58195129d011e092804683d70e244b8831882bb05740f5420d841a06840cd89c2841b277c0cb89c483db282c0d289c480ab069c02a41eb9416067c4ef415d834e066c4f740818346069c4a4405592b606844e8404783d602ba021c3fd03da05b201fc11d023e00fc045804705f20bdc021806b00a9010e1c4838d06b6064c152828302ba010c135819501020d34044820c81030e241c1838d01020e3a106c123024a1d043a2802e80870e341c1833f024604944cb89e70086278a0aec1931356065404089a8808f266c4d7812307120e0c1c6812505f20bdc19f8a0106b62814021c339069a1d4c3a78089005d00fe10b8045007e010c50589d1032a27ba021c0430346))) (q (q (ReplayFast.packedGroup 6 0x1a4c56943e798862e2c5fc429584562faa13dcacf03b108ae2e185c70bc217cc21541f380a622ec5418c42829b303c44e413991e222244768bab073a0aec22f810d8b7e1da201ec053007a089204ccc1110a101be4788aeb175500f601e8099045e097c0378119045e28ac52d8286817321f442c8805016b31144c3406f80de026401e822f04be08bc08c8a2b050e050c4ac8429062e1224327810c813300f4029809901622c440bc8c79016a05d405c811f18dd0436251830a817300f412f8233044e014c04c80b102f22c4409c80b918f202c405a817518dd02e6058817918f202d40ba81f300f204740688145021a02e403582e70cea0d7a0a2c0a7117502e65f580b90b86143c2db8bba827300f404c8053016205e463c80b502ea2c442238c6d0a950436053881481732fac2e185c50b6e17f45dd810904f50266037803d00a602640bc8c79016a02e40c5841f1386043205cc17507ce2ab454e8a7714ae0a440d1811d15662a64253826f156a2adc0eb85431171026602980b90176214440a8bb10456026205cc05311e223544128bab076216d404c86a109d2274c4e340b590fa216440282b9037a279c4c3409980a6307404c8c6b18f202ec05c80b5027102663928729104a02cc0a6406f80a600f4037822f04be03dc057801d023228ac190828680df00f40a28053013e05e463c81f301a2026400a801b0026006407b80c70312097c1f382a304660a540374099813e014c0bc8c7903e6034457380af003a009c014809903120f9c03784d705290f9e0ba8aad03422a7214ac07900a608e429684e709d20a5401b860118e22afc55681a5081a0f9c29c84388c03129c21f84a5145d0a56274852d00f2014c11c8a9f153a31c42bf8543155107ce2cd8b8d188e16742db859b171a2fd20a2c053016207cc057801b003203dc12f8227028a02ec428881517620aec0de85bc83e702c402980270052023c0f980bb10a220540a68bb104570aec0de85b50c0e03ec62b41f38052009c0a2417991e220945d5815d97c62f420a6c053183a05146358c79017602e409cc13902ea214440a86ed189a0aec0de814d029e16d430385ef045608b462d81fb0b0212141df414580a623c446a882517560ec42da8b8d0d4204cc550810911de239427384d712a6305a01ec03d0802014c0b680150026031c12e80450096096429e814914f231ac0bc815d031a0f341e584f3028a07cc157838d07060cfa0f9c38b07020cfa0aec05314560a1408a84b30a422bcc1e5814503e6057414a8983055d0a560ae8a5913020aba0bcc179031a282428c854a82f314b41338239050a150c0bc8abf1526186455d4179852a18045e2817914ea2964053885894b306740cd8a5894eb2a445578c15156505e653a8a7d182a29ea01ec40100a605b400a8013018e0114025853d0292062401e806f02f229e61858457190105e66358c7902ea2ac201ec053080205b4022804b002a004c063853d029213a40c4822509260c2c22b84a7190231ac63c8ab118e205e40ba8abf14f200f455d4c8191e222245d58c7d814e16ec2f581dc98f3246c5c98c45106d31d65c68bea98e331c443e8859100a21b415d8707037a279e4f385b498e305d455981a714ad31ae05d88511762205415d8c698b76029c0de85eb03b12ac653b8ab1019e295a037c867100a30740374c6589762d72609c4290a89014e292805292bf190c18d4541867615020c2c14912bd0446088818497fb2ffc2484bd5883e1132134c26910c12cc61d8822f050a28ac27f810116612ede23d8afc971f0aec5cc4b0d85d20c5a0e8c32f0a26135c0e845778bbe15da581c06f10092b861d88ab9961a2bf2029c21500a528ae11782828b9b0aec1ce85cc92832bac2e747698d3e15721bec37d063509a6630887883e713fc60e8a811009059e13481f282cb0b9c18a406f90f61414540406b85ce01561d9831280a70874110805302861da41178c7f02ca0a1c214818d004601bc035822f00aa2504226816707e609824a0c055045e25042a18bff04c2079c4a14055845e01545ff8941157204341578a2b138e078c2188a7116ce06845a04941845e31aa02ac05503ce25040864165843a014c3b48c7f045e01cc504818d023a0592568ca1b148a068c4ee41658232097c0b281e3171e0abc55cca1b148a069c4b34a5b885201bc0c64769843a014c4ac82210316109458a89c31622107c63b812f825e2cac63d412f821a31e451580bb16561204422850f1711043652d8acb034e2b02029cc6500a604bc3b4810c92b711ec18b410d845e0a0c1428111021a045408e811904c6097c25981650a420f3c5c78bd518ea286a3b4c22f050a146c5fe84ff0506047408c826304be150c0a0815d17fe1da44ad412f80a608bc1418101043a319460e8805150604ba49cc1751695014e64080530442319449c817692bf039412f4939927223b447788250a0a0ec4148843118d22dbc5b382330836148a49ccc7d16960a4449c8c61109d0dbe15d8b990b7e2b420bbcc7911a9014e110821d18ca3204029834704722ae457087230e4e235441282bb02ee2c0c5a5826f0cf62d5c2da895f06dd05de15d817716aa09dc135827102062a0413c85b50d26173c5cb8b99067619ca5aac3b1160e04cc13685c90d561a5a570cc7918fa2c0c4ff8b4b13fa) (ReplayFast.packedGroup 6 0x107e04f830a83ff2c540c5841f079a0f042a584f48193085406440df976a094a064c221019231dc0dd8221097a00f4023817701be05d40ff882f109a0ad424085e283ff02ec13c81f9056a08a421d40df91920ad4114868b172d032611081ff0b3607bc63b8457007e00f402381770192062406f817508e202ec13c828d13c22ab415780c7004a08da13cc03d18c2240a06fc4bd119220944f5828d04522e5c1578b4b0d2608dc06f8b5504ee09e2064c177007a007c11b82af13d603240ba8069162231ba4f5c8c9051a286a4e1c4e507b9166e04f84bd1282011a064c177007a007c11b80c91792270c58a818b025f109420f812e83ff00f40f38671008a005400b80130312031c11b8c77007a05dc0ff80c982ea11c405d80c888e320bc1468b4a83ff23241468a1b12860aba086c09f02070e7415d810d0b9d011e4788c1f10a207fc49d403d807a086402340538052006c057404780a600f40818047045e27ac52c84db09da119c23880a70b3511c601e810300a608bc2a78471153225f452a8bbd16622a1c402819b151129ae1d8813293d70a64081459b902a27ac0c38b3088e308bc34880f7023202bc1418287024a073456141e589de0e842b2411b81622c32023c10314d60e8c2b084bd053215540298471014e040c535859b0532011c544803d00862d9459380cd1582046c541404780a6040c2aa8a6b0b360e8c2b084bd053211c42bd804703ca069c0cd8a8b06a62a1a0f2c867100a21b433d8c38808f29ac02981030b360e8c2b0829909b6115c239803d0a9e010c02381470546079403c80b1040e2a0c2cec19b18dd166e53581030aaa014c1d182990ac212f423880a700a6040c14c83a30ac2136c239803d0af6166c058859d157e051c151830918120b1c54f4abf94aa2a6608f89ee8b3b014c081857b0b3602c414c83a30ac2136c22b8473007a153c0238147054607960f28c0900362a7a2cdc0d10b3616745c685b717a231320f2cae7015e30240148a9e808f1a440f28047055d11c62388815113a216445c83b108620a445144a6b8206292e2718c3094430e7c18749ef955e011412f49e392e621e24afc07304211de64af8210836f24bc0a6c973115d040e0a6885100a6053445d82b7007a0864081877d0ef208bc5988995040e16d4617825f14ee2abc02281b70096250a4eac45f14950dbe0ce8a6a836f08bc5548187040227541ee414d807a086410d810300a602640a68053140208bc1b78995157d05361178053029a12f411789950d262e5a0a6c9ef04c20fdc2a6411b832e081c5a54103823600f410d8219029a040c48d887d127a21441488505150203345b2414d80a62a640298099029a303c0298973036d253e27f894e836f0ec451085b5171a2f4409980b102020424569892e829b014c40a89e31139046e08d803d0432086c0298103123621f449e885112760a4421883b114de28a45b3811f097a06dc132410380a608e40a68099140214141d88aa115021a9435586a1016e16dc34a85c90266040c55f87170e260aec5cc85cf14be19ca08dc03d0432014c08d8a999176246c4288a99076216d45c68bd1026602c4080810912662b4e1738aba823700f410d821900a6053404c852d13c62afc5c686a10cf62f4434b8a6f016e13fc08d854b05ee2d7255fc5b5130d278e2968053179e2afc5c686a10cf6278c5e8869705ce02dc08d8b5c957f0aec02985b50d26173c6118ad30ab6027c13284570a7a0c2a55dc3b318b12ade1948ab585aa2f2a559c3f908f12ac621f8c12955f097c53b816c92e30ff423c44e78a1e15ba26bc22f09ce135c4b84aa98aa62f8254fc48d091e0f7254ec329073e0b5419e43cb879611e254cc2b700a61da46178c3e88571a8457e436f845e20541b789950856098a13ac3b10d2e09d40994a939412156a4eac55113a92a4642c84a310f92a0e581886689e712cc5d484f294fb04040b9828294f70ff4130469194ee1a4412f4a79897a30924cac3b1171a1a844ca4a7784be10041314a75960a15720fec0bb03fa2faa52cc26107fa27ba0f9c6a10d2d00f60f9803d1861295e56781de945f05cc1424a0b87fa2eb2504c457139d279e05389d3837a07624c1c4ff0ad118061f788a686df039407d836f114d07ce02981f30c0209ee50588f083e7260c4e9803d03e606f413d822707cf06f415b86070bc216d42e18987188d09ee05382b700a60984131814904f6308a0f9c05303e608bc1f349d3807a31024c1c03d00a623c45d585b50b7e1a8434f898311de297c46e80fb04c608bc46a8aa11049260e4788053175616d45c6803d104a05e41d880b10266260c11788d50212239460b84a50a99260e130826301ee15342248628925314a40098ae68ed3261c61d45ef873e0c1a01ec03d0ed224a40de84ef09c6014c23789d3045e260c626884d0b6a120435085ef03f615a40b98aec93a7260c4278c4d109a20dc2da86a115b9260e63a85b518c23082494c76909de138c46e87070b6a1a845c688ef104a0ec409981010d2e13fc282866111a91da60298539902a22242378538827310a4291403d897a014c01e86010271193e15b85b50bca1c1c5918ad912520e4422b8b5a8c3312f4251460180a617f42e2c5c5016a02622fecc6310a1171640a853998c222da251caeb130d00f6111803c8857)) (q (ReplayFast.packedGroup 6 0xadc5f5884d090207ec0b9829516460ddc55542958b6a181c1138229106e260c142427b814e09ea11ec0a7056e049c0dbc247047a06da134c2b104d109ee15b85b70bce1784093824103b1051613d8851028a02e445d8295043223c214ac0bb08e2193a13dc0b90446171410c827a83170aec0c542698b6a16ec30385eb04d109e6142817303f509a614f823b03b106ae07380eb0b01057623d8c6681af184434f85568173011c43e80d710b202e410d89e2817302e443040d7900a085411082688133061c1ee404b80960fdc0b7406f813e15d2023c45100de011c04c8851042a00f448388bb0296051449d82b307620a54149893d01ae07742f285e90bda2e3435089950bb6161c5e881330d2e2bf415181270162040427f847b042203940b9854b186e06aa06bc03d120e22ec0a58295052624f413c80d70d2e13fc0ae43458402306a13cc457092e2bf435285b716461da41c88b5a82bb151c4e48b3a81af0ec401e890705661a9435486ab0b6e167c2e4812701ae04cc0728101186d0266228806f042a011c04c81f104f210ac0ae839d03e200f445b88930e2e1c4c1a28bd10b9e10ec2e1809f114e1a541cf83a4885700f421580a7052a052c0ff442b816600f445b88930e2e1c4c2bc85cf01962d9213cc42b08e209e2215c39d0856261c2da85bf0d421a7c0ff84a30d2e2ebc25e84ff0a8e2802215c0b3016e0aec01e88b711261c5c3898279085615e44ca847d1732089c07380eb0aee181a0aec15d130d11c65c68bd0885710ac13c4451843601ba1b9c893052622e213cc2bb007a16d4349898717322e5c1258892812712045b5406f80de15a4023806f04f208940e9809308a21a2c2388c61109e1204263843116d62db41b98b6688e31a2c1ce823f08e2173c21d809f18c2211441e8c5d073e1a9434a83a48d170e7415a884d17d6170c2db86950b9e10ec04f8a93124911461ce87230e4e20944768a1b14320d142e7843b013e237422883ef11de23942fecb9f174a2a5a228c39f076208fc47283a50d262e343508133069e15aa1d2c2b50ab6115c18643458b6a15e45c680b317a1024e023806f04f208940e98093056a0e942388450847f146c08a834512b20d7a049c2b50e461c9c41288ed01260ec405280a1047e15e61ce82b50b6a16fc35089950d3e2bf4113855b0ab211fc23e860708ba130c2bc45698bfa23c2238c5b5171a2fac345884c874b0aec42684810d162e6421d824b107a2e5c34986a1155631742b483a5108a13fc238468b890216d42df86a10d3e2aac62e85690cae0e9442284ff107a11c608a8b7688a32e641258b9707cf31d4349423f9732039c11e824b172e1a4c5c686a10c0e04d457e80b708fa15da049c3b10e4e1c8c15d839d0b9e25042da85bf0986133411f8b8d0d421a7c30381350d2e2bf42ad84510126177c207863084ab125c2ad406f807a0884037890711e222ec159814b0d1617942f68b8d0b0e2c8c1bb885118d604d2037c22100dd05e627f854a80df01bc023417788ae0c2a037c47105760e740bb806f02f222e462185c1175d05de23882bb02ee05e415d87150e32245c2e7843b013e229c1cf830d0e6a129c2a5417987ce261a0bbc471057600f45d58179104a22240bb85b50b7616e41d880b10296029c22b8b8d0d4217ac2fc813303b204040dd829f13be24e415389c704aa12f45a749c781ca03b446e839f07de048418684fd012924e61578283070e2fba037c8ef098e01ba48bc5b50b762e342f58c430d17052c4f34601822a0ecc5bb45e397322c9c2d8c24d172d1396272854c88770acc1cd80ed025109e601e88c904f220ba15fc39d14c22a82023c04710fa0afc10d821513c6216215fc04718fe10ea064c0e512ed011e023803d042a0324483891b11760514146814b052b2a2427e8b268193011c10a821b01920a540ff82b5007a02645b684c71402151c2a684ff0c421a5c59386a5073a093462441ff807a07fa14ac295007a23e448b889d1726117c0a58c7c852b00f414681ff912625cc4814177807a05dc46441a5834a2d9a097c0510b61011e01e812f120e23c448d82290566011c11088bb028a052c0de81b7857e0762097c03d025e06dc47c889d11aa2e4c15a83e6836f04bc0648295044a11c45b684c7036e05d46148601169506de263803d111223bc0a5854d0c422c9a0bbc88902963202097c12f044205da0c5c5b70d2a2e641258b96825f07fc0db85e30442133c3458175186a2d2c03c8bc9162a062c588812e8d1700f446e89eb18f628641f74601938e2ac40c545e3807a23240ba882f017630a20ffc0c916da06de01e828d119220bc1108278819312f40648a9103fe032425e81b7113a246c053810308be086c48b41b7807a03244e481ff097a086c2f1828d036e166c45d41b7897a086c0db80988b37052c59341b78bc60ad41468229036e052c2cd8986836f0e742f18229075e286450d8a67036e03b430045e3807a241c4818893014e117c08141ff819207fc21dc03d10c62164430887d10ce08a40de82b90b7a261a0ffc0c9052a07fa1f3c14b18d107fe064803d087607fc23882290bc622ec1f388f08bc708a425e8939056a22245d5814b0b372be42dc4471807a241c464882f016a224a14ac295087731e446a4295807a0a34464882f11260adc05d81bd0529) (q (ReplayFast.packedGroup 6 0x1f4406880df842a1edc0a580df0ff208dc59340df8fa21e943db814b01bd034602387950f4a1fd436486cd044a1f140e9848103fe1fe40a887f708622dac0688b6682a31f141d882b30f4a1b24366823f0fda084c3f280ed087616d42dc85b7036e2e3435085f904a6070c0e28bd1026615bc12780bf020a142c283815302a22b520ffc48105662bf435286ab0b6e17242e78b9917a2024407580e7015602fc2ca41ed931210641e140df88be037a0efcba50ab506ee0238795076208743db82190f8a06f43fa84810fa20ac40dd87dd04520a8430885e10b921ab42f8856f04ee07ea0ddc21d0432011c3e8879507621edc3e281bd0fea120457e86a50d521aac21785f30b92089c0fd8a7d026506de2da85b704a6181a0c1c9c90c4215120abc3f107f215120aac40109e90386565853f1581009601080e107b9007e012801f018d03860f68029018d03762748682812705d404984251695026613481b70259011e04c8525008d0346167898907e6157a05cc16b09fa252451040998972026401e886301a207fc4838299105e00f448189050862224c613803f0a9e1ce439e83a308ce158405c88ff0a062a5c54086a50d5202c42db85850e0e127447d847b161a15ca068c03d03fe241c449821311f61c1c2da8b8d105e0ec40998101007a224c61380a7056e084c47d87070b7617ac56c88c90a9e218c01f81df03760abc39c873d02ae038205cc3f90969026606e84b9013222dc05c854f01a222e4218803d06e628645b383a3053211cc226841b0ac22ccc5b783ef0a0622ba04cc0d1007a052c05c854f046e276c1128b270526029c3bb884f0532119c239818308ae06ec0ee85e50bda1a842c380990e0e055204ccba3055e08d404c817a81bf2da40b58b2681af0ac40ea82490476035a06ec4b901a2037402382130512227414680df097a30c2144c213114e10ec2da8b8d0e2a1c6411288150762061e099810102ad037625c80d1007a052c05c854f042608dc4ed8187164e0a3448680a7030603b454281bb15be0abc02480dd01fd061e068814b007a08dc1128b27014e061a11bc9c902d6157a0c3c54f13b62a145d1805302ae06bc08e81870b3a2992070c03d11f2224c10988fb0e0e16d45c6854f0746158411b80e1007a20bc4cd8be711fd055e0ab81af030e0a22023c0d10972011a06fc89d114e08a406f44b98326034225ac3b30c3a12d213bc277026511c62898470865f144c197835888e3145c2324451884e12e2129c6a50be215bc27f8252885f06f415885e088570ad42ae42438bce178412181da824f2eb42298126883b170c2e385e10be6089c51781f8852b16c45cc40df8566037c21d41ef815a07ba010c0270042031a068c295042a03421d2c23505090a5614a8c7f01a10de61d684e6852b087406841559232249c3a08154851713845d0427b88762e9c32b42798a36152a109c3a10425094e14f822704f1037e07680de824f0f0424840d1824e034442c417b971a1a845e88afd016205ea120caf90c1107f61d181fc8307029c0c1417b88f608420abc519035d034610c80d082ab0fbc49841458966148a093c14508de03440a28219014e20143828701007a218c15b83a30532158422b846708e605543838b23024e21b41bc80e701d6138426c857310f62a7c0ab8247051e0774433827b0bc9055e202887b100a21e41d18561097a0ec437f803d10c61c0c0ab8867150608a45788a29016602dc14a81c1085e2b520abc40510f21bfc431870303e2099c0c3827b16d62d2c2f285f702f6055a0aac3a30ac212f414c8457014e0ec401e8863056e16d42dd85b9171a1a842f585f917a204cc0ef81dd016202cc05b81bb053e0554120825304f6219c4cd826f10e615bc1d9847b0ef109ee1d88b8d026604045e880b10d420a6423983a30ac2153c13d887b132a2a5c15284b710e60fbc27c427b853211cc23383a30ac21c1438084d3035e31cc54f81870515090637f870301da039c436827d09c216ac20e887a847b115c5e340d181a214e40a241fd88e6137c2b241af87460a642b0846708e606ba0c1c269047903460a2846f007a03444178903119206f40fe40d184f603444128861014e0adc0a282410e0e2c8c09388dd0722091c0c142958a02192c352869683071ca43928c27053215840ee84670bca060c2b94241814e09a42da814510c21ca439288250532119c239824111de0a3c46a8183132a08d41ee4241853211cc23383a30ac2209439284d3154a060e1d88b8d0266040435086970cf613fc46a81830511034613d87270e46209405382b7028a034405980b7052a1c1c591812711ba0e4407380eb04fa174c1d2415788fa11fc228874f02ae0efc12085010d2e10ac3534451897e13241df442b8e9e19340ab83be883b0ec45c686a102662a5c34b850502150e9641280b70e521c94430854f053215842338573080a05f450c8b4b0c3a060c63d4295904a16d43508afd104a23b406880b701660e8c23f847d0b7217e42dd85eb0b6a1a845c688250e4e1c8c05382b70532158422b84bd03be077414f815704a603b40d588dd077e13842fd85010d2d034605383b10e521c9415b81350b86171c2db859f0e0e2c8c09380d111ba0e44072807905aa2ad44bb830705fa0c0419584eb08ce10741ee427b837a09ec2f885c30d4a) (ReplayFast.packedGroup 6 0x64c249821f077214d433186670cd22e545ee858f082a26b402b826f052e2d8411c894913c900c60778159032627fc01882e580b2197a032c4090a6a10d4032821780b21972032c6690b1e198c2d489ad04de0d3c5b140318a6a10242498171006227d44d689f707c2126c02b84390cc619a4301858f00ca2d8417189e882e3154c2a78216806301640438b950cc6175c2c78535081215fc11c865d0106001c5bf83df006205c40f481e712f10b8e211816d143d05660da81b3032625744a689470a6a0564171828112c6108c316895685c7064c2d78b950cc6175432d826d0a6a103421a83bb17e10a062a9854f092612544b0821783d225c20acc193036605b4597895481df06d415382830366064c2a880ef02b225744a6894712ca10341da8427172a05b4291866312aa14b42d341598592154c1568387070205040ac89ad13f6015c213845102da10044f2836113f1056602c8159080a109c17a8a4282b3016416485530aa205040b683dd07be1004140821702b214aa10bc9bf149e14ec10b4159881a01642a8838707160d74291852d042e10e44d989bd02b21992140ca2306c229020accbc517bd03be0da82a7050606cc0c9828102da018c2a880ef02b225744a6896512aa09ac29183e50a5a05fa0acc0ef05ee0b8a077c551137226fc4da89b302b214ac29183470a5a0b945bd80ee85ef09ac17b8615076a28b217bc5510baa175c0b0858f16c6020c1a380390a56289a171c55113e227a44fd89e50a460f9401c852d16bd0a060d98063036a064c202828113e225344d689e905ee0b8c2c542f7800e020c4b5803503ce266458f89f917ca198c171c60305c50bd64df83b50bae2e542c78663000e020c5f2897b006a293c0f38b1f13450a061408a36859b0f8424a84348503064c34689c084af235c28188d2837327844d88a070c5a285a0d8c5330a7e285a0bec42706ae14aa0b6c5530aa20504163840307b90566205840d13d103be1f28b00818f103421c40ab881a0bd203fc4810321014618e80bb0099013e15c845f00ed01361d583950879012e1d58076808316dc34a800b8ac62e5a002cc6f0336065453240038016000c17c8a6e80070104583805700062a24019800500fe033c5b2400580822c1c0258b5d069a015c5fb400380822c1c0258b5d069a015c005804d00a22b0416f86250c4e18ac2cc81610b2201fc0428003000a064c060810b009e07c41338b1516950146026800b00822c1c0258b5d069a015c225804f17da2d2a027c4170c561644055808f164d01360058b65009a0104583804b16ba0d342a18b6d019a2b045f68b4b060a105c5b4862307d22f4c225808f15ce2c9c0e98037032e0562025c2f300150106005804105e62d72020c54316da010419d804e8083012c5a58041166a19fa025c1b105010106005854316da111420d852d0cf2010431584ba8083016c2cb804b15822d940668051151202ac59381b5008102ae01b8bf2811f079c29e4051819a00cc34480910326065c59385930a79012e0368597058e012c0c98197164e050429e805103d62d940e981e702de2da4544823907d2033c01984d1015612a404783dd06e6031a025c05b0095013e08c8ae2809704646028ae280172d642a18b6d037229bc5ef861f0b2200e45b2800b160e015c041807f032603340678ac115122fb45a58197164e01060f389d680172d945ac854316da06e45378bdf0c3e164401c8445083613fc296810105fa111c22582dd05920a045a5805900162dac1888ac1019a01fa005c05916b22db45ef861b0d0219042d28617172a00e41f68337143210440208b270282012c11c84d1077a12a425683dd00162b8c027825717fe05b2005cbfb01de0dd41cb800b074e183431d83548097188402581e9061501060cb804102fa074c0f882248373150c19b8b5916da14b40dc83ed06e20bdc5ae834d160e0a045a5849d059a188a24ec2f718c90dc61b883ed17710b365e282cc882f105c54d4337866e2db203dc3ab076e01ec34b442587520eda1fcc3f914c629b40ca8a6887f30fe40d0819b162d0fe659081971691094e1d4825287ef08bc34143f188e613ac2b243d3837a2b1c55543c3856604a21b9c48d18590cfe1d88b2c80ef0e5403b4331856e04aa196c0fb187d0c6e0a18c1881c703c407142a187660d6a144c3850635007600e8013015d09de11e83ab157103e607c83b684d3238c1b288ea84bb0a041ac42538ba20eda07ac017046203d45574237865a08da069c39701a5038e19880e284930fcc1fb8260847b08f41b4836b107508f64208365109108ee1d18306846f08c45f441ff87fa1632071c23101c5071629e833f04ba0cf200ac0150026031a07cc0f90265070e07880f7018906ee0368069024106de42b836b1085061e13184b3030729dc51f415797c6266a0a9c4d51385054629e816b09fa0c2a06fc383047a00fa068c9c916d9024e0dd80470fa21e943ca8093051a0a4c3ee87f7076206ec02386cf0d961f44068821501be084c3f2843b0b6a2e340c340df808e1f443d287b702961fd43fc845f17361a4c34d86a10bd615ac0ee84ff013e060c5a1815708f20f4c2a3857509f5034602387f50d921b3411287c503a607fc29287f88127011c3d287f50fa2034406f80470fea1f143ee80930f49034602387a50fea))))) (q (q (q (ReplayFast.packedGroup 6 0xf541e783c705920f64012807d0e5a0c741cb805f0e660edc10986510ca60df438f86a10b6e2b5c21d802c80fb0f3c1ea83d9078e0094086805301c201f4086808501c21bc41d480c7026a2e34328852681c30214066c31d00c30e5c03f401b810a006c08680530efe0c741cb821500fe1cba016c71b00470ea4555401b82b6006c296810d010a0f541e783c700460f64016844d031a00941cb80cd01c20ea401c82c9057a0b1c18e8431076e2e045b88b7915962d445b386550822018409d81f7052216140c0850108fa0fac601402d843a014a014c31d00fd006e029802d0046006c014815902b6087418d415b842a014a070c3cf07aa0f641e38025021a031c070415982b20f3c1ea83d9078e00e40298215004a14b41648b2b0a410566296810d00a60f3c1e3821d042a11340ac86fb0e5a10c45c14159879e0f1c029821500720f541ec8025159a2e240fb8b56821b088402940f9834e068c53240ef888e152a029c039058e0b24029834a807300e404240ab8752159a01cc0f9058e02ac08685ef00be03e43b2836b007203ba0aac1df15f9043607c84a113a101f616482c70cee0c1c23b807d0f0503e61ea83cf092208541ea83c7058e014c184830b074611e2063c0c70da103be02f8786819b1bec36e86b318c21c22055c3a301990216055808508de024a042c2390109033e274898a819b0b1c58d40c78de202ec39640ab80be1df2047c3ab01f1019e0338b8e80eb04f409f85e080bf017c03e82c7073a0ea403a83b680fb01f402fc08504f6017c3ab40858d9e00f439e407d875201f203ac0750ca501f616382c905f601f4042844700be02ac047876c81570d943ae808f863a1b1a042c07d011e017c042408f86ca0dac3b840858ea60da43b0407d858e0214047807d0b6e1a544d58b8e811f0b1c16482fb07b20b2c361831d0eba111c585806b0542021e08a8674810b01f415d804080fb1a941658b0b02ba01aa03ac5b70d2a173c4b4809f02ed019e5d3896880cb027c2e6405f858e0b2c1cf833d0bde0c2425e84570219016e27783f680b30ae422f83950ab5015e01e87a4806b145c1ac4001806a0002021c49708c500e622389d0800300041c0830900860c1a01ac001070207ac047830c800306b400040338aa200c62148520800300040da8a448003286c01881b3032600cc01a894d12aa10341f2803912ae015c000805f128a01644b28535067210d4140831112c501660c9855106ae109c290852d1765015e0d9803912ae10340c9855102b6198c5ca808718162594133817c8073056c03382e0806b00cc0c98075006a016c1b6840b0072015c1dc403980b60b8201ac0750066286c0188193028200e44f28059006a10545ca8663081a197c02bcb7f092605c45124035943a1544513803506ae109c1ef852b04ce05fa01cc07503260f9401c8bc50cca0ee4063849302e227d424d89ec8073064c50d807500720f9402b858f0cd2031c03240578326286c03a803900ae01965ef89f880730f9401c819300ca1024243843880cb10041f285530aa20ab41c38381028201f416483dd08a2101421c86690b1e019203ec3e5007227a406386690b1e0f8a03ac53f143501964fd805780b22d8201ac553055a0e1c1c08a27143a0b24228403380660b7421681b305fd00ce0d98967146e00d450d803308060b1c2a982ad070e0e040a0845100ae07a44a48239036227fc2bf8a5280af27d41728b86806b064c50d8033006201940b68423070e100c0a082c70702154c156845100ea0f8420280570a6a00d421a89f70cc619a4227866f0b1e001c042896b13da03344c0863f0a51015e1f0816d080a27ec526805903622dfc055866903ee163c4c6800700ae25ea032c3e10326286c019816d080a27a401a8a35084228cc34c86630cd22e542c785b3130a001c4b7805783ce025c4a540358a6a19ac20a403382da124c0b8803313d228c402c83e1092a28cc210865d146900ce0b68403058e154c15683870702050422884230066293424a8b86806705b42118033149227dc1f082168067125424c8a3c806306cc0c982a7050606d4018895113c228344d88059081a00cc50b8035140601941f285510d1e10e4249852d02e219d402b8a0e80cb19a42c78b60806b06cc4a881b5141a01642a982ad070e0e040a082c70806114450382e1070e050416383810aa60ab42018451140e06cc4a881b5141a10340c985510a9e301c50a803502be07a40aa8a0f0a5a2dfa01ac38702820b1c1c08553055a100c2288a07163e267401a82d2806706cc018895113c201644d881b5141a064c2d785d7172a163c3318033071e285458f8c05133900ce0da8031141a27840c989b10b5e2e54331840d03d200cc5848a0e806706d40188a0d13c2064c4d885af0ba62f140d9895103d2079c507896d00660f844f089b10b5e2e5433184ff081a06e421b82e300af1254509403380660f841684031836a064c0778159006227c402c84150bae163c02b8b611445015e0c981b513e210542eb858f00ae252411c85370afd015e0da89f100b2064c0f38975006601f40678a38806303bc0ac81930062015c0b8821f13ea0f8424a8064843f015c0b88535081205640c98059082a175c5ca858f0cc60b342bf8239043e2d84512421f82e2064c4a481e7000e25e202bc53502b2) (ReplayFast.packedGroup 6 0x2d14352876306ca0a143b9400b83ae01c41d48397058a0b0c5a28653076e1a94613856b0ada13fc24b80ef05860b1403883970752184c34e820d0b7e1d6c3c082bb0015075e03883a9072e0b1416186130d3a08342df821303ae04ac04f8a930dea01c41cb83a9058a0b0c5a28653076e032c36b41d7842601c41cb82c505860ea45a286a505660aec2b5873f09fe0d0406784e90a920fdc3a681d705e62f343b9429789d22a7211dc0b1182d085e2748aa6841b01c41cb82c505860ea41bd41eb8a2e144c01741af858a0b0c10640718d9a07ac3aa823b073a1dec2a780710ece085c1c4812280e307ac3aa823b073a1dec0d7874700b61cec15982130eea140c1c886ed152e2a0435280b10b6e26ec18f83150632114c1748070835f07ac3aa823b073a1dec1098775035e0424376423b85860b1411d862f0b6a0dec2e586ed17d62c8c39382150e2d08ee1d886ec83d70e6c0f585b5087608ea0f5c1eb0dd9048e1cf8122847708ec39d41eb858a0b0c0f5428f89d2265a00dc32902ca2ad400d8574850b15b4140c47b00d509b613686e884df1dcc1b4878484db0dac379426b84d61dbc1b5875084d70da41b2875e835b0b1416189d90359091e19782fb05ae038211dc03d0d9908365c7839d1819048e30e8329024a048c063811305e22a3a063c0c705b6009a0fbc4ef174106b616981ac83d70ec431741d7858a0b0c1d689d90e8106be1d68a970c7a06ba032c9bb08ae01942ba415b832a156a038c2d5137601c423989b702b506be16282c10a060d520d6c2c505860dec2e58132833307ac05881350b921aac0cbcbb700d5065622b89ba830302c40b240cb858a0b0c1bd85cb0b7e04d4065812a82ff00f43fc417d96ce29c40cd8b5080ef0aec03b4177872a298456d4171876205b618e85a082cf0dfc1864019803205f200dc0190035012600c804882b700640d64159803208ea0a9c0190301051e00c8152828300640bf413b803205da079c01902e1038600c816c818b006406240d78032056a063c01901e502be00c8158812f006409d407180320382017c019018d009e00c802e800b00145a58b27032e29ba012c19516a100865b38b4b03322c9a00cc0250436008401283d707920064013821500e211e4057830c804b035c0d78025043a0f5c1e880d70922025c1718141072a059c0a3826d04d62ce413786ee82cf286414041478d7a1c74014874882870e540144141812e009401087310e96087417181750e15025e06b8025043a0a5c0a38143050a13fc080811d035e050408c82dd012e2e8c10682470df9025e0a181410716286c4d38ab5000a0af404b40d784420092038c38107062e8a012c02107ae0f441e4814307b6009414780710daa1ad435786b70572035c1408ba313fe059c0fb86bd05962b8206bc6b50032050401389db143202bc4be82c901ae1aea038c0210032009c17281d7174602bc038897c83af1c3439883d70792050c4ff81d71436065437c822308f2275439542e587b60f241eb83d1004a0a3c0a180bb05ca0a045d1838713fe075c0ca83190db6088c24842e58dbe006401380af014e25f2147c98f13222e8a027c31d009d09be0a186e50db609bc370402b971a1a845358aa30d2d0086010854f14322e8a010c02105ca153c0a181470282086410e86b717461ad41c181bd056e158417a86bb00561384369828f0d7a0a0c08c824680571aec00c802b02821b0407f843b01da16d457d899285eb008417a84ef0da61b041b586ca85cb0084358854f05c900d619483b305de00d212ec64304b9024602e809113990cde30884b0846b145411a8286863f0e142ba85d915690c6e1958bda862f111427243118a361802184c00115a10c161d183f0826f0ec409b41d78002277206bc1d701ad026615b809882cf07dc0b3429585660a52155c2b917b10576155815c85ef0ca40d942f5828e05042fa426f890205d45a940218a4a006401380af0041023618e83a90b4100862a78ba301be008410c826f12f900862a78ba308de08940468020848f26944ed824714310086010894285cb037c5d141eb85ce07aa171c14313fe27f45d142e1899a130c1df42dd828e050412f42d3869e1a5a064c4bd01910b460728c48859b0ea42b642cb82020a5a164c14702822dcc13042c7851a2c9a15ec0ed0df90aa634a85b7056a062c2f142978286051c141428194362e8a137c0a70ded090e277863283c31fdc28287dc81ab03540f083b68477031c0d6841905f505961d98164843f0e6430742178a9e0fba0f5cabb062e040423d8ae083bf090c21541c38756272a0dcc0a714ae19620d9c2e7054106c62db8695171e2e742ac41af808e1b2a04bcb390dcd01260458089005d006e04b8049003506b62298423018d064e30581c6831b1a9435585b70b9204d406dcb8f0ce6173a00dc01b01b5062600d89c48303006c0e141538036054a0bfc01b08e105f600d81ae82ef006c26b417180362a7a0b6c01b12a5031600d80c482bf006c18f415d80360aa20adc01b0e6903ce00d80f282b3006c232413b80362cf2086c01b1589038600d8572818f006c1ee402f803600ba042c321050e062203ecba50d2d017e1d7886880a70a8c12f403982960772016c4b30749006e00d8053058e017c36c84770475006e0298215010a006c1d4810d0072)) (q (ReplayFast.packedGroup 6 0xb2022c54b0a2e1a1c022826b1375011610e854b0a3631542a68221033a0c240be8021008a078c338825902ca2f04157419d85ce01ac0b2847b05fe02c403c80d4804b154c0914021804200940ce81a3163105f60be81a714de067c5a54025804a2d0206ac397075209d406a831d100e21fc1238afc808301042e142bd880207aa03fc07f15c22082036c52900da0bb2150c1eb0a9508d610682fe805b146c2a3854b07e613ec1e6802d148e08d203fc3a9076e19445c681c300fe20fa13cc31d10dd091e15d824680470aec011824780821a92121c3a1048508fe07d8ab6828b106c0a241ef847e112413c416187660b9c223824700d5043e13d87fe821b043c0898161021a07ba14ac3ab087909d642e880110e20144437427388aa00ba137c79104db0dac3cc426b88ea11ac01741a7834e05f212bc8df06d623ca11dc0010b4508362208445005d07e614482a082c3044c0b041af87662c920d4c4cf098a20ca0b0c10f004d042e292804c8023042c0b0801080c30c741cb82ca809b0134030800f126606a410d88b50cb216d45c688eb0386212a0d4c04d1266003c030826d10950186110806083170acc0954061842a0134499804d126e003c18e806111d505361e28bd682870ffc27b404d809a086c0078143125e08540a64143801e08541ca8143063a1dac42388b10756128c4c3852f04ea0fa42da833508b613045c686a10c5e2f4434b8afd0166103c0b9c60b0581050e1ca83a9041a0edc3288653171a1a842db8695130e173c5c78969172e1c4445880a1014a117422c807b17a229ac57e84ab081e02dc06c828705810136026814302e624c4007884511ca00f447f83e7173d05ce007822102e623a4443836b04e2236a0b9c17306d6062c032883a82e721240b988b2831702ec13581c28287003c0a188e5108a088405a88ae8287050c007417385ae070a0a1c22102860304443414385760e540a181c30b861a542ac84bd1881050e40980c18c323102026c00f009a011c0a18173072a0c74630807b0182095a0b9c93506d6019449140c1863a0e541d58051076e194c34a8a05035d01360078143009a2394630892e809b003c0a183b10a5a0e54026826f04760ae4473876b0176070c0de8a810b86171c56485e10d2a17cc2428483095e156c0fc846104e60af2026c00f0286074c026805b043a0b2406088e71202070c13d85c312460aa41cf81e903ce04bc18740c185760e541d8831d18c2012c0c883b7118e125432886530caa00ac2db8695031617740b982950351013615d839507620134473876b122a02ec0e18a810b862e342e4850d0a121a5432886ab172e25a41db856d07d2010c22782c4809b0e541d8831d18c2012c0c8804d00f60edc39088d308ba116423f80b30a12194406085df05850b26164887485b7272c16bcbe30cb1069e0d3836e84d72a042e1869504d5095e474850504ad0b2e1d5858903850b26439885f00a2200a0a1c14310890af6288865b05790b1633682c280130024170418d8012063206dc00901b506ae00481aa8023002400842c3801218c2160c0090c8d0af60048644850f00242be427d801209f213ac31d1162248c138c1950a5d09be137831d116109be443807f116109b61d5893702da22d20a1c84b1046050c423423b875601440278886835f06bc47441d583aa2c9a106c813009e211a0fdcbeb017606f454084ff083906be5d788c6801f003c3c941ad817a01c62db81ae801f003c3f9852500e1003e362807103a606b43f7800f0f8607d62408ae115fe1a942db86ab0b922f4405f80bd035f002415d839d171e04ac06c803b0ae106b61108071801e1f0c3da81bd076201c43f78aff09021aa457085f303f605cc08087ef0f860adc1e9822704e20a0c3ed40cb8c0e089c4ca407180e211bc3f940c1971a1a8413a860680e31ed415c800f0f8606f40388b8d0d42181c13a8227132a1f6a038c5b50d26173c4b48b970fda027c22b8563139e1f8a02dc22f0e8a002a007c7ed00b61f3c00787f3042a1ed41d180710fe21ed43e78299043205ac3d180918526166a038c2b304262f1c10c85610fc6115c3d184bd01da10ec0a585bb0b7217ac2fc8b1d03b5003e0f886c5042a1ed4007821b0fdd016e3f682150f6a07c4362821b0fde003c3f983a30af61f8c56b836b0fe1003e0048397056e016422f86930d3a17345c68587015229ac5e8812901b20242006c009098e01745cf8b3f0d3a036407585870216173c35185aa8017170c352869714d613fc0808660801301c41cb800f001a002416282c307522d1410686a50b86194c1db800b047606bc1368afd035a2f445358697020213fc137876f15b61d0c085805b050e16b439b82270b320acc30880cb03ea0302137c2c5058601c45a286a504da075e2e181d684db08ec0d783a100e20e5c10685bf04da090c37183c301ca2af2136c00b0de601c41b486ea835f06bc005807107520e5c16282c3168a184c34e85c30d4a2bf45e8869708f602c460b81ad04de09ac3b741af847601c41d48397058a0b0c309869d0dea06bc064c0c9172d09ae2988b968477002c03882c505862d142e186a504d609b40ebcafd17a211ec11d400b8016075c16282c300e22d1435283a909fe15aa0ebc54b08820062005c2c3058a01c41cb83a90c261a74005896903ae) (q (ReplayFast.packedGroup 6 0x17ac0ec81490c9209820f4c46f00ee06da0f1c23f03af0e5c13780290391072e42a80290f350726429836b107d010615d8040837306f457741b1915a0dac46040818f660dac3dd4077876601dc040419790320dac4084181830204d20c9c81b014e1e6a0b3c24715fd055622f82b902a9036618e82ca80ef0ab4031404f809e088401d87bf11960c7406c804f103a0eac1cb83b70ca6149446780770c1e0c9419388c5073e059a03bc03b103a0eac3df88cb063a013c1cb83b70ca6149446785b70b9e028403b8459057603643288b8d1336230c0e981930195036603c804f80761efc01d8197119e220406c881d0756013c06088ca832f00ec0d888c701b2084c0cb41b1807622043df803b103a067e04b8658832f0d9446240d9807623343df81b90076233440e86590b6a1a841b488c715b61a5c1b588c309fe1804462403b8076065c110819f01b2065c03c836500b60ebc14788d0833f03640cb83a9072a01e40e583b70ca2194c3508741140a207a06cc197072e036403c81d70362078c1d483af04a60edc27f8651171a29ac080866111b2084c4684197832e067c0e480cf0f82030444240cf987a033c0f3c2230a7907260cb819f03920eac123856b09fe03ba0e4c80d01821e320cfc197033e079c1d58555072a07a43d6888b110a0c7407d83b7042e0a5c0e4804c83d30eac0f4806511bd07a602780650f81079e1238afd08f615541b2806b0099067e0cb880d104e0ea4027878c832f03640cb8a4b111e079c4718341187a03740cf8001054a101a0f3c7cb06660e5c59185b7005a09a20f1c31d149623d20cbc0d90756078c525819683c7292c3e541b18f96084c3e04197911e05b447a40d9949620aa069c247032d00ee01d81b11052036406981d786ca01e2069c7c901a616dc1b2802d11d106c60d8803b03ae078c2aa8369047e01320f1c1e306d622120f1c36b0f82196425185b50a6207ca0efc3690099075e0eb81df044220320efc78d06d6208425184bd132d075e3c6882712e606c440640d980ca2382051c05d01b204a201dc03b014623dc1b4836b11d62ca447140a388de028c479839707561f2418e807b076e1684328888d171a01e41a78a6a81470eac2bd825706d20dac03c87c102da221201dc82910560da41b5882304862082008c2b70662028c094803b00210736479836911cd072e3c6831d104d072632886530d421a543a0888317362362069c659111902be18e80d28037006c17b408180d6122c04080e1015e0b642f7409d839202720dcc88103630da403c41af8cb223020d3c3a90509068e1b287c080d306f4034419f89d203741fb85470a9a08cc21f852a818f0e7c063419d94ea076a0cdc2b50d2a077a00bc0170026045a074c0e9102905be1178249089a2f5420d899e81e30a4407840e982962012008c0e9002103c62188540804f03c407b8026827f17044cd413d827a04fc303415589020552097c12f1335059e15d81b081b72564058895a81b3036406d4159875216d42db85bf0d42194c34f8afd04aa0eda0a3c457007104be2e486ab06f1048e0e68a9482170a8c13140d5853e093a055c48d041900365cf8693171a29ac0068bd0812f16dc016408987f60ffc2af40878b7a2c8a041c2e707660cfa040c551063501e6001810a80db114c0ac4069856e06e202ac0b1159100d624582ef00a900b635281d6804b0b9c1d98b8d0d4204d409980b10202305c33e847b18ce0d8a011c0970ac1001e276855e800708541108007043a0ecc001895918aa04545474003800e008c00182f700d204740be40238766001c01a8317004a00da001c007000608745948788800f08740038c55022a31544ac808314b60d7a003c0070006087401682e700d205f4010811d01160d7c0358ae5178628ac0b740078a4a000c10e802300da04740d9837f071a01ac003808105f20c1a036c3b305ce0cbc001821d004605f4002820d03d2078c0f3845508f60c34036837f09fe06bc0558791048e1e6a011c525004501a610e81ed00d500b63d4836b0f41008e3d3879d00461eaa003c54d004200b4200800717fd008e01187a0803f1ff457f879a8007085410e806b02ca083c058847b05ce0884292800300d201e404485290aea007c57a80d5004207a4186837f0366021c585401f859e007a03fc07f0899043607c8a708103114c20c808081ff02dc059828681070ecc1af835b03f209fc214838d17f901fe175841b06bd01a617f82fd07ea2622031c3b3024501164208baf1085000e10a8525000500de0f581470a8d00b62a582bd0a99001e25b825909f5000e0018329043a08840228b0b08262a72001c397008a0ecc10e82e708820cbc016816504d6001c001801f85f201a4294830a800701ac23d83b305ce0cbc220826b088a00bc0e585530442087400282fd03ce04bc186837f07060abc11d806d036609640018101003e00dc52e833b14e500de0cd897e803f01fc18e81af107d001e0b280b100d611ec10e8045088200b4110827501aa0b9c03c82fd02ca007c00a83b3065e11041358445005e072c110821d0a5a01b42098003006e079c097830d04720e0c14d823b0c0a163c0038a7f06762a3201bc079068e0434031812101fe08e414d85ff0c0a180c2c782df010600dc59b406d82ca2c2c0368166805b3154523851b0cc2) (ReplayFast.packedGroup 6 0x52019c089002e08e4002801506d20e5c01d80fb06660e9c05583f7097a034c46082bb00662e5a055c369072e02ac069c333074e031c15b87ff0066056a055c9af01f102262bd80178472001400a8347047a02ac11c8005002a0d1c01d8089002e031e16b89a0815711bc002803b03ae031c11c8005007602ac00a80d3056e0d1c0fd843281a708e400283690029031e11c800501120052055c239000a005401d81d701120d1c1b480f50865028e1b4806510ad00ce349869d171a161c0998b8d026a04f40514005806600141968c3d02c603ec274810b01fa03741198231015503161db8369117a0c743dd40ab81e60314628408b872a0e4c456405f86ca0ebc44d40338066292c002c219000900ce02f80330f16086c02f803301561ecc3dc804106ca29ac093800f02020394071808b0241030e15d85b70d2a317c09440ab8066017c3de40338066017c3cd803300be1e4402f8365001e0ea412382848067086c019408f814629aa019c05f0066023c3f58365001e074407182e700d6022c05582fe811f0eac06187e700b62e6c3ec8693075e1a8404740c387560d94123808f850a003a019c2190065017e02f83970186023c0268365115a0ebc02d889a811f086c11c80c7117e0c74047807b0202253a063c3ab0576031c18e83b70ca2194c5c685b70d2a2e3c5cb833b0e1e29ac0518bd0818f034c45440c380be086c1cb8b230b6e16d45c683ab0b420c74061804d13360d94005890e8187067c02f4073805a013202fc39700be204410d8365102e204c18e82810321017e10d805f00d3023442a405f872e2c8c2df869f00d2086c297818108ae0d941b9804d03a2038c04582e704690016002803300be03ec0f284ef03fe099202fc00500be01cc063843280e7017c0028369018e003a02fc0050066153c02f80730436030c071808b01870eac06180df01eb0eac32c85a10b6a0c745c689351336247206fc0891165030e1b4836b114a05b44914073800a031c11e403380e603ec0198ab7009900ce039803306d201943ff4073806600140638017802e0132019c0c301f6001407b80df00660d0c4f784bd054e01cc1b484a3035e055c49040df81ee030c07d800501ea0d0c25e811106d2037a088c4a310ad03de06180fb01ee00cc1a184bd01f2043600d804c81f30da446088a1027e2e5a07bc0c3000a20641b480f501bf022c02640c3800a01a401980df033e030a06fc089009a031e071808b8766022c17380c5062902261b28369115500ce019800480d306dc0cb86590b7e1a7c10d806880e7018c026405f845e009c4f7405381fe071a019c22f1531005e1b48432800b00cc2a7801700a603dc06f8005040208ec12d80f906a6157a029c1210436005c019805f0a9e08bc0b780df02f9005e019854f002e03ec08c802700e6014c0a98ad280a7014c435836b10ed014e1b283af10c9005e019821b02420ea40298017048604040398397011e30ac044853d04ca136c0798c17016204c42e185c90b6e1aac092836b04f207aa039c80106d6202200bc101002e2abc2bd8231027211ec13b4053869214f40b78300806700cc029807301f603dc08c8005021a030e026823d06ca0da41d7891080e700cc029812100bf079c00b8aaf000a08c4039811680a700cc02980fb03ce017a029c121024603d41a184f109ba072409c81130222030c108805302ba0bbc0f640c38652030c0634139802e045c55782a30375048e02f8c2b0a7a050c13241118412044202fc04d047a0da402f410d8c860d7c2798139078a27ca07cc0f9021a29ba07cc0f9034a2c9a07cc1a101f22d02088c3b30c86081c144825c806708bc0888119004e1984141838b036600ca088c22f154e0d240908a770d22000408a8111030e060c4cf8b4d177a29444a18a190a6e10ca088c001045e13740e48111152a057c1a2820303f104461c683830389009e11781110246009a0ddc1bb12bd04960f9885a82470494091420b835e1ffa0fcc42703d907ce32c87a883db0a241be81c482fb2ef40be41eb95b61e7a0b3c7e102ce16844514127872a0aec09341e9856e295c19841e782ca082c035413b955204ea0f1c3310b9e22b2002c17d0c5200120e4c4f109ba03ca0d8c5cf06621ef20c2c3af1225060641f80591021059e48f831d0fc101a602c81c8802b0054001846f0099005603c804f000600540268a4b00d2003c0f5857b124501a61cb80d9001d015615b81bd17361a4c34d869d0c0e17ac2c38227055606140944015801e013403c8813184e01a2001c055002a01dc0b0846f000600b42db869502ce2e3c2e78969172e039404f8457097a0c2c0f3826482cf06c432c87eb06d61ffa02ac04f002a07a411f8003075601540f1839701b21fac0aa87b280ab0e5c1d5805502ce1ff4020818082cf0eac4e585c90d560a1202ac003075603640b380550f7907a600a804f1496090c1cb8003075607a40f180030756036402a87b283d3000c0f48b7d03d70eac4e585c306d616dc32c88bc83d3000c1d580d90102015624081bd00aa05920f1c7e705b622a2093c1590251005600a804e823b10fc25284a704e500560f181611496000c0b2806b05ce00544948127061a0dfc0d98b0b0232047417f8543142209920f1c1e3000607a403b826f032e128c32c80a7037a0ae425e85b50b76)))) (q (q (ReplayFast.packedGroup 6 0x27c03288990146062a01cc0250032006c0634025872e00641cf801b0a9e11bc1828063004a204c00788b10ac22f1c18e82d509b2119c0368295023600ba012c01b0032084c1cb846f0752031432886a10ca600142db8025171a0152012c80f004301bc0c5400d857e003200dc021056e0e5c0128019000a006c23789bb08da00e40728041025100e64bb8ab5065613d200dc01900420e5c01283ab000a006c2ba89bb013e115c19885b50b762e342f5804502da070c0e6805306d2240410c803910e9014e0438934808b021c00740258032008410980450cb216d45948024808b0e5c00d8575009a027c04385b5036101062da8077004b021c0264021804a088c0228005003202e4012804100ca064c42b880b01c6111c54280ef0042007410d8320808b009400c846f00ee077a020c46f004b006401280410f2e09c442a4041803200941d4816d006701943cd40258032084c012879710a619642da86a115b60da441c80f7108d009600c8213004a01141d482b7072e05b41b4800f008200cc55b40458032001405c83a9042600940b6878f0f122c4c1828369001e2adc08c807e80830ea4555821902da1e32012c3a902da1e6200cc0250032011445688110e1e0014448804111560da40674041804a006400288910f6601040228811115a086c44281c30176170c54082a909fe152c0da815080971a4c4b4404588de010600c802510221ecc1d58005112222a418e8041011622b406c83b7056a012c328865308b222444568695056a15642db87b30e1e078c09480a50142039c1228b8d17a2014c303404180320094454802500321ecc18e8811075600144488397056603641db86510ca6195435085b70b0a04a409580e701d6028402088ab0d422e34012801910221ecc3878bd115fa2b6c07f847d1136071c0654041874620445e384570d2e011424f40258032009402c805f00820d94085804c808300143d788990082070c10d804e80bf11bc02cc059004a0064035806907560e4c040805f087501ae00c805901bd01a61b588bc80b3009400c805900d20eac1c98005113222543d7831d076e030c329405980320e4c012805900d3043c1c983ab087616d42db8365171a1a843298135059a0edc058847b063a305c458405f863a0a7202cc3ab000a22543d7831d076e19542c2829908ae127c03d8045885a05e2012c019004a0014407827b08de206a012c019102e0064002880f07261e2c18e843b0b6e194c212401980320094002804500b2017c23786590b6a16dc043807280bf00140128019008a017c02cc005004a006402283ab0fd20da40cc800e808b1e441cb882d0cb216dc2df86530d3e011402c846f107d016618e8424805b19ec3494019804a001400c8059005a017c32c85b50d42313c077405f875619640b685b5010e020c491402d9086030401640598f2201643f587cd05620e5c3f3805f01de12f427f807c80b31fac02c8693010e02ba00cc46f022e009400c802d075619640b685b5010e248a016c08d107d006601287910032045c0074019803211042a5851901110096034802d004a01ac06980970cae1a742c38658812f0094016806901fa0dac04b820a81fb0dac42b40d38726001406980fd012e2c8a07ec1a90945034e002836b121501ae0128005005a01aa034c02500d100b6016802506ca0584026406b81a6044a016c025005a01ac1c98b230b6a0d94057c083009901ae0028025005a043c3eb87d300b21a4c1b28083001d01a61b2804c805b0014012802d022209ec034402d8f3609ec3c7402588de009403580af01fa0dac1c98b230b6e0d94016893481fb0dac42940af804a05c4012806b015e02c40b2823c804b01ac07e812306d610ec21980250b69048e002811386d61f5207ec26d00d703f4089806b02e2048c08b8393164616d41b28b8d0386239a091c1710432045c1c980a7164616ec1b285eb10ea051c14c4117803207f414c846708820a82035c113000a03f41c98117164616d41b28b8d1202070c00c806b091e013a08bc113075605b407e411381fa0e4c0468b230b6a1a841b281a7108d04460468830821f0d94007810b812e10ea07ec01903fa0a64233844105420d94007407d80fa156207cc34f150103de08a82f681ab03540ec40f586ca0da449540f386ca20fa071c8350296202a06fc00511220dac44b402587560092069c36b021d033e0bb800c818f019440d40ab80ca2152051c5b5010f2e34350805585a629aa019c2d10d49005e1b487fa800b0e5c11c80050076028c0de8055002e00541d380330156033c06e81cb044e0ae41e980870f2d02ae11c8005002a0d9401980a300aa005c01d8791108600a4060883e814701543c580550472005c0028015007600a440b80cf06ca204202ac39700a9017e62087e680ab017c0198239002e001400a803b00aa0d9411780dd018e016c3f5405580be005c11c8005002a00ec1b28055019e031c044c3af0fb1015611c8005002a0d9402f8033002e00ec02a8c3d01ba052411381bd01120ae42f086070b8617944cd89a105561f7a044c3a7075e059a02ac185018e01543f3405f80be08bc0198239002e001400a80dd06ca016c456405f8472001400b80150112033c02f40898472001400a803b075e1ec4630889e8067292c00bc0890066005c11c80050146) (ReplayFast.packedGroup 6 0x42419385c3090a120c016801b043d009e0e8802707662efc070831306320bc404d403983e20002016c4c1045a0cda015c14f099611840ce402783a201042a58bbf09fe050428b802f08aa11ec5c88b0e801302640044023873a05540fa4013802611bc0114017802e017a011c0230446004a011c0130436004c0118019006601dc037801700be08a405d822100a210bc2f881b8804700842378012803f1a542f382b90aba29e40ed401b858605cc31b80bd005204dc1158b468027011c03940098562025c09640018012086c02380930012006c00f821b000200c4009807f051a0a440308a4b0049004e2a78013010d006e04980090042007c018801b007e085402c821b0002021c011807f00ca00b44b44023804608bc09d8260804700c403980250d0a10c4030834902de2914013401f803e086c043401f80620004011834904ca00ac271821b003e01ca015c0010046097c1138265097a006c10a805900420ae41ce81030aba1a4c0ea86068047006c07280671862085410d80010036008c0138031007e01cc12d8201039e00ac5598a4b003d00ae08f83f880470a9c2a78553141e2acc130401f804a02242188b6f028a2d9a00dc21500b2086c039845708be0a640104013804e0d22000c21b008e085400089c902d6086c009805900e6117c2af8020802700040308215139205a40b58b6915d2092c5c2400180260054010821b00e6085402c80010a7a052422f89690d3617ac20f81dc80270a64000c01500ca115c02b803f0436085457b801307fa000400f8017029a0234505801b02ba081c0bd804a803f115c02b803f00020e8c2338561004609641578203040a2c3200dc14d011a05741088a95031d002600d800900f5006e110808e8013024c0e98225003e024c03e80a700fa00242f685870035002603e80790012006e4c380a08013005401c82b10086052c0ec81c1037e0a7c1d881d308ae01d42da85b9171a1a842fc8a6b17a2040402e80b10056039407681ab00d6006c12884bd0abe01dc0048697081e15b200dc0150072010c149828d003601c4188812101720252015c5b50b7217e400a80390562010c0a581d9053e093c146802b00e1025e2dd85b90bd617e406a401f812e007c110807d013a02862378076813b14bc03d40978926023a049c2190446023e023807c811b0f041e5406780ce005a045c6a50d562a042db86950b92297c0474003800603a202bc00300ad022600181e0810f000c04940478006011a041c0030e25020600186c880ff000c3ee407d80061f1203dc003111101e6001882480ef000c478407580061c8a039c0030fe901c600188d480df000c48d406d80061f92035c00311b901a6001882e80cb000c3ca40638006224a030c0030fa1017e001890680b3000c3db405580062272028c0031175013e00188148093000c4534045800622e2021c00310c100f600188588077000c4024033800621f2018c0030f4900a60018322804b000c3fb402180061fe200fc00311d9006e00188ee8033000c4284017800605fa00ac0030079001600187c50fca133c00187b70fba1e9415880448007000c10a80188007000c11080188007000c00a80170156005c00a8003000a209c1cb801b102e06f4053819503d1006e03c828b06d2214a00bc003002a00640798078802b01541d38015000a0c740018017072e00a41db804f1056194c2db869501920f0a00bc019051603341b48828802b01540018005019a0d9441040058006005c3c78005002a0d943c881f70065005e02a83a900061e5c3c68aab0d4a1a541b28791002e1e6c1ca82b502b5005e00183650f22006414583690f31000e00d8005007600540018017038617243558a97003e07dc1478051127d007e0e185c90d560d942e183af152e0014487892b1866281449640178006006c00a83af0fbe08bc1b287e701ba005a001c01b0076018401d80050756000c07d8aab09021aac57085c902022f4411b80b1004a01240904003800a074c11c8003002a00ec1d583af1556120435286ab15c21724080810717a20d9405e86bf0fb2007c03887ea803f00146198ba109b628ac01886608037006c00f805506ca237c010806511e900861b488f30516006200fc055003e006c1cb831d009e0eac1db8253052a06443288653016e02cc23e8b8d14d60d4431783030b6e0acc1e180750355006e1cb801f038631842e1801b0032008423b89ba80431a5401089090576056a010c5b70041006e16581c30b921aac57e8483090a02ec5408c610b861a5400d801900f20d9428388fd0eb2149449682b50085007e00f87c700aa0e5c02783690f92006402c87cb056a0d940ac87c100de173a02cc28b0345007e1d5801f0fa62aac24086ab15c2172409a80bf00aa1ae41d5810506ca1f3400c818d06d21f5c14587d4803f015402f801f06ca016403287e680b30e5415a83ab155612040aa86a515c201d402c401f803e1a942db83650fd60e5c010405f8a4a0062021c5590ab61334162804280b303e408381ac80ab01e400c405180a2019407a4037862e00da029ca090ab9011611481bd02960a341204007845e001c2768a7a80572e34350802b17a2036c57e40418886047201cc04f1191006e0e9801a802b08e400a4025815a027200cc019004a043401c8025072e006400d80050aea)) (q (ReplayFast.packedGroup 4 0x1b4009806500fe009404483b10ad61a9435386ab0b6e160c2e48a6b00160adc2928058801704041cd812901ca03c4625803080130014003802500fe0184032800b057e0082003c009068e019400280250102001c030800d0042002e2378086800f0024133834700ca0204117805b0016000401085b7022a090c003854f0cc201b427f851d0a3e0e6c34b8a81005e1aac05f85c914d6004402c846903120e0c5e3400980ca0014012800f003e01841b385fd00da00841d08561097a021c11182210012016200fc025003e016c010857b06ce01b200fc3af00fd00762fe800c8037022c550400983a60184018829301a20242002c01b010e11bc010839d0926006c030803900fa01940408223044200c402c8151029606f459d80290c6a18e400e85c317a20024058804d182e07bc01a8489006e001200ec39d0b6e066c2e7843b08ae027c4e7806c801306f41d8813317a2041408380bd04fa06ac0548008803700e403e8065076202045258021004601cc00d822f0442088c02c81bd003e170c0998bd1020202c43308a2b010a035c4ac801d18020c5200fc39d0b6e007c5c785cf08ae039404f8a3b0615006e0408065007201f45258021004601cc15d839d076201fc111822100620cb402c817500da06f40158c53004e003c4cd812f0a1e) (q (ReplayFast.packedGroup 3 0x745e880450b8610742db80d70876173c5ba8048801f003c0018009000e0ad411c80010442088c0a882c700160152007c223044200f400480110075000e1118009001e088401e80070006004605a8000801f088c11080070006052c00482b500022fac2e185b70d2a0e742e783c30876027c1268053009100364d4843b0aea0122005c0a713a62b3c4c3400780120004110800700c6261c2da8b8d17d601a2004c46f002e088423780510562088c019814b0002029c4e985ed0b0e17945c6833106ee272c00c4007802a00160408005004a0194003807f001208e4005839d0576022400d400b8012001c00280210af6) (ReplayFast.packedGroup 1 0x140238001000606f400380090442013c05d8221009e2f442e185b70019000e00480070002000c15a800b044200040048007001e0ad4041804f0176))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19538 : (runProg 6 (evenMask 217) (s19538,get4 s19538 0) p19538).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h44 h63 h64 h76 h80 h88 h92 h96 h100 h102 h103 h108 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u79 := (R u96 (R u80 (R u76 Z809 76) 80) 96)
  have u72 := (R u96 (R u80 (R u76 Z820 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z822 76) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u96 (R u88 (R u80 Z1640 80) 88) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u39 := (R u103 Z1977 103)
  have u104 := (R u103 (R u102 (R u100 Z2057 100) 102) 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u101 := (R u109 (R u103 (R u102 Z1899 102) 103) 109)
  have good : Claims4 f s19538 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5201 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1175 88),(R Z6494 u92 92),(R u88 Z1175 88),(R u88 Z1175 88)⟩,(R u113 Z2557 113),Z3582⟩,⟨⟨(R Z164 u36 36),Z5418,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1406,Z6918,Z1406,Z1406⟩,(R u63 Z2796 63),Z3847⟩,⟨⟨Z512,Z5639,Z512,Z512⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z7324 u104 104),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,(R u63 Z3000 63),(R Z4294 u112 112)⟩,⟨⟨Z962,Z6120,Z962,Z962⟩,⟨(R u109 Z2316 109),(R (R Z7839 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3327,Z4715⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5228 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 (R u88 Z1242 88) 96),Z6546,(R u96 (R u88 Z1242 88) 96),(R u96 (R u88 Z1242 88) 96)⟩,(R u113 Z2612 113),Z3642⟩,⟨⟨(R u14 Z249 14),Z5451,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),Z7085,(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1483 u13 13) 29) u31 31) u61 61)⟩,Z2867,Z3880⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z5705,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R (R Z2052 u36 36) u38 38) u39 39),(R Z7517 u92 92),(R (R (R Z2052 u36 36) u38 38) u39 39),(R (R (R Z2052 u36 36) u38 38) u39 39)⟩,(R Z3046 u127 127),Z4397⟩,⟨⟨Z1003,Z6210,Z1003,Z1003⟩,(R u109 Z2361 109),Z3399,(R Z4792 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5295 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1315,Z6664,Z1315,Z1315⟩,(R u100 Z2662 100),Z3729⟩,⟨⟨(R Z323 u39 39),Z5506,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7127 u64 64) u92 92) u128 128),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2952,(R Z4022 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5954,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z2185 u108 108),(R (R Z7556 u64 64) u128 128),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3074 u64 64),Z4490⟩,⟨⟨(R u29 Z1051 29),(R (R Z6292 u64 64) u128 128),(R u29 Z1051 29),(R u29 Z1051 29)⟩,(R u113 Z2506 113),Z3460,(R Z4819 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5335 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1355 u92 92) u94 94),Z6770,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,Z2752,Z3774⟩,⟨⟨(R u65 Z452 65),Z5569,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z7226 u64 64) u128 128),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2984,(R Z4198 u79 79)⟩,⟨⟨Z923,Z6012,Z923,Z923⟩,⟨(R Z2240 u108 108),(R (R Z7708 u92 92) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3207 u94 94) u128 128),Z4664⟩,⟨⟨(R Z1121 u24 24),(R Z6408 u92 92),(R Z1121 u24 24),(R Z1121 u24 24)⟩,(R u49 Z2523 49),Z3524,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5205 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1181 88),(R (R Z6504 u92 92) u104 104),(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R u49 Z2577 49),Z3591⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R Z5426 u112 112),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R (R Z6991 u64 64) u92 92) u128 128),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,(R u103 Z2816 103),Z3856⟩,⟨⟨Z531,Z5648,Z531,Z531⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R Z7362 u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,(R u63 Z3012 63),Z4300⟩,⟨⟨Z983,(R Z6140 u104 104),Z983,Z983⟩,⟨(R u109 Z2321 109),(R (R Z7851 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3341,(R (R Z4768 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5232 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u29 Z1255 29),(R Z6570 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,(R u113 Z2616 113),Z3649⟩,⟨⟨(R u14 Z264 14),Z5490,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1496 93),Z7093,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2893,Z3884⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5845 u112 112),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u109 Z2110 109),Z7525,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3050 u127 127),(R Z4404 u112 112)⟩,⟨⟨(R Z1011 u24 24),Z6238,(R Z1011 u24 24),(R Z1011 u24 24)⟩,(R u63 (R u45 Z2385 45) 63),Z3422,(R Z4796 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5300 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1322,Z6676,Z1322,Z1322⟩,Z2672,Z3737⟩,⟨⟨Z354,(R Z5516 u112 112),Z354,Z354⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7150 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2961,(R (R Z4029 u72 72) u112 112)⟩,⟨⟨Z883,Z5974,Z883,Z883⟩,⟨(R u44 Z2193 44),(R Z7583 u92 92),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R (R Z3102 u92 92) u108 108),Z4498⟩,⟨⟨(R u93 Z1076 93),Z6364,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u113 Z2510 113),Z3465,(R Z4823 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5360,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1362,Z6813,Z1362,Z1362⟩,Z2769,Z3799⟩,⟨⟨(R u14 Z466 14),Z5574,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R Z7286 u64 64) u128 128),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,Z2988,(R Z4227 u79 79)⟩,⟨⟨Z930,Z6030,Z930,Z930⟩,⟨(R u44 Z2248 44),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z4676 u112 112)⟩,⟨⟨(R u88 Z1134 88),Z6416,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u49 Z2527 49),Z3530,(R Z4886 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5215 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1200 u95 95),(R Z6518 u92 92),(R Z1200 u95 95),(R Z1200 u95 95)⟩,(R u49 Z2588 49),Z3596⟩,⟨⟨(R u1 Z195 1),Z5436,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1422,Z7040,Z1422,Z1422⟩,(R Z2835 u127 127),Z3868⟩,⟨⟨(R u76 Z546 76),Z5690,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u103 Z2022 103),Z7491,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3023,Z4345⟩,⟨⟨Z988,(R (R Z6168 u64 64) u128 128),Z988,Z988⟩,Z2329,Z3359,(R (R Z4777 u72 72) u79 79)⟩⟩,⟨⟨⟨Z35,(R Z5243 u79 79),Z35,Z35⟩,⟨(R u93 Z1286 93),Z6584,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2646,Z3670⟩,⟨⟨Z300,Z5495,Z300,Z300⟩,⟨(R u29 Z1505 29),(R Z7099 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2916 u61 61),(R Z3986 u72 72)⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z5854 u112 112),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u109 Z2122 109),(R Z7531 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u44 Z3055 44),Z4414⟩,⟨⟨(R u88 Z1022 88),(R Z6252 u92 92),(R u88 Z1022 88),(R u88 Z1022 88)⟩,(R u63 (R u45 Z2398 45) 63),Z3428,(R Z4801 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5305 u79 79) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1329,(R (R Z6710 u64 64) u128 128),Z1329,Z1329⟩,(R u49 Z2688 49),Z3758⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z5525,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R (R Z1735 u36 36) u38 38),Z7202,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,Z2970,(R Z4036 u72 72)⟩,⟨⟨Z897,(R Z5988 u92 92),Z897,Z897⟩,⟨Z2205,(R (R Z7622 u64 64) u128 128),Z2205,Z2205⟩,(R u109 (R u93 Z3150 93) 109),Z4651⟩,⟨⟨Z1091,Z6378,Z1091,Z1091⟩,(R u113 Z2514 113),Z3498,(R (R Z4833 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5401,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1374,(R (R Z6873 u64 64) u128 128),Z1374,Z1374⟩,(R u102 Z2776 102),Z3821⟩,⟨⟨(R u76 Z488 76),(R Z5579 u112 112),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u103 Z1809 103),Z7311,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2992,(R Z4240 u79 79)⟩,⟨⟨Z934,(R Z6070 u104 104),Z934,Z934⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R (R Z7758 u64 64) u128 128),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,Z3317,Z4684⟩,⟨⟨Z1148,Z6428,Z1148,Z1148⟩,(R u113 Z2549 113),Z3538,(R Z4891 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5219 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u96 (R u88 Z1232 88) 96),(R (R (R Z6530 u64 64) u92 92) u128 128),(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,(R u113 Z2602 113),Z3633⟩,⟨⟨(R u65 Z226 65),Z5441,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1438 u12 12) u32 32),Z7055,(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,Z2846,Z3876⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5699 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R Z7500 u64 64) u128 128),(R (R u103 (R Z2027 u101 101) 103) u104 104),(R (R u103 (R Z2027 u101 101) 103) u104 104)⟩,Z3034,(R Z4352 u112 112)⟩,⟨⟨Z993,Z6184,Z993,Z993⟩,(R u45 Z2335 45),Z3385,(R (R Z4781 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5254 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1307,(R Z6608 u104 104),Z1307,Z1307⟩,(R Z2652 u36 36),Z3696⟩,⟨⟨Z306,(R Z5500 u112 112),Z306,Z306⟩,⟨(R u29 Z1509 29),(R (R Z7106 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2933 113),(R Z3997 u72 72)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5863 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u44 Z2151 44),(R Z7542 u104 104),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u44 Z3066 44),(R Z4450 u112 112)⟩,⟨⟨(R u88 Z1034 88),Z6272,(R u88 Z1034 88),(R u88 Z1034 88)⟩,(R u49 Z2490 49),Z3454,(R Z4809 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5322 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1342,Z6742,Z1342,Z1342⟩,Z2736,Z3764⟩,⟨⟨(R u1 Z408 1),Z5530,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u102 Z1755 102),Z7211,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2978,(R Z4044 u72 72)⟩,⟨⟨Z906,(R Z5998 u104 104),Z906,Z906⟩,⟨(R Z2236 u108 108),(R (R (R Z7696 u64 64) u92 92) u128 128),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3181 u61 61) u64 64),Z4657⟩,⟨⟨(R Z1116 u24 24),Z6388,(R Z1116 u24 24),(R Z1116 u24 24)⟩,(R u113 Z2518 113),Z3506,(R Z4842 u72 72)⟩⟩,⟨⟨⟨Z141,(R Z5408 u112 112),Z141,Z141⟩,⟨(R Z1382 u31 31),(R Z6890 u92 92),(R Z1382 u31 31),(R Z1382 u31 31)⟩,Z2782,Z3835⟩,⟨⟨(R u76 Z500 76),(R Z5593 u112 112),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u100 Z1860 100),Z7316,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2996,Z4258⟩,⟨⟨Z954,Z6084,Z954,Z954⟩,⟨(R u45 Z2298 45),(R (R Z7786 u64 64) u128 128),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3323,(R Z4702 u112 112)⟩,⟨⟨(R (R Z1169 u24 24) u31 31),Z6440,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,(R u113 Z2553 113),Z3566,(R (R Z4896 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5202 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1177 88),(R Z6496 u92 92),(R u88 Z1177 88),(R u88 Z1177 88)⟩,(R u113 Z2558 113),Z3585⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z5419,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R (R Z1407 u92 92) u95 95),Z6950,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,(R u63 Z2802 63),Z3850⟩,⟨⟨Z524,(R Z5643 u112 112),Z524,Z524⟩,⟨(R (R Z1894 u38 38) u39 39),(R (R Z7331 u64 64) u128 128),(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,(R u63 Z3005 63),(R Z4295 u112 112)⟩,⟨⟨Z971,(R Z6128 u92 92),Z971,Z971⟩,⟨(R u109 Z2317 109),(R (R Z7842 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3333,Z4716⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5229 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 (R u88 Z1245 88) 96),Z6548,(R u96 (R u88 Z1245 88) 96),(R u96 (R u88 Z1245 88) 96)⟩,(R u113 Z2613 113),Z3644⟩,⟨⟨(R u14 Z255 14),Z5452,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1493 93),Z7086,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u88 Z2870 88),Z3881⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5839,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z2054 u38 38) u39 39),(R Z7519 u92 92),(R (R Z2054 u38 38) u39 39),(R (R Z2054 u38 38) u39 39)⟩,(R Z3047 u127 127),(R Z4401 u112 112)⟩,⟨⟨Z1004,Z6228,Z1004,Z1004⟩,(R u109 (R u102 Z2363 102) 109),Z3413,(R Z4793 u72 72)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5296 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1316,Z6668,Z1316,Z1316⟩,Z2665,Z3732⟩,⟨⟨(R u103 Z342 103),Z5509,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7137 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2953,(R Z4024 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5958,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z2186 u108 108),(R (R Z7560 u64 64) u128 128),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3080,Z4491⟩,⟨⟨(R u29 Z1056 29),Z6350,(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u113 Z2507 113),Z3462,(R Z4820 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5347 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1356 u92 92) u94 94),Z6801,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R Z2757 u38 38),Z3793⟩,⟨⟨Z455,Z5570,Z455,Z455⟩,⟨(R Z1789 u36 36),(R (R (R Z7247 u64 64) u92 92) u128 128),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2985,(R Z4203 u79 79)⟩,⟨⟨Z924,Z6016,Z924,Z924⟩,⟨Z2241,(R (R Z7710 u92 92) u104 104),Z2241,Z2241⟩,(R (R Z3208 u94 94) u128 128),Z4667⟩,⟨⟨(R u88 Z1122 88),Z6410,(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u49 Z2524 49),Z3525,(R Z4883 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5206 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1184 88),(R Z6510 u92 92),(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R u49 Z2578 49),Z3593⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z5427,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R Z1412 u95 95),(R (R Z7026 u64 64) u128 128),(R Z1412 u95 95),(R Z1412 u95 95)⟩,(R u103 Z2819 103),Z3860⟩,⟨⟨(R Z536 u12 12),Z5650,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z7371 u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,(R u63 Z3016 63),Z4306⟩,⟨⟨Z984,Z6150,Z984,Z984⟩,(R u109 Z2323 109),Z3351,(R (R Z4769 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5233 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 Z1266 29),(R Z6572 u104 104),(R u29 Z1266 29),(R u29 Z1266 29)⟩,(R u113 Z2617 113),Z3651⟩,⟨⟨(R Z270 u38 38),Z5491,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1497 93),(R (R Z7094 u64 64) u128 128),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2895 49),Z3885⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z5847,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u109 Z2115 109),Z7527,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3051 u127 127),Z4406⟩,⟨⟨(R Z1012 u24 24),Z6242,(R Z1012 u24 24),(R Z1012 u24 24)⟩,(R u45 Z2386 45),Z3424,(R Z4797 u72 72)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5301 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1323,(R (R Z6688 u64 64) u128 128),Z1323,Z1323⟩,(R u100 Z2674 100),Z3739⟩,⟨⟨Z357,Z5517,Z357,Z357⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7162 u64 64) u128 128),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2963,(R (R Z4030 u72 72) u112 112)⟩,⟨⟨Z894,Z5978,Z894,Z894⟩,⟨(R u44 Z2197 44),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128),Z4506⟩,⟨⟨(R u93 Z1077 93),Z6366,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u113 Z2511 113),Z3467,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5397,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1368,(R (R Z6817 u64 64) u128 128),Z1368,Z1368⟩,(R u102 Z2770 102),Z3800⟩,⟨⟨(R u14 Z476 14),Z5575,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u100 Z1799 100),Z7307,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2989,(R Z4231 u79 79)⟩,⟨⟨Z931,Z6052,Z931,Z931⟩,⟨(R u44 Z2254 44),(R (R (R Z7729 u64 64) u92 92) u128 128),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z4677⟩,⟨⟨(R u88 Z1137 88),(R Z6418 u104 104),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u49 Z2528 49),Z3531,(R Z4887 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5216 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1228 88),(R Z6520 u92 92),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u49 Z2589 49),Z3613⟩,⟨⟨(R u1 Z206 1),(R Z5438 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1428,(R Z7042 u92 92),Z1428,Z1428⟩,Z2840,Z3873⟩,⟨⟨(R u76 Z547 76),Z5691,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R u103 (R Z2024 u101 101) 103) u104 104),Z7492,(R (R u103 (R Z2024 u101 101) 103) u104 104),(R (R u103 (R Z2024 u101 101) 103) u104 104)⟩,Z3028,(R Z4349 u112 112)⟩,⟨⟨Z989,Z6178,Z989,Z989⟩,(R u45 Z2330 45),Z3372,(R (R Z4778 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5244 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1287 93),Z6588,(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R Z2649 u36 36),Z3689⟩,⟨⟨Z302,Z5496,Z302,Z302⟩,⟨(R u29 (R u14 Z1506 14) 29),Z7101,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,(R u113 Z2921 113),(R Z3988 u72 72)⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),(R Z5855 u112 112),(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z2136,Z7533,Z2136,Z2136⟩,(R u44 Z3060 44),Z4416⟩,⟨⟨(R u88 Z1027 88),Z6256,(R u88 Z1027 88),(R u88 Z1027 88)⟩,(R u109 (R u103 Z2419 103) 109),Z3430,(R Z4806 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z5307 u79 79),Z88,Z88⟩,⟨Z1330,(R (R Z6712 u64 64) u128 128),Z1330,Z1330⟩,(R u113 Z2708 113),Z3759⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z5526,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1736 u36 36),(R Z7204 u92 92),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2973,(R Z4038 u72 72)⟩,⟨⟨Z898,Z5990,Z898,Z898⟩,⟨Z2209,(R (R Z7629 u64 64) u128 128),Z2209,Z2209⟩,(R u109 (R u93 Z3151 93) 109),Z4652⟩,⟨⟨Z1095,Z6380,Z1095,Z1095⟩,(R u113 Z2515 113),Z3500,(R Z4834 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5403 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1375,(R (R Z6882 u64 64) u128 128),Z1375,Z1375⟩,(R u102 Z2777 102),Z3823⟩,⟨⟨(R u76 Z489 76),Z5581,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u100 Z1847 100),(R Z7312 u104 104),(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2993,(R Z4243 u79 79)⟩,⟨⟨Z936,Z6078,Z936,Z936⟩,⟨(R u44 (R (R Z2267 u12 12) u36 36) 44),(R Z7770 u104 104),(R u44 (R (R Z2267 u12 12) u36 36) 44),(R u44 (R (R Z2267 u12 12) u36 36) 44)⟩,Z3319,Z4687⟩,⟨⟨Z1160,Z6430,Z1160,Z1160⟩,(R u113 Z2550 113),Z3540,(R Z4892 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5220 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 (R u88 Z1236 88) 96),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u96 (R u88 Z1236 88) 96),(R u96 (R u88 Z1236 88) 96)⟩,(R u113 Z2603 113),Z3637⟩,⟨⟨(R u65 Z232 65),Z5447,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z7060 u104 104),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,Z2852,Z3877⟩,⟨⟨(R u76 Z593 76),(R Z5700 u112 112),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u103 (R Z2029 u101 101) 103),(R Z7512 u92 92),(R u103 (R Z2029 u101 101) 103),(R u103 (R Z2029 u101 101) 103)⟩,Z3035,Z4372⟩,⟨⟨Z997,(R Z6190 u92 92),Z997,Z997⟩,(R u45 (R u14 Z2336 14) 45),Z3392,(R (R Z4782 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5292 u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1309,(R Z6610 u104 104),Z1309,Z1309⟩,(R Z2653 u36 36),Z3719⟩,⟨⟨Z308,(R Z5501 u112 112),Z308,Z308⟩,⟨(R u29 (R u14 Z1510 14) 29),(R Z7118 u92 92),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,Z2942,(R Z3998 u72 72)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5864 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u44 Z2152 44),(R (R (R Z7545 u64 64) u104 104) u128 128),(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3067,(R Z4451 u112 112)⟩,⟨⟨Z1042,Z6274,Z1042,Z1042⟩,(R u49 Z2492 49),Z3455,(R Z4810 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5324,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,(R (R Z6747 u64 64) u128 128),Z1343,Z1343⟩,Z2743,Z3769⟩,⟨⟨(R u65 Z434 65),Z5566,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u102 Z1756 102),Z7212,(R u102 Z1756 102),(R u102 Z1756 102)⟩,Z2979,(R Z4190 u79 79)⟩,⟨⟨Z907,Z6006,Z907,Z907⟩,⟨(R Z2237 u108 108),(R (R Z7697 u92 92) u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R Z3182 u61 61) u64 64),Z4659⟩,⟨⟨(R Z1117 u24 24),(R (R Z6398 u64 64) u128 128),(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u113 Z2519 113),Z3510,(R Z4843 u72 72)⟩⟩,⟨⟨⟨Z147,(R Z5409 u112 112),Z147,Z147⟩,⟨(R Z1386 u31 31),Z6891,(R Z1386 u31 31),(R Z1386 u31 31)⟩,Z2787,Z3837⟩,⟨⟨(R u76 Z501 76),(R Z5633 u112 112),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z7317,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,Z2997,Z4260⟩,⟨⟨Z958,Z6096,Z958,Z958⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R Z7804 u104 104),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,Z3324,(R Z4703 u112 112)⟩,⟨⟨(R (R Z1170 u24 24) u31 31),Z6444,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,(R u113 Z2554 113),Z3572,(R Z4898 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5203 u79 79) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1178 88),(R Z6498 u92 92),(R u88 Z1178 88),(R u88 Z1178 88)⟩,Z2575,Z3586⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z5424,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R Z1408 u92 92) u95 95),(R (R Z6958 u64 64) u128 128),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,(R u63 Z2805 63),Z3854⟩,⟨⟨Z525,(R Z5644 u112 112),Z525,Z525⟩,⟨(R u102 Z1969 102),(R (R Z7345 u92 92) u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u63 Z3006 63),(R Z4296 u112 112)⟩,⟨⟨Z979,Z6136,Z979,Z979⟩,⟨(R u109 Z2318 109),(R (R Z7847 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3335,Z4723⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5230 u79 79) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z6552,(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,(R u113 Z2614 113),Z3645⟩,⟨⟨(R u14 Z258 14),Z5488,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u93 Z1494 93),(R Z7087 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u88 Z2873 88),Z3882⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5843 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2083,(R Z7520 u92 92),Z2083,Z2083⟩,(R Z3048 u127 127),(R Z4402 u112 112)⟩,⟨⟨Z1005,(R (R Z6230 u64 64) u128 128),Z1005,Z1005⟩,Z2382,Z3417,(R (R Z4794 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5298 u79 79) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1317,(R (R Z6672 u64 64) u128 128),Z1317,Z1317⟩,(R u100 Z2668 100),Z3733⟩,⟨⟨(R u103 Z345 103),Z5514,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7146 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2958,(R Z4025 u72 72)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5960,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z2188 u108 108),Z7562,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R (R Z3100 u92 92) u128 128),Z4492⟩,⟨⟨(R u29 Z1057 29),(R Z6358 u92 92),(R u29 Z1057 29),(R u29 Z1057 29)⟩,(R u113 Z2508 113),Z3463,(R (R Z4821 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5356,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z6805 u64 64) u128 128),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u102 Z2763 102),Z3794⟩,⟨⟨Z459,(R Z5572 u112 112),Z459,Z459⟩,⟨(R Z1791 u39 39),(R Z7257 u104 104),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2986,(R Z4206 u79 79)⟩,⟨⟨Z926,Z6024,Z926,Z926⟩,⟨(R u44 Z2243 44),(R (R (R (R Z7711 u64 64) u92 92) u104 104) u128 128),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3209 u94 94),Z4668⟩,⟨⟨(R u88 Z1124 88),Z6412,(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u49 Z2525 49),Z3527,(R (R Z4884 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5208 u79 79),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1186,(R Z6512 u92 92),Z1186,Z1186⟩,(R u49 Z2579 49),Z3594⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z5428,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1415,(R (R Z7035 u64 64) u128 128),Z1415,Z1415⟩,(R u103 Z2829 103),Z3861⟩,⟨⟨(R u76 Z541 76),(R Z5688 u112 112),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z7373 u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,(R u63 Z3017 63),Z4314⟩,⟨⟨Z985,Z6164,Z985,Z985⟩,(R u109 Z2324 109),Z3352,(R (R Z4770 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5240 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1267 29),Z6580,(R u29 Z1267 29),(R u29 Z1267 29)⟩,Z2628,Z3661⟩,⟨⟨(R u102 Z283 102),Z5492,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u93 Z1498 93),(R Z7096 u92 92),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2901 49),Z3886⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5848,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u109 Z2116 109),Z7529,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3052,Z4408⟩,⟨⟨(R u88 Z1016 88),Z6244,(R u88 Z1016 88),(R u88 Z1016 88)⟩,(R u63 (R u45 Z2394 45) 63),Z3425,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5303 u79 79) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1327,Z6696,Z1327,Z1327⟩,Z2676,Z3741⟩,⟨⟨Z360,Z5518,Z360,Z360⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z7172 u64 64) u128 128),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2964,(R (R Z4031 u72 72) u112 112)⟩,⟨⟨Z895,Z5980,Z895,Z895⟩,⟨(R u44 Z2198 44),(R Z7597 u104 104),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128),Z4507⟩,⟨⟨(R u93 Z1082 93),Z6368,(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u113 Z2512 113),Z3489,(R Z4831 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5398 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1369,(R Z6834 u92 92),Z1369,Z1369⟩,(R u102 Z2772 102),Z3813⟩,⟨⟨(R u14 Z478 14),(R Z5577 u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u100 Z1800 100),(R Z7309 u92 92),(R u100 Z1800 100),(R u100 Z1800 100)⟩,Z2990,(R (R Z4235 u79 79) u112 112)⟩,⟨⟨Z932,(R Z6060 u92 92),Z932,Z932⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),Z4680⟩,⟨⟨Z1140,(R Z6420 u104 104),Z1140,Z1140⟩,(R u49 Z2530 49),Z3533,(R (R Z4889 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5217 u79 79) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 (R u88 Z1229 88) 96),(R Z6524 u92 92),(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,(R u49 Z2590 49),Z3620⟩,⟨⟨(R u1 Z207 1),Z5439,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1436 u12 12) u32 32),(R Z7045 u104 104),(R (R Z1436 u12 12) u32 32),(R (R Z1436 u12 12) u32 32)⟩,Z2841,Z3874⟩,⟨⟨(R u76 Z548 76),Z5694,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R u103 (R Z2025 u101 101) 103) u104 104),Z7495,(R (R u103 (R Z2025 u101 101) 103) u104 104),(R (R u103 (R Z2025 u101 101) 103) u104 104)⟩,Z3029,(R Z4350 u112 112)⟩,⟨⟨Z991,Z6180,Z991,Z991⟩,(R u45 Z2332 45),Z3375,(R (R (R Z4779 u72 72) u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5245 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1293 93),Z6596,(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2650,Z3690⟩,⟨⟨Z303,Z5497,Z303,Z303⟩,⟨(R u29 Z1507 29),Z7102,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2927 113),(R Z3990 u72 72)⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z5857,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u44 Z2139 44),Z7534,(R u44 Z2139 44),(R u44 Z2139 44)⟩,Z3061,Z4444⟩,⟨⟨(R u88 Z1028 88),Z6260,(R u88 Z1028 88),(R u88 Z1028 88)⟩,(R u44 Z2440 44),Z3451,(R Z4807 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5308 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1332,(R (R Z6730 u64 64) u128 128),Z1332,Z1332⟩,(R Z2731 u101 101),Z3761⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5527 u112 112),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u102 (R u100 Z1749 100) 102),Z7205,(R u102 (R u100 Z1749 100) 102),(R u102 (R u100 Z1749 100) 102)⟩,Z2975,(R Z4042 u72 72)⟩,⟨⟨Z900,Z5992,Z900,Z900⟩,⟨Z2215,(R (R Z7631 u64 64) u128 128),Z2215,Z2215⟩,Z3158,(R Z4655 u112 112)⟩,⟨⟨Z1101,Z6382,Z1101,Z1101⟩,(R u113 Z2516 113),Z3503,(R Z4835 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5404,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1376,Z6884,Z1376,Z1376⟩,(R u102 Z2779 102),Z3829⟩,⟨⟨Z495,Z5582,Z495,Z495⟩,⟨(R u100 Z1848 100),Z7314,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2994,(R Z4247 u79 79)⟩,⟨⟨Z941,Z6080,Z941,Z941⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R Z7772 u104 104),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,Z3320,(R Z4699 u112 112)⟩,⟨⟨Z1164,Z6432,Z1164,Z1164⟩,(R u113 Z2551 113),Z3542,(R (R Z4894 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5222 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z6536,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,(R u113 Z2604 113),Z3639⟩,⟨⟨(R Z244 u101 101),(R Z5449 u112 112),(R Z244 u101 101),(R Z244 u101 101)⟩,⟨(R u29 Z1470 29),Z7082,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R (R Z2862 u24 24) u64 64),Z3878⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5702,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z2050,(R Z7513 u92 92),Z2050,Z2050⟩,Z3041,Z4374⟩,⟨⟨Z998,(R Z6192 u92 92),Z998,Z998⟩,(R u45 (R u14 Z2339 14) 45),Z3393,(R Z4785 u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5293 u79 79) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1310,(R Z6612 u104 104),Z1310,Z1310⟩,(R Z2654 u36 36),Z3722⟩,⟨⟨Z314,Z5503,Z314,Z314⟩,⟨Z1659,(R (R Z7120 u92 92) u104 104),Z1659,Z1659⟩,Z2946,(R Z4002 u72 72)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5866 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z2183 u108 108),Z7554,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u44 Z3068 44),(R Z4452 u112 112)⟩,⟨⟨(R u29 Z1044 29),Z6284,(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u49 Z2499 49),Z3456,(R Z4811 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5333,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1353,(R (R Z6763 u64 64) u128 128),Z1353,Z1353⟩,Z2745,Z3771⟩,⟨⟨(R u65 Z440 65),(R Z5567 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1765,Z7213,Z1765,Z1765⟩,Z2982,(R Z4192 u79 79)⟩,⟨⟨Z908,Z6008,Z908,Z908⟩,⟨(R Z2238 u108 108),(R (R (R Z7704 u64 64) u92 92) u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3183 u61 61),Z4660⟩,⟨⟨(R Z1118 u24 24),(R (R Z6400 u64 64) u128 128),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R u113 Z2521 113),Z3512,(R (R Z4844 u72 72) u112 112)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5410 u112 112),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1400,Z6895,Z1400,Z1400⟩,(R u63 Z2789 63),Z3841⟩,⟨⟨Z505,Z5634,Z505,Z505⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z7318,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,Z2998,Z4262⟩,⟨⟨Z959,(R (R Z6098 u64 64) u128 128),Z959,Z959⟩,⟨(R u109 Z2313 109),(R Z7806 u104 104),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3325,(R Z4704 u112 112)⟩,⟨⟨(R (R Z1172 u24 24) u31 31),(R (R Z6446 u64 64) u128 128),(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,(R u113 Z2555 113),Z3575,(R Z4899 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z5204 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1180 88),(R Z6500 u92 92),(R u88 Z1180 88),(R u88 Z1180 88)⟩,(R u49 Z2576 49),Z3589⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z5425,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z6970 u64 64) u128 128),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,(R Z2810 u39 39),Z3855⟩,⟨⟨Z530,(R Z5645 u112 112),Z530,Z530⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R (R Z7352 u64 64) u92 92) u128 128),(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,(R u63 Z3011 63),Z4298⟩,⟨⟨Z980,(R Z6138 u104 104),Z980,Z980⟩,⟨(R u109 Z2320 109),(R (R Z7848 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3337,Z4724⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5231 u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1254,Z6564,Z1254,Z1254⟩,(R u113 Z2615 113),Z3647⟩,⟨⟨(R u14 Z261 14),(R Z5489 u112 112),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u93 Z1495 93),Z7089,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u88 Z2879 88),Z3883⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5844 u112 112),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u45 Z2084 45),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3049,(R Z4403 u112 112)⟩,⟨⟨Z1009,(R (R Z6232 u64 64) u128 128),Z1009,Z1009⟩,(R u45 Z2383 45),Z3418,(R Z4795 u72 72)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5299 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1321,Z6674,Z1321,Z1321⟩,(R u100 Z2671 100),Z3735⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z5515,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7148 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2959,(R Z4028 u72 72)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5968,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2189,(R (R Z7580 u92 92) u104 104),Z2189,Z2189⟩,(R (R (R Z3101 u92 92) u108 108) u128 128),(R Z4495 u112 112)⟩,⟨⟨Z1065,Z6362,Z1065,Z1065⟩,(R u113 Z2509 113),Z3464,(R Z4822 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5358 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1360,Z6809,Z1360,Z1360⟩,(R u102 Z2768 102),Z3797⟩,⟨⟨(R u14 Z465 14),Z5573,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z7268 u104 104),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,Z2987,(R Z4226 u79 79)⟩,⟨⟨Z927,(R (R Z6028 u64 64) u128 128),Z927,Z927⟩,⟨(R u44 Z2245 44),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4675 u112 112)⟩,⟨⟨(R u88 Z1133 88),Z6414,(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u49 Z2526 49),Z3528,(R Z4885 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5209 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1193,(R Z6516 u92 92),Z1193,Z1193⟩,(R u49 Z2586 49),Z3595⟩,⟨⟨Z194,Z5429,Z194,Z194⟩,⟨Z1417,Z7039,Z1417,Z1417⟩,(R u103 Z2832 103),Z3866⟩,⟨⟨(R u76 Z542 76),Z5689,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u102 (R Z1975 u101 101) 102),(R Z7490 u92 92),(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,(R u63 Z3018 63),Z4341⟩,⟨⟨Z986,(R (R Z6166 u64 64) u128 128),Z986,Z986⟩,(R u109 (R Z2328 u101 101) 109),Z3357,(R (R Z4771 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5242 u79 79) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1281 93),Z6582,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2639,Z3668⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5494 u112 112),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),Z7097,(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,(R u49 Z2908 49),(R (R Z3982 u72 72) u79 79)⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),(R Z5853 u112 112),(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u109 Z2121 109),(R (R Z7530 u64 64) u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3054,Z4412⟩,⟨⟨(R u88 Z1021 88),(R Z6250 u92 92),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u45 Z2395 45),Z3427,(R Z4800 u72 72)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5304 u79 79) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1328,Z6704,Z1328,Z1328⟩,(R u49 Z2682 49),Z3756⟩,⟨⟨Z366,Z5519,Z366,Z366⟩,⟨(R (R Z1734 u36 36) u38 38),Z7174,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,Z2965,(R (R Z4032 u72 72) u112 112)⟩,⟨⟨Z896,(R Z5986 u92 92),Z896,Z896⟩,⟨(R u44 Z2199 44),(R (R (R Z7611 u64 64) u104 104) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u109 (R u93 Z3141 93) 109),Z4650⟩,⟨⟨(R u93 Z1083 93),(R Z6372 u104 104),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u113 Z2513 113),Z3495,(R Z4832 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5399,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1370,(R (R (R Z6838 u64 64) u92 92) u128 128),Z1370,Z1370⟩,(R u102 Z2774 102),Z3818⟩,⟨⟨(R Z483 u12 12),(R Z5578 u112 112),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u103 Z1808 103),Z7310,(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2991,(R Z4238 u79 79)⟩,⟨⟨Z933,Z6068,Z933,Z933⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63),Z4683⟩,⟨⟨(R Z1146 u94 94),Z6426,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u49 Z2532 49),Z3536,(R Z4890 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5218 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1231 88),(R Z6528 u92 92),(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u49 Z2591 49),Z3632⟩,⟨⟨(R u65 Z221 65),Z5440,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1437 u12 12),Z7054,(R Z1437 u12 12),(R Z1437 u12 12)⟩,Z2843,Z3875⟩,⟨⟨(R Z564 u79 79),(R Z5698 u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R u103 (R Z2026 u101 101) 103) u104 104),Z7496,(R (R u103 (R Z2026 u101 101) 103) u104 104),(R (R u103 (R Z2026 u101 101) 103) u104 104)⟩,Z3033,(R Z4351 u112 112)⟩,⟨⟨Z992,Z6182,Z992,Z992⟩,(R u45 (R u14 Z2333 14) 45),Z3380,(R (R Z4780 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5253 u79 79) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1304,(R (R Z6600 u64 64) u128 128),Z1304,Z1304⟩,(R Z2651 u36 36),Z3691⟩,⟨⟨Z305,(R Z5499 u112 112),Z305,Z305⟩,⟨(R u29 (R u14 Z1508 14) 29),Z7105,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R u113 Z2928 113),(R Z3994 u72 72)⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z5858,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨(R u44 Z2150 44),(R (R Z7538 u64 64) u128 128),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u44 Z3062 44),Z4447⟩,⟨⟨Z1031,Z6270,Z1031,Z1031⟩,(R (R Z2459 u16 16) u64 64),Z3452,(R (R Z4808 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5310 u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1341,Z6735,Z1341,Z1341⟩,Z2734,Z3763⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5529,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z7209,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,Z2976,(R Z4043 u72 72)⟩,⟨⟨Z901,Z5996,Z901,Z901⟩,⟨Z2235,(R (R Z7632 u64 64) u128 128),Z2235,Z2235⟩,(R (R Z3180 u61 61) u64 64),(R Z4656 u112 112)⟩,⟨⟨Z1114,Z6386,Z1114,Z1114⟩,(R u113 Z2517 113),Z3505,(R Z4836 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5405,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,Z6888,Z1380,Z1380⟩,(R u102 Z2780 102),Z3830⟩,⟨⟨(R u76 Z499 76),Z5584,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u100 Z1854 100),Z7315,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2995,Z4254⟩,⟨⟨Z944,Z6082,Z944,Z944⟩,⟨(R u45 Z2297 45),(R Z7774 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3321,(R Z4700 u112 112)⟩,⟨⟨Z1167,Z6436,Z1167,Z1167⟩,(R u113 Z2552 113),Z3563,(R (R Z4895 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5223 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1240 88),(R Z6540 u104 104),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u113 Z2605 113),Z3641⟩,⟨⟨Z247,Z5450,Z247,Z247⟩,⟨(R u29 Z1477 29),(R Z7084 u92 92),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R (R Z2866 u24 24) u64 64),Z3879⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z5703,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z2051 u36 36) u38 38) u39 39),(R Z7516 u92 92),(R (R (R Z2051 u36 36) u38 38) u39 39),(R (R (R Z2051 u36 36) u38 38) u39 39)⟩,Z3045,Z4396⟩,⟨⟨Z999,(R Z6204 u104 104),Z999,Z999⟩,(R u109 (R u102 Z2360 102) 109),Z3395,(R Z4787 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5294 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1311,Z6654,Z1311,Z1311⟩,Z2659,Z3726⟩,⟨⟨Z317,Z5504,Z317,Z317⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7122 u92 92),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2950,(R Z4021 u72 72)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5869,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z2184 u108 108),Z7555,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u44 Z3072 44),Z4463⟩,⟨⟨(R u29 Z1050 29),Z6288,(R u29 Z1050 29),(R u29 Z1050 29)⟩,(R u49 Z2505 49),Z3458,(R Z4813 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5334,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1354 u92 92) u94 94),Z6766,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,Z2749,Z3773⟩,⟨⟨(R u65 Z446 65),Z5568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z7214 u64 64) u128 128),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,Z2983,(R Z4194 u79 79)⟩,⟨⟨Z920,Z6010,Z920,Z920⟩,⟨(R Z2239 u108 108),(R (R Z7706 u92 92) u104 104),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3206 u94 94) u128 128),Z4663⟩,⟨⟨(R Z1119 u24 24),(R Z6406 u92 92),(R Z1119 u24 24),(R Z1119 u24 24)⟩,Z2522,Z3521,(R Z4845 u72 72)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5413,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1401,(R (R Z6916 u64 64) u128 128),Z1401,Z1401⟩,(R u63 Z2792 63),Z3842⟩,⟨⟨(R Z510 u78 78),(R Z5638 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z7323,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,Z2999,(R Z4293 u112 112)⟩,⟨⟨Z960,Z6118,Z960,Z960⟩,⟨(R u109 Z2314 109),(R Z7813 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3326,Z4712⟩,⟨⟨(R (R Z1173 u24 24) u31 31),(R (R Z6448 u64 64) u128 128),(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,(R u113 Z2556 113),Z3581,(R Z4901 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19538 ok19538)
