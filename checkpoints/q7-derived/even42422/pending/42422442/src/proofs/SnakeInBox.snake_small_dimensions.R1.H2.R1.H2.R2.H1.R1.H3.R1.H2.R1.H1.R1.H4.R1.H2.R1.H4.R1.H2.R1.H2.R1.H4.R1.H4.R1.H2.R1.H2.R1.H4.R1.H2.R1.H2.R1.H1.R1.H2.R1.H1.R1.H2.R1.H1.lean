import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s28005 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 878307490117713936) (lf 286739) (lf 286739)) (node (lf 15637749897) (lf 7822239221555506102288) (lf 15637749897) (lf 15637749897)) (node (lf 16040681671) (lf 900825486107148352) (lf 16040681671) (lf 16040681671)) (lf 134706483601589)) (node (node (lf 9731907719) (lf 1116999921515298860) (lf 9731907719) (lf 9731907719)) (node (lf 12282405043) (lf 8264952085320225423400) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 6051171642093026263048) (lf 778323) (lf 778323)) (lf 208915598835772)) (node (node (lf 14026940559) (lf 900825483422728227) (lf 14026940559) (lf 14026940559)) (node (lf 417835) (lf 9371810775139363586092) (lf 417835) (lf 417835)) (node (lf 15906709733) (lf 91269531746326) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 319523) (lf 1144037459110920227) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 1144009971320356910) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930605) (lf 2015350) (lf 68727060930605) (lf 68727060930605)) (lf 3408225))) (node (node (node (lf 7158066364012550996100) (lf 1116982327450206224) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 8265042144118633463824) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 9150593972437638709312) (lf 53331750363153) (lf 53331750363153)) (lf 9298276040562678857908)) (node (node (lf 13624270987) (lf 954870335063883822) (lf 13624270987) (lf 13624270987)) (node (lf 134702322573477) (lf 954855487496159272) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510338135) (lf 1114120) (lf 6510338135) (lf 6510338135)) (lf 140204243140798)) (node (node (lf 1220629) (lf 105560633008192) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9371954890327439704108) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 1343524) (lf 7986798631) (lf 7986798631)) (lf 3457327)) (node (node (lf 99517413531813) (lf 1144052856904466556) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 9371810779537410097204) (lf 57729259986953) (lf 57729259986953)) (lf 62129856897071) (lf 3285391))) (node (node (node (lf 11074183301) (lf 819747502097350696) (lf 11074183301) (lf 11074183301)) (node (lf 61026049777679) (lf 1008885488885170192) (lf 61026049777679) (lf 61026049777679)) (node (lf 46734814781461) (lf 1117002666804641864) (lf 46734814781461) (lf 46734814781461)) (lf 140204444672215)) (node (node (lf 79174300680324) (lf 864790088797028387) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424633258007) (lf 7379481350381815316524) (lf 65424633258007) (lf 65424633258007)) (node (lf 23623114832) (lf 114358605185036) (lf 23623114832) (lf 23623114832)) (lf 3178761)) (node (node (lf 5838659603) (lf 1135017065582231619) (lf 5838659603) (lf 5838659603)) (node (lf 17114325167) (lf 9150404811357684154414) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642281) (lf 135251071254566) (lf 66528037642281) (lf 66528037642281)) (lf 3408193)) (node (node (lf 88859811084653856798556166) (lf 6715389541134645952528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035209) (lf 9371954894725486215220) (lf 128107132035209) (lf 128107132035209)) (lf 1657386792662171728) (lf 3219847))) (node (node (node (lf 13355786375) (lf 878297596391964716) (lf 13355786375) (lf 13355786375)) (node (lf 12953444525) (lf 774711502401011752) (lf 12953444525) (lf 12953444525)) (node (lf 65426781003799) (lf 9298167937122211463254) (lf 65426781003799) (lf 65426781003799)) (lf 9372063017957162926262)) (node (node (lf 11745222791) (lf 864791188308672547) (lf 11745222791) (lf 11745222791)) (node (lf 3691421737) (lf 9371756731943835041836) (lf 3691421737) (lf 3691421737)) (node (lf 1990891) (lf 135249460641806) (lf 1990891) (lf 1990891)) (lf 3277079)) (node (node (lf 10067542152) (lf 117655261069347) (lf 10067542152) (lf 10067542152)) (node (lf 46734143692805) (lf 7896161322331974303790) (lf 46734143692805) (lf 46734143692805)) (node (lf 1117020815994978472) (lf 8707800060372300988486) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3490125)) (node (node (lf 2751782921) (lf 8264925050528321617936) (lf 2751782921) (lf 2751782921)) (node (lf 7315480589) (lf 9298059833138968330294) (lf 7315480589) (lf 7315480589)) (lf 68727329415253) (lf 756694357259911184)))) (node (node (node (node (lf 1204357) (lf 963849490866135056) (lf 1204357) (lf 1204357)) (node (lf 7181017131) (lf 9150404794865009737744) (lf 7181017131) (lf 7181017131)) (node (lf 1071971074081079438) (lf 7896161332227578953792) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 136905641205973)) (node (node (lf 11342520453) (lf 1144021519279570988) (lf 11342520453) (lf 11342520453)) (node (lf 16308953267) (lf 7084369471799921393704) (lf 16308953267) (lf 16308953267)) (node (lf 1827037) (lf 90169080578056) (lf 1827037) (lf 1827037)) (lf 16980541676)) (node (node (lf 14026940557) (lf 954868679756480547) (lf 14026940557) (lf 14026940557)) (node (lf 1466539) (lf 8265096202707324796972) (lf 1466539) (lf 1466539)) (node (lf 16443613413) (lf 114359276273686) (lf 16443613413) (lf 16443613413)) (lf 3260711)) (node (node (lf 1368227) (lf 136352529055856) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 7084369478396991160372) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389500973) (lf 134156257230956) (lf 8389500973) (lf 8389500973)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 1134996725959720976) (lf 4630585349) (lf 4630585349)) (node (lf 11068532865973856059404) (lf 9371846788543219826704) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14027399313) (lf 1135012667536048192) (lf 14027399313) (lf 14027399313)) (lf 69827109511255)) (node (node (lf 3020005387) (lf 1008901984982138926) (lf 3020005387) (lf 3020005387)) (node (lf 134152566751396) (lf 963862686750916648) (lf 134152566751396) (lf 134152566751396)) (node (lf 778327) (lf 134149546344456) (lf 778327) (lf 778327)) (lf 3195139)) (node (node (lf 5704425477) (lf 1135012670153392192) (lf 5704425477) (lf 5704425477)) (node (lf 8523358271) (lf 9372062976718496792620) (lf 8523358271) (lf 8523358271)) (node (lf 15638257863) (lf 8560172046994641551398) (lf 15638257863) (lf 15638257863)) (lf 3424567)) (node (node (lf 99517413499013) (lf 6715371526736136437776) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 9298059832039456702516) (lf 57729796874249) (lf 57729796874249)) (lf 17114718443) (lf 3482023))) (node (node (node (lf 1006706695) (lf 963877533915988008) (lf 1006706695) (lf 1006706695)) (node (lf 11142328850567594852366) (lf 1116971880479064080) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1531270608053633044) (lf 963886876006727764) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136905775308983)) (node (node (lf 94567664820356) (lf 954862087988478004) (lf 94567664820356) (lf 94567664820356)) (node (lf 135801968418983) (lf 783720900679024684) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 1146892) (lf 942181) (lf 942181)) (lf 3211535)) (node (node (lf 5838921751) (lf 963886881576763476) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 7822284274044454305838) (lf 1597507) (lf 1597507)) (node (lf 108807456308923179341512744) (lf 8707800059272789360708) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522881)) (node (node (lf 100616656707719) (lf 7895981161854204739600) (lf 100616656707719) (lf 100616656707719)) (node (lf 1044949476249747592) (lf 9298276004821570879540) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7986913395) (lf 3441021))) (node (node (node (lf 11208417415) (lf 864785690750451747) (lf 11208417415) (lf 11208417415)) (node (lf 12953444497) (lf 6715398561528040243240) (lf 12953444497) (lf 12953444497)) (node (lf 12618104422856248672278) (lf 1144031961552912470) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8121147497)) (node (node (lf 44531361898509) (lf 954863187500105782) (lf 44531361898509) (lf 44531361898509)) (node (lf 8120623145) (lf 8264961094718503436332) (lf 8120623145) (lf 8120623145)) (node (lf 1990819) (lf 7231871355800711905300) (lf 1990819) (lf 1990819)) (lf 3440925)) (node (node (lf 19059408908) (lf 1135024766928781398) (lf 19059408908) (lf 19059408908)) (node (lf 117111478853765) (lf 9371900848231422787630) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040960235) (lf 127556637229126) (lf 16040960235) (lf 16040960235)) (lf 3424597)) (node (node (lf 7046766629) (lf 9371729694952907980816) (lf 7046766629) (lf 7046766629)) (node (lf 7315431437) (lf 9298122883533751631926) (lf 7315431437) (lf 7315431437)) (lf 66528306044981) (lf 878296495001272336)))) (node (node (node (node (lf 1204359) (lf 1008895936393117712) (lf 1204359) (lf 1204359)) (node (lf 11745468587) (lf 7822284257551779889168) (lf 11745468587) (lf 11745468587)) (node (lf 1712209) (lf 9298113881832055013440) (lf 1712209) (lf 1712209)) (lf 139104664461493)) (node (node (lf 13490266249) (lf 819750800632234030) (lf 13490266249) (lf 13490266249)) (node (lf 3557187605) (lf 7896071247040891846696) (lf 3557187605) (lf 3557187605)) (node (lf 1827019) (lf 107761266884616) (lf 1827019) (lf 1827019)) (lf 2089087)) (node (node (lf 14026940553) (lf 963875884313002048) (lf 14026940553) (lf 14026940553)) (node (lf 532541) (lf 8265105209906579554348) (lf 532541) (lf 532541)) (node (lf 16443547813) (lf 1228822) (lf 16443547813) (lf 16443547813)) (lf 3309867)) (node (node (lf 29140078370853) (lf 139651063988336) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777927) (lf 9297978767246163886132) (lf 15503777927) (lf 15503777927)) (lf 1135037413930598572) (lf 3260771))) (node (node (node (lf 4630683653) (lf 1144003925214478352) (lf 4630683653) (lf 4630683653)) (node (lf 15906218155) (lf 9150539902853831098384) (lf 15906218155) (lf 15906218155)) (node (lf 5839167571) (lf 9372081002112122585152) (lf 5839167571) (lf 5839167571)) (lf 69826975162455)) (node (node (lf 139277) (lf 107214061568046) (lf 139277) (lf 139277)) (node (lf 1499191) (lf 9298167911833444024360) (lf 1499191) (lf 1499191)) (node (lf 17114603743) (lf 8707601870102859120652) (lf 17114603743) (lf 17114603743)) (lf 3293443)) (node (node (lf 14295408787) (lf 1144019869408149568) (lf 14295408787) (lf 14295408787)) (node (lf 516143) (lf 7896017207143898185774) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 114360350015526) (lf 16040911015) (lf 16040911015)) (lf 3326265)) (node (node (lf 6641602578041397330052) (lf 7895963147455695224848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 114912455614661) (lf 9298113875234985246772) (lf 114912455614661) (lf 114912455614661)) (lf 140203773452463) (lf 3277173))) (node (node (node (lf 2617368583) (lf 1008913530189774888) (lf 2617368583) (lf 2617368583)) (node (lf 16040452267) (lf 9372062961325334003728) (lf 16040452267) (lf 16040452267)) (node (lf 134705007206597) (lf 9371954912317672259668) (lf 134705007206597) (lf 134705007206597)) (lf 140204310323415)) (node (node (lf 3154255887) (lf 1008913530995081268) (lf 3154255887) (lf 3154255887)) (node (lf 135801968320663) (lf 7084360466799689891884) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925349) (lf 82472901722126) (lf 1925349) (lf 1925349)) (lf 3408145)) (node (node (lf 12282159239) (lf 116561319690324) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 9150449847353957941294) (lf 680003) (lf 680003)) (node (lf 136904835899593) (lf 134153572876356) (lf 136904835899593) (lf 136904835899593)) (lf 3260743)) (node (node (lf 8486322024707362447522) (lf 9297933711458680799248) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614411) (lf 7896071254737473241142) (lf 614411) (lf 614411)) (lf 16443662547) (lf 3359103))) (node (node (node (lf 22541129293831) (lf 963864889196724268) (lf 22541129293831) (lf 22541129293831)) (node (lf 12953395345) (lf 8264925063722461151272) (lf 12953395345) (lf 12953395345)) (node (lf 135804653068487) (lf 1144037459111051360) (lf 135804653068487) (lf 135804653068487)) (lf 136905708437736)) (node (node (lf 10035389073414974177288) (lf 1008906378532118582) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120705065) (lf 9371765739143089799212) (lf 8120705065) (lf 8120705065)) (node (lf 7852597349) (lf 108861583835156) (lf 7852597349) (lf 7852597349)) (lf 3359007)) (node (node (lf 157236471513102) (lf 123152819290179) (lf 157236471513102) (lf 157236471513102)) (node (lf 1026930679425286276) (lf 9298122879135705120814) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071986469458493610) (lf 1704016) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3424599)) (node (node (lf 92919941079177) (lf 7896017190651223769104) (lf 92919941079177) (lf 92919941079177)) (node (lf 1495254454881517580) (lf 9371954895824997842998) (lf 1495254454881517580) (lf 1495254454881517580)) (lf 112434676557187077582258228) (lf 810727101253836816)))) (node (node (node (node (lf 1335435) (lf 89619862257680) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 9298023783451228373008) (lf 15772016811) (lf 15772016811)) (node (lf 7584096337) (lf 9150548936441364922432) (lf 7584096337) (lf 7584096337)) (lf 9298276040563618513076)) (node (node (lf 5033287691) (lf 864786796906020910) (lf 5033287691) (lf 5033287691)) (node (lf 7852171285) (lf 9298023796645367906344) (lf 7852171285) (lf 7852171285)) (node (lf 16980386013) (lf 114358336749576) (lf 16980386013) (lf 16980386013)) (lf 14093884494345342271550)) (node (node (lf 10109185075051545919507) (lf 1008911876090257472) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 8389107765) (lf 9371909854331165917228) (lf 8389107765) (lf 8389107765)) (node (lf 7047274567) (lf 108862657576996) (lf 7047274567) (lf 7047274567)) (lf 3457325)) (node (node (lf 88253503491431971867082756) (lf 1144050655733727352) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 8265006135112823734324) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 3309929))) (node (node (node (lf 11074084997) (lf 878296496611885096) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 963849492611383312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16309215443) (lf 1008916275210747976) (lf 16309215443) (lf 16309215443)) (lf 140204444672243)) (node (node (lf 368653) (lf 1135002771931029550) (lf 368653) (lf 368653)) (node (lf 3691307031) (lf 1144006672785473576) (lf 3691307031) (lf 3691307031)) (node (lf 1843297) (lf 107761535320076) (lf 1843297) (lf 1843297)) (lf 3482023)) (node (node (lf 117110136283269) (lf 963880284506996808) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575599) (lf 7822239238048180518958) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 129753513033766) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 1368103) (lf 9297915697060171284496) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 9298122882434240004148) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946257) (lf 3342711))) (node (node (node (lf 4765048839) (lf 1135014319756378152) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 7084324435803647606824) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269653364884) (lf 9298276022413756923988) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9372063017957968363734)) (node (node (lf 9731956875) (lf 1135006073083625524) (lf 9731956875) (lf 9731956875)) (node (lf 1107986125593821334) (lf 8264952087519248678956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925351) (lf 114358739402766) (lf 1925351) (lf 1925351)) (lf 3358995)) (node (node (lf 963870385950048390) (lf 1144030866671910996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1728707) (lf 8265042160611307880494) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425608) (lf 130855037943876) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457353)) (node (node (lf 1384489) (lf 7084333429808762830864) (lf 1384489) (lf 1384489)) (node (lf 5436432453) (lf 9298023804341949300790) (lf 5436432453) (lf 5436432453)) (lf 1108019665060905138) (lf 3473791))) (node (node (node (lf 9740061023700435124228) (lf 1008913530458210348) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 105564660367504) (lf 9371729708147047514152) (lf 105564660367504) (lf 105564660367504)) (node (lf 1108007568553951382) (lf 1135043453861691504) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16712106216)) (node (node (lf 79724190736521) (lf 1135007172595253302) (lf 79724190736521) (lf 79724190736521)) (node (lf 1405189058732654632) (lf 8265006130714777223212) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 7315693637) (lf 1212436) (lf 7315693637) (lf 7315693637)) (lf 3490079)) (node (node (lf 1843393) (lf 1135030259721961507) (lf 1843393) (lf 1843393)) (node (lf 56630687899719) (lf 9298167915131978907694) (lf 56630687899719) (lf 56630687899719)) (node (lf 8389501035) (lf 1900648) (lf 8389501035) (lf 8389501035)) (lf 3490139)) (node (node (lf 128104447402121) (lf 9297969740255699828752) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040730823) (lf 9372080996614564446262) (lf 16040730823) (lf 16040730823)) (lf 136905641320661) (lf 819734301515366416))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900827137522073616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7896026197850478526480) (lf 1400875) (lf 1400875)) (node (lf 16040648847) (lf 9150485886046581620800) (lf 16040648847) (lf 16040648847)) (lf 139104933028069)) (node (node (lf 11342520455) (lf 1135001672419213347) (lf 11342520455) (lf 11342520455)) (node (lf 12148170899) (lf 810740299420041256) (lf 12148170899) (lf 12148170899)) (node (lf 778315) (lf 8559928836122088685576) (lf 778315) (lf 778315)) (lf 208915598770236)) (node (node (lf 9731940489) (lf 900825489529700416) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371881738282) (lf 900814490990870572) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 16443580645) (lf 7674728322658879438870) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 352291) (lf 1144037461594194016) (lf 352291) (lf 352291)) (node (lf 14430052551) (lf 9298276001523035996206) (lf 14430052551) (lf 14430052551)) (node (lf 7584194605) (lf 130857453863016) (lf 7584194605) (lf 7584194605)) (lf 3440993))) (node (node (node (lf 1089541) (lf 1116971880478695440) (lf 1089541) (lf 1089541)) (node (lf 11068316684945203691532) (lf 900799097828081680) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62127843385361) (lf 9298167925027583557696) (lf 62127843385361) (lf 62127843385361)) (lf 2023543)) (node (node (lf 909820592747806859) (lf 963865983540641827) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 134702322573461) (lf 9150539916047970631720) (lf 134702322573461) (lf 134702322573461)) (node (lf 8523620447) (lf 127552476479496) (lf 8523620447) (lf 8523620447)) (lf 140203706269886)) (node (node (lf 3556941843) (lf 107215269527616) (lf 3556941843) (lf 3556941843)) (node (lf 4362592311) (lf 1116987273641852972) (lf 4362592311) (lf 4362592311)) (node (lf 6912794663) (lf 127554355527716) (lf 6912794663) (lf 6912794663)) (lf 3506479)) (node (node (lf 125905692598437) (lf 6346436645261274316816) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 7896107282434980642868) (lf 57729796874309) (lf 57729796874309)) (lf 69826572574767) (lf 3375473))) (node (node (node (lf 13221666949) (lf 864783498371137576) (lf 13221666949) (lf 13221666949)) (node (lf 11142112669538808283150) (lf 9150593946049359642640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 1135017065582559304) (lf 64327135158293) (lf 64327135158293)) (lf 140204444672183)) (node (node (lf 774698310208405636) (lf 864790095440904244) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65424633159703) (lf 7822203208151649861676) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101321425) (lf 127552744914956) (lf 15101321425) (lf 15101321425)) (lf 3211529)) (node (node (lf 47832446984211) (lf 1135017070347386952) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581121) (lf 9297978763947629002798) (lf 1581121) (lf 1581121)) (node (lf 62129453998121) (lf 108864805060676) (lf 62129453998121) (lf 62129453998121)) (lf 3440961)) (node (node (lf 88859811120682653817520134) (lf 7084324422609508073488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044949476249747652) (lf 1116991671688364084) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1657386792662138960) (lf 3375485))) (node (node (node (lf 10134610055) (lf 810742501865848876) (lf 10134610055) (lf 10134610055)) (node (lf 11745468561) (lf 9150359772062875484200) (lf 11745468561) (lf 11745468561)) (node (lf 65426780905495) (lf 9371954913417183887446) (lf 65426780905495) (lf 65426780905495)) (lf 9372058511608756486326)) (node (node (lf 783705509597364358) (lf 864791194952532022) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8120623157) (lf 7084369473998944649260) (lf 8120623157) (lf 8120623157)) (node (lf 1925315) (lf 82473304375316) (lf 1925315) (lf 1925315)) (lf 3326231)) (node (node (lf 156134677839884) (lf 117660831318102) (lf 156134677839884) (lf 156134677839884)) (node (lf 6778691653) (lf 8265096203806836424750) (lf 6778691653) (lf 6778691653)) (node (lf 7449976939) (lf 127556637229126) (lf 7449976939) (lf 7449976939)) (lf 3539277)) (node (node (lf 7046766631) (lf 783705507516235792) (lf 7046766631) (lf 7046766631)) (node (lf 7315529797) (lf 954863184077553718) (lf 7315529797) (lf 7315529797)) (lf 68727329415221) (lf 878294295977984016)))) (node (node (node (node (lf 1335429) (lf 963849490866397200) (lf 1335429) (lf 1335429)) (node (lf 3154468875) (lf 9297978747454954586128) (lf 3154468875) (lf 3154468875)) (node (lf 1071978771065159822) (lf 8265096213702441074752) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 136905641205941)) (node (node (lf 13490004101) (lf 810743601377476654) (lf 13490004101) (lf 13490004101)) (node (lf 8929043885775664726162) (lf 8264961092519480180776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810643) (lf 90169080578056) (lf 1810643) (lf 1810643)) (lf 16980541660)) (node (node (lf 14026940557) (lf 954868685058244672) (lf 14026940557) (lf 14026940557)) (node (lf 12752142506) (lf 954857686519414828) (lf 12752142506) (lf 12752142506)) (node (lf 15906676933) (lf 127553416003606) (lf 15906676933) (lf 15906676933)) (lf 3309863)) (node (node (lf 1400995) (lf 138549404860528) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 7379517383576880857140) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639725) (lf 135255903092846) (lf 139104127639725) (lf 139104127639725)) (lf 3539297))) (node (node (node (lf 1409392645) (lf 1134986279256612880) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856010252) (lf 7896161305839299887120) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 15101206673) (lf 1144019866925006912) (lf 15101206673) (lf 15101206673)) (lf 69827109511223)) (node (node (lf 106507) (lf 1008901980485607470) (lf 106507) (lf 106507)) (node (lf 134152566751380) (lf 9298122875837170237480) (lf 134152566751380) (lf 134152566751380)) (node (lf 1040479) (lf 78074720927756) (lf 1040479) (lf 1040479)) (lf 3219847)) (node (node (lf 5704687637) (lf 1135012667535679552) (lf 5704687637) (lf 5704687637)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 15638257831) (lf 107763280150566) (lf 15638257831) (lf 15638257831)) (lf 3178809)) (node (node (lf 125906229502117) (lf 7084306408210998558736) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532530700077023300) (lf 9371846808334429126708) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 140203773485231) (lf 3539313))) (node (node (node (lf 1543577607) (lf 1008898681950502947) (lf 1543577607) (lf 1543577607)) (node (lf 11142328850567594819598) (lf 1134986279256981520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1531287650685304852) (lf 1008922872280514644) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 140204310421719)) (node (node (lf 1171471) (lf 963869287243235380) (lf 1171471) (lf 1171471)) (node (lf 135801968418967) (lf 9150368781461153497132) (lf 135801968418967) (lf 135801968418967)) (node (lf 942183) (lf 127552744914956) (lf 942183) (lf 942183)) (lf 3244303)) (node (node (lf 10256777044238822162438) (lf 1008922871206674499) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 565315) (lf 7896071250339426730030) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 114362363281476) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3547567)) (node (node (lf 100617059360903) (lf 8264916043329066860560) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249731208) (lf 9372080995515052818484) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986896947) (lf 3473789))) (node (node (node (lf 13355901063) (lf 864785697394393132) (lf 13355901063) (lf 13355901063)) (node (lf 12953428137) (lf 7379481348182792060968) (lf 12953428137) (lf 12953428137)) (node (lf 103367511432038389123694614) (lf 9372081014206750490710) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8121131113)) (node (node (lf 44531361898505) (lf 963870386754863158) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362510377) (lf 819749697698054188) (lf 4362510377) (lf 4362510377)) (node (lf 8929278100447367282850) (lf 91269397528596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3473693)) (node (node (lf 156134677839884) (lf 1144031966183538774) (lf 156134677839884) (lf 156134677839884)) (node (lf 125907571875973) (lf 8265105211006091182126) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906726091) (lf 127557308317776) (lf 15906726091) (lf 15906726091)) (lf 3539285)) (node (node (lf 57727112224777) (lf 7084360451406527102992) (lf 57727112224777) (lf 57727112224777)) (node (lf 1495254455284219972) (lf 1008906379606097974) (lf 1495254455284219972) (lf 1495254455284219972)) (lf 66528305913909) (lf 783705503086960656)))) (node (node (node (node (lf 1335431) (lf 1008885487811190800) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 7896071233846752313360) (lf 11611234443) (lf 11611234443)) (node (lf 6510223433) (lf 9371900858127027437632) (lf 6510223433) (lf 6510223433)) (lf 139104664330421)) (node (node (lf 7379454313395251101828) (lf 819750794189783086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7852171315) (lf 8265006128515753967656) (lf 7852171315) (lf 7852171315)) (node (lf 1728715) (lf 107761266884616) (lf 1728715) (lf 1728715)) (lf 1720444884563640414)) (node (node (lf 1712273) (lf 963875879145463872) (lf 1712273) (lf 1712273)) (node (lf 8389140541) (lf 963864885774172204) (lf 8389140541) (lf 8389140541)) (node (lf 15369543845) (lf 91270471270436) (lf 15369543845) (lf 15369543845)) (lf 3326251)) (node (node (lf 24741763391493) (lf 1135043456478969976) (lf 24741763391493) (lf 24741763391493)) (node (lf 8486466154191170060422) (lf 7379562419573154644020) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307833233580) (lf 3309923))) (node (node (node (lf 4630814725) (lf 1143993478645571600) (lf 4630814725) (lf 4630814725)) (node (lf 11611185293) (lf 9298113855443775946768) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 954873079682203720) (lf 14430150867) (lf 14430150867)) (lf 69826975031351)) (node (node (lf 3020038157) (lf 1116988373152940067) (lf 3020038157) (lf 3020038157)) (node (lf 3691405351) (lf 9371954888128416448552) (lf 3691405351) (lf 3691405351)) (node (lf 1827031) (lf 90169349013516) (lf 1827031) (lf 1827031)) (lf 3326211)) (node (node (lf 12147925125) (lf 1144019866924638272) (lf 12147925125) (lf 12147925125)) (node (lf 8523341871) (lf 8264952088618760306734) (lf 8523341871) (lf 8523341871)) (node (lf 16577781959) (lf 8707800042780114944038) (lf 16577781959) (lf 16577781959)) (lf 3359035)) (node (node (lf 8412526040113757855906) (lf 8264898028930557345808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 110514274869385) (lf 8265105214304626065460) (lf 110514274869385) (lf 110514274869385)) (lf 16040911023) (lf 3211639))) (node (node (node (lf 4764852231) (lf 92369916395560) (lf 4764852231) (lf 4764852231)) (node (lf 12819226791) (lf 9372080975723843518480) (lf 12819226791) (lf 12819226791)) (node (lf 134704470204565) (lf 1117009263874408532) (lf 134704470204565) (lf 134704470204565)) (lf 140204310323383)) (node (node (lf 3154239499) (lf 98963563118627) (lf 3154239499) (lf 3154239499)) (node (lf 855784546461073558) (lf 7379508371979579588652) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1990885) (lf 8560027918612425900046) (lf 1990885) (lf 1990885)) (lf 3440913)) (node (node (lf 14429642887) (lf 1117009266760155220) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 9298023799943902789678) (lf 1614019) (lf 1614019)) (node (lf 136904835899561) (lf 1605700) (lf 136904835899561) (lf 136904835899561)) (lf 3293511)) (node (node (lf 8486285992611741450374) (lf 9371720687753653223440) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925323) (lf 8265006136212335362102) (lf 1925323) (lf 1925323)) (lf 16443662515) (lf 3383707))) (node (node (node (lf 22541129293829) (lf 1008900880973791267) (lf 22541129293829) (lf 22541129293829)) (node (lf 95669055717520) (lf 783718701655769128) (lf 95669055717520) (lf 95669055717520)) (node (lf 135804116066455) (lf 9298276029010826690656) (lf 135804116066455) (lf 135804116066455)) (lf 16712122612)) (node (node (lf 1225023080250851340) (lf 1008913531129298998) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1405189058732671028) (lf 7379562415175108132908) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 7047258181) (lf 114359142055956) (lf 7047258181) (lf 7047258181)) (lf 3408159)) (node (node (lf 1288081174635397134) (lf 123158389456992) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 8412670170696942895236) (lf 9371909855430677545006) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 8707908152260916215888) (lf 1941613) (lf 1941613)) (lf 3359067)) (node (node (lf 128104447402149) (lf 8264952072126085890064) (lf 128104447402149) (lf 128104447402149)) (node (lf 1495254455284170764) (lf 1116992771199991862) (lf 1495254455284170764) (lf 1495254455284170764)) (lf 112434528969722038816768052) (lf 810737552788455440)))) (node (node (node (node (lf 1597579) (lf 79172353941520) (lf 1597579) (lf 1597579)) (node (lf 15771984011) (lf 9371810759746200797200) (lf 15771984011) (lf 15771984011)) (node (lf 6510223377) (lf 9298122889031309770816) (lf 6510223377) (lf 6510223377)) (lf 9298276040563618382004)) (node (node (lf 9597722763) (lf 864786790463569966) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 7896107275837910876200) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353237) (lf 8707800026287440527368) (lf 16980353237) (lf 16980353237)) (lf 140204310388959)) (node (node (lf 12013707411) (lf 1008913531800387648) (lf 12013707411) (lf 12013707411)) (node (lf 499757) (lf 1008900882047959084) (lf 499757) (lf 499757)) (node (lf 7047274535) (lf 108862657576996) (lf 7047274535) (lf 7047274535)) (lf 3506477)) (node (node (lf 88255274378863047984037892) (lf 1144050657881211000) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 864790092018352180) (lf 40136939708425) (lf 40136939708425)) (lf 69826572574827) (lf 3342697))) (node (node (node (lf 13221568645) (lf 783718697226534947) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 9150548910053085855760) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 9150593976835685220424) (lf 14430134419) (lf 14430134419)) (lf 136905775538391)) (node (node (lf 95117487743115) (lf 1135014320159031342) (lf 95117487743115) (lf 95117487743115)) (node (lf 7986405415) (lf 9298275998224501112872) (lf 7986405415) (lf 7986405415)) (node (lf 193520556818512) (lf 108861046964236) (lf 193520556818512) (lf 193520556818512)) (lf 3514795)) (node (node (lf 954862087049461892) (lf 1008916280780783688) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 7896026214343152943150) (lf 17114341567) (lf 17114341567)) (node (lf 66528037642343) (lf 1359910) (lf 66528037642343) (lf 66528037642343)) (lf 3522875)) (node (node (lf 30239724216359) (lf 9371702673355143708688) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 1008905280094470196) (lf 128107132035269) (lf 128107132035269)) (lf 62129722695761) (lf 3424633))) (node (node (node (lf 9597689991) (lf 1144021519011135528) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 7379472340983537303592) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098995421161226388) (lf 9372081013107238862932) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 9372063017957968363702)) (node (node (lf 9731956871) (lf 1135006070465912884) (lf 9731956871) (lf 9731956871)) (node (lf 1107989974220062870) (lf 810742498443296812) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990887) (lf 127552879132686) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 1237141) (lf 1008923975214694486) (lf 1237141) (lf 1237141)) (node (lf 1613893) (lf 900815590502498350) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425576) (lf 134153572876356) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3375437)) (node (node (lf 2751782949) (lf 7379481334988652527632) (lf 2751782949) (lf 2751782949)) (node (lf 5436432397) (lf 9371810780636921724982) (lf 5436432397) (lf 5436432397)) (lf 2007157) (lf 3506559))) (node (node (node (lf 9740205138888510980100) (lf 94568939651116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 6715425583125804515368) (lf 1466419) (lf 1466419)) (node (lf 1108003719927611542) (lf 1144050653250650224) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2072701)) (node (node (lf 9731956877) (lf 1135007169977540662) (lf 9731956877) (lf 9731956877)) (node (lf 516157) (lf 864785693971841068) (lf 516157) (lf 516157)) (node (lf 7315693605) (lf 129752305074196) (lf 7315693605) (lf 7315693605)) (lf 3522847)) (node (node (lf 15101075601) (lf 1135030262339436640) (lf 15101075601) (lf 15101075601)) (node (lf 12027664485213765386246) (lf 9371954891426951331886) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68727060930661) (lf 1933420) (lf 68727060930661) (lf 68727060930661)) (lf 3539291)) (node (node (lf 11342749833) (lf 9371756716550672252944) (lf 11342749833) (lf 11342749833)) (node (lf 14027382927) (lf 7822320312737077985344) (lf 14027382927) (lf 14027382927)) (lf 136905641320629) (lf 878301992559493136))))) (node (node (node (node (node (lf 1106053) (lf 954852740864573456) (lf 1106053) (lf 1106053)) (node (lf 3154485291) (lf 8264961079325340647440) (lf 3154485291) (lf 3154485291)) (node (lf 1071978771065159878) (lf 9298059838636526469184) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 139104933028053)) (node (node (lf 13490004103) (lf 1135001675037114412) (lf 13490004103) (lf 13490004103)) (node (lf 16308936883) (lf 9150395800859894513704) (lf 16308936883) (lf 16308936883)) (node (lf 680011) (lf 78074452492296) (lf 680011) (lf 680011)) (lf 139104664527069)) (node (node (lf 114908697043081) (lf 900825483422752832) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564851) (lf 9150485875051465343020) (lf 1564851) (lf 1564851)) (node (lf 15638241477) (lf 108861718052886) (lf 15638241477) (lf 15638241477)) (lf 3162407)) (node (node (lf 417827) (lf 1144037459110920259) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 9372062977818008420398) (lf 15503794375) (lf 15503794375)) (node (lf 8389501029) (lf 134155988795496) (lf 8389501029) (lf 8389501029)) (lf 3473761))) (node (node (node (lf 872488965) (lf 1116999919636250640) (lf 872488965) (lf 872488965)) (node (lf 11068532865973856059428) (lf 9150485859658302554128) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 62128917192721) (lf 9371954901322555981888) (lf 62128917192721) (lf 62128917192721)) (lf 69827109511283)) (node (node (lf 1155085) (lf 963877534318641198) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 9298113868637915480104) (lf 134702322458773) (lf 134702322458773)) (node (lf 794719) (lf 129751499767816) (lf 794719) (lf 794719)) (lf 1148553160883421374)) (node (node (lf 5704425491) (lf 1116998271643877440) (lf 5704425491) (lf 5704425491)) (node (lf 4362592303) (lf 1135001672419770412) (lf 4362592303) (lf 4362592303)) (node (lf 16040927463) (lf 129753378816036) (lf 16040927463) (lf 16040927463)) (lf 3277107)) (node (node (lf 99517145063557) (lf 6420223621556246741008) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 8265042163909842763828) (lf 44535120437257) (lf 44535120437257)) (lf 69826438324271) (lf 3408241))) (node (node (node (lf 13221798021) (lf 900812295390167080) (lf 13221798021) (lf 13221798021)) (node (lf 11142328850567594852390) (lf 9298167898639304491024) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 1144024264971518024) (lf 64327135043605) (lf 64327135043605)) (lf 136905775440087)) (node (node (lf 94567664820362) (lf 864790088998453300) (lf 94567664820362) (lf 94567664820362)) (node (lf 93696104730988573316399126) (lf 7895990184446622285868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305041) (lf 129751768203276) (lf 15101305041) (lf 15101305041)) (lf 3293449)) (node (node (lf 3691175943) (lf 1144024264971190339) (lf 3691175943) (lf 3691175943)) (node (lf 175926223028284) (lf 9371765740242601426990) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807751488355205487820872) (lf 108864805060676) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473729)) (node (node (lf 88859811120685952352403462) (lf 7379472327789397770256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 936859236700815496) (lf 1135006070466281524) (lf 936859236700815496) (lf 936859236700815496)) (lf 1657386792527921232) (lf 3391869))) (node (node (node (lf 11208351879) (lf 819749693805658147) (lf 11208351879) (lf 11208351879)) (node (lf 12953444521) (lf 9297933724652820332584) (lf 12953444521) (lf 12953444521)) (node (lf 12618104422856248672326) (lf 1117010363386036310) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 2039929)) (node (node (lf 1187857) (lf 864791188510081078) (lf 1187857) (lf 1187857)) (node (lf 4362526761) (lf 7822239236948668891180) (lf 4362526761) (lf 4362526761)) (node (lf 1925283) (lf 90169885884436) (lf 1925283) (lf 1925283)) (lf 3375389)) (node (node (lf 19059081228) (lf 1117010366271782998) (lf 19059081228) (lf 19059081228)) (node (lf 5704818693) (lf 954858786031042606) (lf 5704818693) (lf 5704818693)) (node (lf 7315742763) (lf 134153707094086) (lf 7315742763) (lf 7315742763)) (lf 3375445)) (node (node (lf 57727112241161) (lf 9150368766067990708240) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436383245) (lf 8265105215404137693238) (lf 5436383245) (lf 5436383245)) (lf 68727597867093) (lf 774698303698001936)))) (node (node (node (node (lf 1597573) (lf 963877532305375248) (lf 1597573) (lf 1597573)) (node (lf 7181033515) (lf 9371765723749927010320) (lf 7181033515) (lf 7181033515)) (node (lf 1071978771065127054) (lf 954868681635692608) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 136905641074869)) (node (node (lf 11342585993) (lf 878300895061114926) (lf 11342585993) (lf 11342585993)) (node (lf 1482805) (lf 819747498674798632) (lf 1482805) (lf 1482805)) (node (lf 1810635) (lf 91268592222216) (lf 1810635) (lf 1810635)) (lf 16980476124)) (node (node (lf 1187977) (lf 954870336271843392) (lf 1187977) (lf 1187977)) (node (lf 4362575925) (lf 9298113870836938735660) (lf 4362575925) (lf 4362575925)) (node (lf 15906676901) (lf 129752439291926) (lf 15906676901) (lf 15906676901)) (lf 3326247)) (node (node (lf 1466531) (lf 138551552344176) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 8264961099116549947444) (lf 15503909063) (lf 15503909063)) (node (lf 139104127590573) (lf 135256305746036) (lf 139104127590573) (lf 139104127590573)) (lf 3195235))) (node (node (node (lf 2483134469) (lf 1135014318145765392) (lf 2483134469) (lf 2483134469)) (node (lf 11611234469) (lf 8265096187314162008080) (lf 11611234469) (lf 11611234469)) (node (lf 123159329702032) (lf 9298276011418640646208) (lf 123159329702032) (lf 123159329702032)) (lf 66528440148023)) (node (node (lf 1140957189) (lf 1008913530592428078) (lf 1140957189) (lf 1140957189)) (node (lf 1098977826827436180) (lf 1008898683024703528) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321431) (lf 81373255860236) (lf 15101321431) (lf 15101321431)) (lf 3227907)) (node (node (lf 10182981059645083369476) (lf 1135014321366990912) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516151) (lf 7084360467899201519662) (lf 516151) (lf 516151)) (node (lf 16577847527) (lf 108862791794726) (lf 16577847527) (lf 16577847527)) (lf 3211577)) (node (node (lf 125905692565637) (lf 7379454313390888255504) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077023240) (lf 8265096207105371308084) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 16040943791) (lf 3424627))) (node (node (node (lf 2617319431) (lf 1008898686447255592) (lf 2617319431) (lf 2617319431)) (node (lf 11745452199) (lf 1143993478645940240) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 9150593983432754987092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204310421687)) (node (node (lf 1140973579) (lf 963877534721294388) (lf 1140973579) (lf 1140973579)) (node (lf 105015642742935) (lf 9297942734051098345516) (lf 105015642742935) (lf 105015642742935)) (node (lf 106994141370981130044981282) (lf 129751768203276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293455)) (node (node (lf 12282159251) (lf 1008922877850550356) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 8265006131814288850990) (lf 581699) (lf 581699)) (node (lf 136904835915977) (lf 127556503011396) (lf 136904835915977) (lf 136904835915977)) (lf 3162439)) (node (node (lf 127005875364007) (lf 774698308261478416) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 7379562420672666271798) (lf 1663051) (lf 1663051)) (lf 13651122103080490516530) (lf 3506557))) (node (node (node (lf 13356032135) (lf 900827139401121836) (lf 13356032135) (lf 13356032135)) (node (lf 11611218065) (lf 7822203205952626606120) (lf 11611218065) (lf 11611218065)) (node (lf 135804116164807) (lf 1117015860944175200) (lf 135804116164807) (lf 135804116164807)) (lf 1693419988264583272)) (node (node (lf 44531361882121) (lf 963877534855512118) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120705077) (lf 9150404810258172526636) (lf 8120705077) (lf 8120705077)) (node (lf 1876069) (lf 7674728321559367811092) (lf 1876069) (lf 1876069)) (lf 3490077)) (node (node (lf 157234323701774) (lf 123152819290147) (lf 157234323701774) (lf 157234323701774)) (node (lf 1026937276696404162) (lf 963865985285799982) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906726059) (lf 129756331606096) (lf 15906726059) (lf 15906726059)) (lf 3359063)) (node (node (lf 7046766601) (lf 7379508356586416799760) (lf 7046766601) (lf 7046766601)) (node (lf 1495239061718728716) (lf 9150593966940080570422) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 68727329169461) (lf 783715955024183312)))) (node (node (node (node (lf 1597575) (lf 1008913528579162128) (lf 1597575) (lf 1597575)) (node (lf 15772000427) (lf 864770300809052176) (lf 15772000427) (lf 15772000427)) (node (lf 7583965257) (lf 8265105220901695832128) (lf 7583965257) (lf 7583965257)) (lf 134705544077493)) (node (node (lf 1138699) (lf 878301994572759086) (lf 1138699) (lf 1138699)) (node (lf 3557072917) (lf 864783494948585512) (lf 3557072917) (lf 3557072917)) (node (lf 122060556353738) (lf 108860778528776) (lf 122060556353738) (lf 122060556353738)) (lf 1720444884563509310)) (node (node (lf 1543675923) (lf 1008911876090232867) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 9150548925446248644652) (lf 4094074925) (lf 4094074925)) (node (lf 9003074085041038983332) (lf 107763145932836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3375405)) (node (node (lf 29140078338053) (lf 1135043453861691459) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 7822284277342989189172) (lf 1646665) (lf 1646665)) (lf 138554371817644) (lf 3342691))) (node (node (node (lf 9463472261) (lf 1144021517400522768) (lf 9463472261) (lf 9463472261)) (node (lf 15906218149) (lf 9371900831738748370960) (lf 15906218149) (lf 15906218149)) (node (lf 16309199059) (lf 963880278936961096) (lf 16309199059) (lf 16309199059)) (lf 113039213253971786519593014)) (node (node (lf 3020005381) (lf 1116999921649516590) (lf 3020005381) (lf 3020005381)) (node (lf 3691405335) (lf 1116985074618597416) (lf 3691405335) (lf 3691405335)) (node (lf 17114587351) (lf 91268860657676) (lf 17114587351) (lf 17114587351)) (lf 3416479)) (node (node (lf 14295408773) (lf 1144021520621748288) (lf 14295408773) (lf 14295408773)) (node (lf 1040447) (lf 810743597954924590) (lf 1040447) (lf 1040447)) (node (lf 16577781927) (lf 114360350015526) (lf 16577781927) (lf 16577781927)) (lf 3391803)) (node (node (lf 8412490009117514285188) (lf 756683909751963664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035271) (lf 963869283820683316) (lf 128107132035271) (lf 128107132035271)) (lf 17114718383) (lf 3252619))) (node (node (node (lf 2617434119) (lf 107213658914856) (lf 2617434119) (lf 2617434119)) (node (lf 11745419407) (lf 6641602578033813061672) (lf 11745419407) (lf 11745419407)) (node (lf 1098999269653364932) (lf 1135023662652325972) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310192311)) (node (node (lf 3154239495) (lf 107214464221236) (lf 3154239495) (lf 3154239495)) (node (lf 1107989974220161190) (lf 7822230229749414133804) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1876163) (lf 91268994875406) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 14429905047) (lf 1135023665269669972) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 9371810776238875213870) (lf 1630403) (lf 1630403)) (node (lf 128108474212521) (lf 127556503011396) (lf 128108474212521) (lf 128108474212521)) (lf 3342663)) (node (node (lf 8486322021408760414342) (lf 6641611572038928285712) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1663115) (lf 864791191529979958) (lf 1663115) (lf 1663115)) (lf 16577880243) (lf 3408255))) (node (node (node (lf 40133315338245) (lf 1008900885470511148) (lf 40133315338245) (lf 40133315338245)) (node (lf 105564794618000) (lf 9150368779262130241576) (lf 105564794618000) (lf 105564794618000)) (node (lf 1108007568553951430) (lf 9372063005305799114848) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905708437736)) (node (node (lf 1225023080250851336) (lf 107214598438966) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1405189058061565992) (lf 7822284272944942678060) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 7047258149) (lf 127553281785876) (lf 7047258149) (lf 7047258149)) (lf 3440927)) (node (node (lf 1581201) (lf 1117015860944044067) (lf 1581201) (lf 1581201)) (node (lf 1026937276495052932) (lf 1008901981559586862) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68727060930667) (lf 127557308317776) (lf 68727060930667) (lf 68727060930667)) (lf 3391835)) (node (node (lf 11342766217) (lf 810727105280507920) (lf 11342766217) (lf 11342766217)) (node (lf 14027415751) (lf 1135007169977909302) (lf 14027415751) (lf 14027415751)) (lf 112434676557187076642734132) (lf 878300893047848976)))) (node (node (node (node (lf 1335443) (lf 107212048302096) (lf 1335443) (lf 1335443)) (node (lf 1417261) (lf 7822320286348798918672) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 9371909865326282195008) (lf 7583965201) (lf 7583965201)) (lf 9150688575524852891828)) (node (node (lf 13624254603) (lf 900827139535339566) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025196665124454420) (lf 900812291967615016) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 138553499295956) (lf 114358336749576) (lf 138553499295956) (lf 138553499295956)) (lf 140204243271902)) (node (node (lf 12013723795) (lf 105560632983587) (lf 12013723795) (lf 12013723795)) (node (lf 8389107757) (lf 9150593961442522431532) (lf 8389107757) (lf 8389107757)) (node (lf 7986864231) (lf 114360215797796) (lf 7986864231) (lf 7986864231)) (lf 3359023)) (node (node (lf 88255274414891845003001860) (lf 1144052854756982908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 9150449850652492824628) (lf 57729796874311) (lf 57729796874311)) (lf 62129856929839) (lf 3359083))) (node (node (node (lf 10000375941) (lf 878297596123529256) (lf 10000375941) (lf 10000375941)) (node (lf 25841409253391) (lf 9298122862643030704144) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 9298167929425630068808) (lf 1744981) (lf 1744981)) (lf 136905775538359)) (node (node (lf 95117487743109) (lf 1144021519413788718) (lf 95117487743109) (lf 95117487743109)) (node (lf 7986405399) (lf 6715398563727063498796) (lf 7986405399) (lf 7986405399)) (node (lf 23623114846) (lf 114358605185036) (lf 23623114846) (lf 23623114846)) (lf 3547567)) (node (node (lf 1237015) (lf 109958679560259) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642341) (lf 127554489745446) (lf 66528037642341) (lf 66528037642341)) (lf 3350935)) (node (node (lf 56628540203047) (lf 6420241635954756255760) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455598217) (lf 9150593965840568942644) (lf 114912455598217) (lf 114912455598217)) (lf 1657386792662171752) (lf 3449251))) (node (node (node (lf 10134560903) (lf 783720896249823267) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 7895981175048344272936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269653250196) (lf 1008923971792142422) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9372063017957968232630)) (node (node (lf 11745239183) (lf 1144013272338382900) (lf 11745239183) (lf 11745239183)) (node (lf 9076653868811560468630) (lf 9150395803058917769260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 1163278) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 1237129) (lf 1008923970718318659) (lf 1237129) (lf 1237129)) (node (lf 5704851525) (lf 9150485876150976970798) (lf 5704851525) (lf 5704851525)) (node (lf 1049465172316979368) (lf 135253084520516) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391821)) (node (node (lf 22542605918217) (lf 7822203192758487072784) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315480645) (lf 8265042165009354391606) (lf 7315480645) (lf 7315480645)) (lf 66528306159701) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 107213927350316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3691421747) (lf 7084360464600666636328) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553853078) (lf 1144052852273938544) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 208915598835820)) (node (node (lf 9731956873) (lf 1144014371850010678) (lf 9731956873) (lf 9731956873)) (node (lf 499755) (lf 9150449846254446313516) (lf 499755) (lf 499755)) (node (lf 7852564517) (lf 134150351650836) (lf 7852564517) (lf 7852564517)) (lf 3178789)) (node (node (lf 15033958544) (lf 1135030259721961539) (lf 15033958544) (lf 15033958544)) (node (lf 12027736542807803314182) (lf 1116988373153480750) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7584194661) (lf 1949806) (lf 7584194661) (lf 7584194661)) (lf 3318163)) (node (node (lf 15637749925) (lf 7084369458605781860368) (lf 15637749925) (lf 15637749925)) (node (lf 16040845521) (lf 7896107289032050409536) (lf 16040845521) (lf 16040845521)) (lf 139104664576213) (lf 864780748316999696))))) (node (node (node (node (node (lf 1138821) (lf 954870333050617872) (lf 1138821) (lf 1138821)) (node (lf 3020251147) (lf 819734304535265296) (lf 3020251147) (lf 3020251147)) (node (lf 999913480043151502) (lf 9371846814931498893376) (lf 999913480043151502) (lf 999913480043151502)) (lf 139104933028021)) (node (node (lf 9731907717) (lf 1135014320024813612) (lf 9731907717) (lf 9731907717)) (node (lf 12282388627) (lf 9297969753449839362088) (lf 12282388627) (lf 12282388627)) (node (lf 190221820510282) (lf 82472499068936) (lf 190221820510282) (lf 190221820510282)) (lf 139104597410012)) (node (node (lf 1187981) (lf 900827140743299136) (lf 1187981) (lf 1187981)) (node (lf 1564843) (lf 9298059827641410191404) (lf 1564843) (lf 1564843)) (node (lf 15638241445) (lf 114359276273686) (lf 15638241445) (lf 15638241445)) (lf 3211559)) (node (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 9372080992216517935150) (lf 13490512007) (lf 13490512007)) (node (lf 68726792429613) (lf 135255500439656) (lf 68726792429613) (lf 68726792429613)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 1134986279256350736) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 9298059812248247402512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15101206729) (lf 1116998268758130752) (lf 15101206729) (lf 15101206729)) (lf 66528440377431)) (node (node (lf 1140957195) (lf 1008901980485435427) (lf 1140957195) (lf 1140957195)) (node (lf 99517749035156) (lf 8265105207707556298792) (lf 99517749035156) (lf 99517749035156)) (node (lf 8523604055) (lf 130851011411976) (lf 8523604055) (lf 8523604055)) (lf 3162371)) (node (node (lf 3556941829) (lf 1135012667535654947) (lf 3556941829) (lf 3556941829)) (node (lf 532543) (lf 9298276000423524368428) (lf 532543) (lf 532543)) (node (lf 16577798375) (lf 7674728331454972461094) (lf 16577798375) (lf 16577798375)) (lf 3424565)) (node (node (lf 125906229469349) (lf 6641584550441164013584) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 900818889037381684) (lf 57729259970569) (lf 57729259970569)) (lf 13503521126143666995246) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 900827139132686376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11142328842320922066958) (lf 9371954874934276915216) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1531287650685304900) (lf 9372081006510169096264) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 136905775440055)) (node (node (lf 94567463469188) (lf 900827139937992756) (lf 94567463469188) (lf 94567463469188)) (node (lf 100617327796375) (lf 8264925065921484406828) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709958095056) (lf 134149814779916) (lf 123709958095056) (lf 123709958095056)) (lf 3162383)) (node (node (lf 5838659591) (lf 1144024269602144328) (lf 5838659591) (lf 5838659591)) (node (lf 1581247) (lf 7379562416274619760686) (lf 1581247) (lf 1581247)) (node (lf 108807751488355205487820840) (lf 114362363281476) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3506497)) (node (node (lf 100617059377319) (lf 7822194185559232315408) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044945627757707400) (lf 1144013269855240244) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1990771) (lf 3416479))) (node (node (node (lf 13355835527) (lf 819749701120606252) (lf 13355835527) (lf 13355835527)) (node (lf 11745435793) (lf 9371720700947792756776) (lf 11745435793) (lf 11745435793)) (node (lf 12617996332616565440534) (lf 1135024762163953750) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8121147509)) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120705079) (lf 7896026213243641315372) (lf 8120705079) (lf 8120705079)) (node (lf 1990851) (lf 8707601874500905631764) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 19059408916) (lf 1135024764781297750) (lf 19059408916) (lf 19059408916)) (node (lf 6778560517) (lf 9298113871936450363438) (lf 6778560517) (lf 6778560517)) (node (lf 13355938164705535279146) (lf 1622086) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3391829)) (node (node (lf 2751766537) (lf 9297942718657935556624) (lf 2751766537) (lf 2751766537)) (node (lf 7315529741) (lf 963870383332311094) (lf 7315529741) (lf 7315529741)) (lf 68727597867061) (lf 774708755769425936)))) (node (node (node (node (lf 1138823) (lf 1008885487810928656) (lf 1138823) (lf 1138823)) (node (lf 90068884478223274941366282) (lf 7379562399781945344016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1071978770662473870) (lf 9150539929242110165056) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 139104664461525)) (node (node (lf 13490069641) (lf 819750793317302307) (lf 13490069641) (lf 13490069641)) (node (lf 3557187621) (lf 7379562412976084877352) (lf 3557187621) (lf 3557187621)) (node (lf 1827027) (lf 91268592222216) (lf 1827027) (lf 1827027)) (lf 139104597410012)) (node (node (lf 14026940553) (lf 963875879145439267) (lf 14026940553) (lf 14026940553)) (node (lf 4362575917) (lf 9371900847131911159852) (lf 4362575917) (lf 4362575917)) (node (lf 16443547845) (lf 134150485868566) (lf 16443547845) (lf 16443547845)) (lf 3244331)) (node (node (lf 1351717) (lf 139648916504688) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 819754095744565300) (lf 14430036103) (lf 14430036103)) (lf 138554371817700) (lf 3228003))) (node (node (node (lf 2483200005) (lf 1143993478645309456) (lf 2483200005) (lf 2483200005)) (node (lf 11611234445) (lf 954842293356625936) (lf 11611234445) (lf 11611234445)) (node (lf 1728595) (lf 9372062987713613070400) (lf 1728595) (lf 1728595)) (lf 69826975260759)) (node (node (lf 3020038157) (lf 95665028186147) (lf 3020038157) (lf 3020038157)) (node (lf 134152566636692) (lf 9150593959243499175976) (lf 134152566636692) (lf 134152566636692)) (node (lf 1843423) (lf 8707529812508821061644) (lf 1843423) (lf 1843423)) (lf 3260675)) (node (node (lf 12147925139) (lf 1144019866924613667) (lf 12147925139) (lf 12147925139)) (node (lf 8523341879) (lf 7379508373079091216430) (lf 8523341879) (lf 8523341879)) (node (lf 16040911047) (lf 108862791794726) (lf 16040911047) (lf 16040911047)) (lf 3277113)) (node (node (lf 125906229436549) (lf 7822176171160722800656) (lf 125906229436549) (lf 125906229436549)) (node (lf 12101532530700077006856) (lf 954862084565925940) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 17114718439) (lf 3195253))) (node (node (node (lf 1543626759) (lf 1008898681950724136) (lf 1543626759) (lf 1543626759)) (node (lf 11745452175) (lf 9298275985030361579536) (lf 11745452175) (lf 11745452175)) (node (lf 134704470319301) (lf 9298167936022699835476) (lf 134704470319301) (lf 134704470319301)) (lf 135805995245751)) (node (node (lf 1140973575) (lf 1008905279020490804) (lf 1140973575) (lf 1140973575)) (node (lf 135802505322663) (lf 9371729710346070769708) (lf 135802505322663) (lf 135802505322663)) (node (lf 1892581) (lf 135249326424076) (lf 1892581) (lf 1892581)) (lf 3375377)) (node (node (lf 14429642899) (lf 116555749425187) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 864786793483468846) (lf 614467) (lf 614467)) (node (lf 128108608430249) (lf 129755526299716) (lf 128108608430249) (lf 128108608430249)) (lf 3211591)) (node (node (lf 6715398561535624495238) (lf 9150359758868735950864) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 876619) (lf 7822284278442500816950) (lf 876619) (lf 876619)) (lf 16577896691) (lf 3539325))) (node (node (node (lf 1122313) (lf 954870334929666092) (lf 1122313) (lf 1122313)) (node (lf 12953428113) (lf 7895990182247599030312) (lf 12953428113) (lf 12953428113)) (node (lf 118211661586583) (lf 1135030259722092640) (lf 118211661586583) (lf 118211661586583)) (lf 136905775554793)) (node (node (lf 1224988445433233416) (lf 1008906383028650038) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8120606761) (lf 9297978762848117375020) (lf 8120606761) (lf 8120606761)) (node (lf 7315726437) (lf 107762072190996) (lf 7315726437) (lf 7315726437)) (lf 3522845)) (node (node (lf 157236471513110) (lf 123156241973344) (lf 157236471513110) (lf 157236471513110)) (node (lf 954873085387358340) (lf 9150548926545760272430) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943819) (lf 134154378182736) (lf 16040943819) (lf 16040943819)) (lf 3408215)) (node (node (lf 11342766245) (lf 7822230214356251344912) (lf 11342766245) (lf 11342766245)) (node (lf 1495254455284219916) (lf 9298167919530025418806) (lf 1495254455284219916) (lf 1495254455284219916)) (lf 64328208916533) (lf 878297594512916496)))) (node (node (node (node (lf 1204363) (lf 79172353679376) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 9150449830861283524624) (lf 11745452171) (lf 11745452171)) (node (lf 5436416017) (lf 963875880890449984) (lf 5436416017) (lf 5436416017)) (lf 9298276040563618513108)) (node (node (lf 1006739467) (lf 864786790262095907) (lf 1006739467) (lf 1006739467)) (node (lf 7852171301) (lf 9150449844055423057960) (lf 7852171301) (lf 7852171301)) (node (lf 15101305045) (lf 108860778528776) (lf 15101305045) (lf 15101305045)) (lf 1720444884026638398)) (node (node (lf 3422724115) (lf 1008911880586788928) (lf 3422724115) (lf 3422724115)) (node (lf 499765) (lf 9298122878036193493036) (lf 499765) (lf 499765)) (node (lf 7986815079) (lf 107763145932836) (lf 7986815079) (lf 7986815079)) (lf 3391789)) (node (node (lf 55528894341157) (lf 1135043458626453624) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120453701) (lf 7896071253637961613364) (lf 44535120453701) (lf 44535120453701)) (lf 138554371768492) (lf 3178857))) (node (node (node (lf 10000343173) (lf 774711505823563816) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 8265105194513416765456) (lf 15906218125) (lf 15906218125)) (node (lf 14295916691) (lf 9298122893429356281928) (lf 14295916691) (lf 14295916691)) (lf 113038991888536552793096246)) (node (node (lf 106501) (lf 1135002771930857507) (lf 106501) (lf 106501)) (node (lf 4228309031) (lf 1134999473396514856) (lf 4228309031) (lf 4228309031)) (node (lf 2089183) (lf 107761535320076) (lf 2089183) (lf 2089183)) (lf 3449251)) (node (node (lf 14295670933) (lf 954873085252239432) (lf 14295670933) (lf 14295670933)) (node (lf 12953575607) (lf 7084369475098456277038) (lf 12953575607) (lf 12953575607)) (node (lf 15503777959) (lf 127554489745446) (lf 15503777959) (lf 15503777959)) (lf 3473723)) (node (node (lf 8412526037914533249156) (lf 9150341744470226436112) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614601) (lf 9150548929844295155764) (lf 114912455614601) (lf 114912455614601)) (lf 1144045712696983726) (lf 3277175))) (node (node (node (lf 4764917767) (lf 1134999473396146216) (lf 4764917767) (lf 4764917767)) (node (lf 16040452263) (lf 6715389554328785485864) (lf 16040452263) (lf 16040452263)) (node (lf 990909030104334484) (lf 1144030862041284692) (lf 990909030104334484) (lf 990909030104334484)) (lf 135805189939383)) (node (node (lf 9961448974183116652550) (lf 1116991674574110772) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1107989974220161174) (lf 7896017206044386557996) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1876131) (lf 114358739402766) (lf 1876131) (lf 1876131)) (lf 3522833)) (node (node (lf 118209782145171) (lf 1144030864524427348) (lf 118209782145171) (lf 118209782145171)) (node (lf 1663171) (lf 7896107279136445759534) (lf 1663171) (lf 1663171)) (node (lf 136904835670185) (lf 129755526299716) (lf 136904835670185) (lf 136904835670185)) (lf 3424585)) (node (node (lf 8486322024707295297670) (lf 6715398548333900709904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15772246155) (lf 9150449851752004452406) (lf 15772246155) (lf 15772246155)) (lf 16309182643) (lf 3441023))) (node (node (node (lf 40134926016521) (lf 1008900880973979692) (lf 40134926016521) (lf 40134926016521)) (node (lf 105564794585232) (lf 9297942731852075089960) (lf 105564794585232) (lf 105564794585232)) (node (lf 999917328870719638) (lf 9372081019704308629600) (lf 999917328870719638) (lf 999917328870719638)) (lf 16712122600)) (node (node (lf 1225023080250834952) (lf 1116992774085738550) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1405189058732671016) (lf 7896071249239915102252) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 7852630117) (lf 134150351650836) (lf 7852630117) (lf 7852630117)) (lf 3473695)) (node (node (lf 1843345) (lf 1117015860944044099) (lf 1843345) (lf 1843345)) (node (lf 1630279) (lf 9150593962542034059310) (lf 1630279) (lf 1630279)) (node (lf 7584194667) (lf 129756331606096) (lf 7584194667) (lf 7584194667)) (lf 3473755)) (node (node (lf 15637749927) (lf 9150395787665754980368) (lf 15637749927) (lf 15637749927)) (node (lf 14966988999) (lf 1144014369366868022) (lf 14966988999) (lf 14966988999)) (lf 139104933028083) (lf 819744752043212816)))) (node (node (node (node (lf 1597587) (lf 1116971880478433296) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 7896107262643771342864) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 1008911877164236864) (lf 62128917192777) (lf 62128917192777)) (lf 9298262528114529304756)) (node (node (lf 11476787339) (lf 954858789453594670) (lf 11476787339) (lf 11476787339)) (node (lf 99517816152213) (lf 9298059825442386935848) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 127552476479496) (lf 1826911) (lf 1826911)) (lf 140204243271870)) (node (node (lf 945853788350218387) (lf 105564055928896) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1024061) (lf 9298167914032467279916) (lf 1024061) (lf 1024061)) (node (lf 7449927719) (lf 127554355527716) (lf 7449927719) (lf 7449927719)) (lf 3408175)) (node (node (lf 88255274414894044026257412) (lf 1144052852273938499) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453641) (lf 9298023803242437673012) (lf 44535120453641) (lf 44535120453641)) (lf 69826572574823) (lf 3244399))) (node (node (node (lf 13221601413) (lf 810740302842593320) (lf 13221601413) (lf 13221601413)) (node (lf 61026049810447) (lf 9371909838938003128336) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135158341) (lf 9371954905720602493000) (lf 64327135158341) (lf 64327135158341)) (lf 140204444672231)) (node (node (lf 774698310208405636) (lf 819754099167117364) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 30239992635415) (lf 7084333445201925619756) (lf 30239992635415) (lf 30239992635415)) (node (lf 193520556818512) (lf 8707800028486463782924) (lf 193520556818512) (lf 193520556818512)) (lf 3383707)) (node (node (lf 3691175955) (lf 109964249923656) (lf 3691175955) (lf 3691175955)) (node (lf 17114325175) (lf 819750797209681966) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642313) (lf 129753513033766) (lf 66528037642313) (lf 66528037642313)) (lf 3375425)) (node (node (lf 88859811120685952419553314) (lf 6641602564839673528336) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595131529) (lf 9298167918430513791028) (lf 128106595131529) (lf 128106595131529)) (lf 13577312605488510992464) (lf 3187075))) (node (node (node (lf 11208302727) (lf 783720904101576748) (lf 11208302727) (lf 11208302727)) (node (lf 11745468585) (lf 8264916056523206393896) (lf 11745468585) (lf 11745468585)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (lf 9150697582724241866934)) (node (node (lf 11745222795) (lf 1144021519816441908) (lf 11745222795) (lf 11745222795)) (node (lf 4362526773) (lf 9297969755648862617644) (lf 4362526773) (lf 4362526773)) (node (lf 1892515) (lf 127552879132686) (lf 1892515) (lf 1892515)) (lf 3211543)) (node (node (lf 1220745) (lf 1008923977362178134) (lf 1220745) (lf 1220745)) (node (lf 4899512325) (lf 9298059828740921819182) (lf 4899512325) (lf 4899512325)) (node (lf 1117020816129196200) (lf 114362497499206) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3457357)) (node (node (lf 57727112241189) (lf 7895990169053459496976) (lf 57727112241189) (lf 57727112241189)) (node (lf 5033730061) (lf 900819988549009462) (lf 5033730061) (lf 5033730061)) (lf 66528306159669) (lf 116561319460899))) (node (node (node (lf 9740205152082650513412) (lf 1116987273641295907) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 92487031301390908245950482) (lf 7822230227550390878248) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798001593970114710) (lf 76974940848136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1711436585663037500)) (node (node (lf 1187983) (lf 1144014369366499382) (lf 1187983) (lf 1187983)) (node (lf 516139) (lf 9298023798844391161900) (lf 516139) (lf 516139)) (node (lf 6778560549) (lf 90170020102166) (lf 6778560549) (lf 6778560549)) (lf 3195173)) (node (node (lf 303139) (lf 1135030264486920288) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 1135002771931398190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389533805) (lf 1998964) (lf 8389533805) (lf 8389533805)) (lf 3375457)) (node (node (lf 128104447385737) (lf 7379517363785671557136) (lf 128104447385737) (lf 128104447385737)) (node (lf 16040730767) (lf 8265042170506912530496) (lf 16040730767) (lf 16040730767)) (lf 139104664576181) (lf 864770297789153296))))))
set_option maxRecDepth 524288 in
private def p28005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6d60c381b4839f06240e7436f86a60dba1c9c35507250a2e0c6828a8363061c0d84ed1863e1a021b8c35306e10db61a9836c8f8312dc3e0406b8a6601aa704c0651c1138ce19f8e3289f301b427c4df786a637da767c309060e0b52766c02109ba074a765c2a306153b26246840a9d8f15a42c74dbd84ee36f413c4ec5867a36fa386c73d0e190b460f182d09d6f122c23a4d8f8ad2363a740c1e31d013aae249847e9cff111c728c7810ecf1f1c3b347b98a2e1ee2703c181048207020e1c18103850b460c0851b1d6d075e034818905a2075a3dcc79b0f72381a709c0df004138362b584948f8316d4706447188e23aaa239c70d099a1cf43ca406b86aa01ac23983928f67015473f479f8946384a000c51d00011e3619b82d6881b0d4c282803b06e11026204849108191cce15d87051ca11b1e3df86c68dc71ed43cf46378fa61ccc18140018ac618dc3d987b90f821cf43c686e3099a00040a54ec3895e131a760c5cf0cb13a6e2808e9a9bcf06246f3445d8c920b6222dc45b0916117275fc64908f50dce1a983729d7b124c24884749d770a041534eb9807a04ea75bc2b903853ad624984749d670d4c01f83709d6314ac2ad4eaf9d160312728c1811ca13ab608a814a9c1309547044e899d121d4a755c46d09293aa625984949d4f00f40604ea58c7213aa751c2c9059e0c2a750c7c10f1a13320eac18903a93a7e00b80c69d3b06040268e518a42394274dc5690b2511f623e858e9d331b9c3794e9784320c2a74ac1810a420b0c0e14e9383ee156a748c1810a46070a747c2b108be197a746c04302c13a0615c866b05321c147404e8b845e0c2a744c77d0e153a1e27085b688fb138430b437b869a0dea23dc47b091e11f2742c43308f13a0e741814a9b730d4c6dc4e838dc21d42362c77d0d890b6e299806107250b6616c830505b513d60bf84f49d03060474046cb8f6a1b2a740c51b00aa070a73fc181022a0ae40e1814b0e121b863d086e08273069409c82ae9cfb128c19a8e7b8d2a39e66d2816e9cef12cc1c184749bcf01b46f34ded868237b273ac4891ce70cfc35044518c861142310c3270c37129471445978c42134c30d45958b2e13442ca4e718f961c663d487189cdf179c2f58c108143103420280a101c539b610282489cd702cc65f4e69867a0b4a731ce631ad5399e2678e6589a216da0cdc17f005a08840cd4e638cd635ba730c09b01c5397e04d80c29cbb375418585d5051519862e7861c8cbb197426d86609cb706240ebc53503ad1cee181874b0e7539663eb87298f7a1ca272bc09b0181395621a85d88f5f1f043d74e538316084c0104e518576070a727c01309d53936291837d869a0df2725c7010f631e843d84e4985020c2a723c1890a6213aa722c7490d81390e25784069c83016c04f4e3f9c7e27e42f289ee9c7f179c2f58a328f2f1d243cb4e3d888e1f243b4c7bd0ed11f1607184068f7714942ad46b58f8a1ad43c084bc8d6f1adc3dd474d8f7e1d3271dc17f033538e618c867e9c6f174424a44f5852a13d4017819c8e0b0bd438287bf0e55027e108809f01c50326309868a818b031400380c89c6b106c0794e299c5212f2719c4b50caa1a82718c33b0c721a82700c3251c0138be30785fd09d538b618e85890d0538ae25f8e29868a1e1c3c487469c4f0cec25886a10a5a126434685691c3138962588e209c47126c302868e9b6715fc6d94e2186761a8a70fc4691c3b1dc437a4e1b87a612dc2d486a3060e15c270cc68b0d1a173c28484ea9c2f010c1b746ab8d861aa600186ab0d51385631c86a1091e1762709c4bf1c231a5c707cda30efd38361a086a488a30cfc34f444f889e114424a4e0b897205f2704c1890a5607dc0e94259813e09640714e078c6e13242a54e0586aa0ed429483929c070a0416a4e0186260d126ffc6ff0e591cbe3d0872e86eb0d4c1ba4dfd86a6061c02280209bf70a841854df98a0a0db2237c50b06d90fde1fa83f708de12526fbc513008a0dc237fc7c10dfd046e08d830a9beb13142164de181ca05f2129c253049a0c2a378cde10de137ce6f986f08d7f1bc435f877f097d37ce3e9877e9be304c409a80209bdf378c25f4ded896e16d435144f9831214dc0eb44f389e613e42e246dd8f421b726f5c5cf0c2d37a624c868c9bcf14dc0ea476d8fa61db26f2c6e70f011c5e3e387169bc736bc3c04de18fa61f0a3b8c6b70ee1377e1948333168d37763d185c09bb7149c2ac4561899e196a2afc55f099e15823e8c6bb0f991e9e296865a8f471f443e987a28d731ae43d34dc1863637026eccda30f85374618b8dd085bb0b746ebc30904b937560c5818d0615374e2a085c29ba3179c3404dcf8d721b540794dcd8e821b9e3e386e69b970d5c1ac84949b9310c42254dc7886211a26d8cdb10b89371609085db08b1370e2c082289b8316043414dbf850236f6108830a9b7736bc3a04db98a1e0dca6dbc6fd0e931efc38246bd8d7a1d22390c7a90e411c763e9871c9b6b10cc22c4db38b821a0c6d8c7a51b5f1f1c3e24dad864e0d146d5c1711b531cfc6d3c7d30de136963ed86f98f121be26d1c7d30fa136861a28d9f8fa21f4c39f4d9d86220d1405786ed8e8e05a435dc6bb0dd9366e05781691b3303cc6cbc6e70f8e1b426cac31102cd364e2528d91864e05ba6c7c3d30809) (q (ReplayFast.packedGroup 6 0x3ff628381fd0ab904160828ffb806a024a03ec1dd00f93fe625581709fef077c68e4ff5863e1a0a783c06d1e0d3fce1a1817c8f231e440964ff18a0215727f7c64108e93fb629183809fd7148c3d94fe98a1600ec1de83709fcf0d542024fe5817227127f1c5f70bb13d1e2558f469fc302e44de4fdf8d8601e2723c5691c8d3f762b486a29fb714042c94fd9809601e27ebc4a51f6d032624d80c89fab02e40b44fd3826e05827e8c50b0a1211522b7c56f09293f3e21984569f9b17fc30884ea9f97128c79b8fc99c1e12f279bc32f1e6d3f1e7d88fc59bca12f27e1cfb11f83379425f4fbf898203cc7dec6d70f153eee03b80f69f73124c24884789f6f05c4115cdf30979089e11582fd044d3ed66d18da7066a3e3c0b885990196103a755c4b31d56103a7d9c43309660e0c73b84770c4604f473e4fb1863602bc0b44faf874a0e8c6514fad9a96324c1d48d549f5713341b286b29f530c3c7be4fa78c8212d43504fa58c821f027d1c1c705b13e4632a8f9082e704f406581729f4318a46e34f9f89620d043514f9d9b5e3cf27cdc62b1799367e6cf86949f3314d40e8411f8876047a7cbc48b08f13e5603281ce9f27168c7c74f9182aa0b5a7c7c33509561a5a7c6c3d501453e2e20c8ddc9f1314340da4f5182423d427c3c31b1e6a17b437787cf1ef53a1e26d8e869f0b18dc38a82249f07181c15447238e4609227c0c4b71c4106ce28681b29eff190c35047238df21c8a79bc4a31e6d3df610282289ef7162433f4391872210227bcc6070d153dde1ea80d90145072e0e58e689eb3129c7ac4f758bb63b427b9c3290d293dc620e85c09ed71f3c79e4f4b863217b434047a59bba17042418f4b0f493d7624c84b1067e1a3435086a30b163d7205ec0bd1ed53dbe0d082a69edb168c34b4f6b817600827b4c28105553d9e3028f6087b30f642234f658e4a1f327b1c623027a0b6279cc4ab1e7136ee6dd86829ec31264345473d8e7a0faa72cce590d293d7e29881d09ebb14b470c4f5b886e047a3b5c6ef0ed53d6631486949eaf15042e24f5583420aa27a9c43308ed3d462ed82aa9e9f0c141554f4d8b463772795c4d31e5537766ee86969e971d741f74f498e4209127a3c3350d2a36940b846af8d5e13327a2c62b0c6631927a1c43308a93d062f286809e7f120c1f74f3d8bca3b4279dc6330d293ce61978f378c561a52799cf3307d93cd618a80b9025605aa799c75f0dd51cf639e87cc9e6314440d94f2f88b23cb622a80430f413cae270858e836301040d84f29827a188c16b4e35816603440b88e351e4f1b5437b4f25807206d23dbc3b90f6d37fe78882971bfd3c8e29181c09e43392430e4f1f8e3e092278ec4b10d413c4e2898f129e3700140db4ef18a2601147784f1983a63b140ea4f17807e0dba78ac513008a0dd2789c04506e53ba6774819c9dcf09047734ef38a0a0eec75944538086114a39bc75f0e6d07ce0f98ef29e230a5c7884e458a3e00940738e449e2313f40ce4f0f826e0aaa786c28105ad37fe6ff82f49dd33ba40964f0b807e1ed2722c24100fa39140e04f09821609e2783c53703a53c1602a82b903853c0e28881b69e030a0419e82d69dff122423c4efd826e36d277dc14f023d3be628381b49d5310cc7544ef79bfe0be277ac5250ab13bce29585071de307540e981b71d8a06d2777c513036d3bb628981b49dd701841dc80929dd31b743804ee78a3607940e04ee58efe12f2771c6ef02d11c4638c87109dc312f476fc7130f013b7629a81d29cab0a2472a4edb843213aa76cc48f0926102a76bc4d90b1d3b5617589f69da71494749c5010ab53a4628185270cde156a713c33f0615389624c86868e171c2c0e242d180aa0b426e1c49708ad1b2e36580d69b370a0415447d388161f1e04e80c083f307e402f80928f7f281c0a48a388f7b0a1c08f46cb8d961ab2229c4531b711ede03087888f6b14141b842dd867a0b723d6c52f07251ea633c85cf0ced1e8628583708f3b00ac3544795891e124c203479384ae14c40e9478789121e1a3c8c6dd00051e3e29b83928f1314a41c94787891a101a3bec31b1b351dee18e8dc28ef31404749474b9c4e38920cfc17f033d06660bf8198833b05fc0ce41c5830207121bfc34d06fd07060c081c0837f06040df4381869a0e0237dc74b0df51bbe3a586ee8daf1d2c36b47258f121c923b0c7890f0d1cf63c487608d5f1cf435746b38e7a1aca398c73d0e611ac63be86b08ea71df43a946cd8efa1b323afc7a90ebd1d663d487588dab1ea436a45cd8f7a17323abc7bd0ead1c9e3de87268e271f1c389470f8f8e1c3a3aec7c70eb9159e3e985668e6b1f4c39a41198fa6046213fc7a104fd1dde3d087b68db31ed436c46a78f7e1a9a2e6c7ad0b99159e3ce8566899b1e5426647758f2613323b9c79109991ce63c784cc890f1dec24347378eee121a39ac773090d1c963bc84868e271dd424343038e720c0a388c73706051c3e39a830284ff1c9413f420f8e22083a36cc70f041d1abe389820e82331b6408c40038d5e000a356c6ad00051a9e35380028d631ac400146b38d66000a27dc0591d210b6e1aa82da833713ec0cd4e4d80b2393227ac1e909e9385e1a98e1688df0d4c2374df986a637e212cc06504b1074e0c481d283a306240e841b7830e06da0d9c1870365) (ReplayFast.packedGroup 6 0x41ae068907d0b46434c37b409fa2ae308c1308b79066231bc8aa8c7701a241ac19b82811c66318485a86f70e42027c0dc90cb8486080c185409f850225fc169815b029a0544865406380c6027a87fcc7722aa31ba835cbef065a456c8ab8c2304c22de4637915518ee0cec87f8bef15620ba4639906b22c33d7c7cc869ea0d72de4068897f12f6335425b86a10d460ffc2d48d3520d6108c61e4edd80be3b728afc05f03a9457629285b6a2b7455c1358c22a2b31b9c0b25157868637828aac5a320fa36947c751538ae617128a8c309054d453e1f38682a29b1e5423b514b9f3213e40e7806908f5077e64581df194543fe87f8beea2930c4c34051478caa1a928a2caaf1e722a2a8a1c1ef04b9450609e816e8e47168c391513fa0fa2dda89ecda3206544ee19490cea2733a6483e5137862205a289ac60d214144ce3069131826e0aba822d045054d44be0378160a1bb0c4486e512d9d3619e273ac6431cea1a2a7eec2af055614341828fdd0b2544ae30581a7055d44a62d784ea872316cc01080e10721420658884a92101449e153830b031e080c1114219843242127ddc4171f75404e20e9012a24b0bf412151238b32092a890c6230d49447e1e985a90ae14476299840ea2370e0c1e2511981a20afa88bc6f32169445685a91139d323e22888c4a91b59443e5bb90b518bd44365538a70a217372c70c510981623662883c20d0b3a0922882cded18ed440e09982a6a2030c4483050ff956206ec5bc50fd8dce43ee1888f88a1f3034453850f78c4619ca87ad04b18e143ce8258beaa1e30e0c204438b82a60e2c23d50ef882e43b61ae83f2a1d710246f3825ca1d340cc794816ea1cf088c0c782aea1cb0c9c85250e38e820d12870d0531559437e8168a8aa137426c5ba50dd8652418286dc215061543660d5860b05510afe6d3871d057e18da83ec4ab20f9435e18990a2a1ab190c84a42258b02081411250d38e42092a868c0d116e9433e8528166a19b057c15750cb86160a9c0d48e52a19306ac30582aea18f12dc3514dcf9b9e1bda862cfb1158d430e7d88ae8a18336a40b74aa7a16a2a9a709c33102e103860708e12a17f0a9c85ec5db02420c7c8598166a177090c18082c4a173100c1ff83c2a0d741ac75250b7835204cc1574d099a6a0ae468450b581a20cc483250b38fa23b427d4cfa921631c6437550a7a162429c55750b185e20b945f650af8e3e42b63738166a15701a40e950a98c2e0aaa853c2e7151542966e68344a14736a41a250a1855e3bb422d509f827a0582830d061068942767d88b1aa137412c56350999eea19d284bc2811ea1425625b86a0a12731b48258b1ca1032ba48408b10a1230a142ec508f85520aac02081b4a11b21d443c84eaa11725bc4b984ea9c2b0a142fd8e14a1131a0c843d0630f9d41ae305906aa10b0f4c2b842bf84860afc0b65083863a162434187cd0d763f52837c65320dd42060a4816e80cf0c24141825d00ce008276dcdd51db60c2a83fc285061541f60688170a0f703445bb42ada08a0ab283cc38707893fde1858dd5042a13aa7f3c3571fcd34ce7fb8d32a0ef12dc34e5075814a03da839c05f039d41c62d884eaa0df1934275506d8626414a835c6790ce6154475250698c861f02833ced10242176c22d5065895205c2831c6bd068941863a0905f8dce3e2282ec14920b712a40b750598afe10746d89052a0af36bc82950558242116a829c57f0d05414609b845aa09f1f3435d8f88a09b1b9c7d8504b9b821f447d850499f622c82823c4eb2082073416a5045861208e2821c12102cd410631e864709d540fe259840a9e9b0e0c23d4e35866238d2778c3331e9907c60f88ef09c8b01447224f6d86663db281ec4a11b8d3e4619f8f909dcf0134773427f830a09fa107c183041d1b660c186d8a0770c6c7ea5033895640ca79dc32f1e75402e18f81688c7f12dc31f4fff80c2402a085c10b1ffd3c8e02c8f229ef70c747bd47798a561de2776c0451dd91e3e036878ea0730cd46d38da3095640cc0b78623027a11e281bc419097d40d635e8e00a0670cd434a4f51863e1b9c6d781671ea23b42818c1370c260aaa817c1c71cd13cee2538f3a9ce712c4739502d8956369c6d1816f057a1a52815c4a10979387e70f816e9e4f05c479380f4a053025c0158790a04f12f4812ce0f0d2940863038688a03f0c4c7a0463f8b5e18fc34e50118822131a807d01f20220cec8078bff09620d04190868d20423012811c41d01e540865a38a0f01a2131c2088c010afe405280fc33b201e2ffc2588341168e283c06883210916125c24c8bfb180a02c418f81690dca1bbc6d387cf02e205b4254813d17fa11e43208f41180540762838238a03702c480cc31f02d21bbc3e78682a02f19043395011867640442b98341168e283c0688321202b02c4809c0f30d9e1b446d3875d1e7e05c2808c33b141e1074600500f8676382a806c5a909d51afe35f81709f1302c40b44ea58c7e3a9275cc05f03ea024a74fc03903f63e2201ec03d1d3e3ae2805c3b70209103629a81d487730ee42064ef180be14d477850098bf60aaa23ec50908f9401e44e85b5128d4016302868a9c77018c0ac44ff806613fc71d4e4f802a393a1d8c3b10f41400e6f78682a00313642c94fff846e03127c4c2351f113ba627e829b1dd1))) (q (q (ReplayFast.packedGroup 6 0x22a4456887920b23e0243ccfb10dca368c6d38b7716f612ac19a816f027a40cc311862b167a1e36140878c90eb027c43c8875158e03441988b1b22ea2c8419d908102e21bcc37b86e70e4212dc19d86a30b32092417e8f8888d318b4218814908d1420624f90590d453e4635d87da8b9b1b6c09641bd8bb6027c85781bd013e176c857820521fe0cc42e6831b0d56369c88c90b517de31843bdc2811f211aae18d91968b9b176c85942bf863a0cc40688205015e3ec437286eb057e1c643bd8bea837b43fc04f8b1f037a0a047c89116837b027c19880d1063e2c6c43988770676176c5748ed10f861f243e68da70e3a0afc35d908102da05c488383010416059c80584b5028a045424080ad0d6621cc43b85db0d461a842cc85a90b5e188c2e7824b211a17340de84ed099901fe355807ea1ff027c19890ff232a0cc410280af1f621b943758da70e3241f43bd8c70a22f027c58f8b111ea2445a8cbc6e51f1146565909175163542ce8598fb0a3231f0c7ba517da162088a8bbd0f315d145560ad82a6a2731bbc8655129815e45f2892d1391f61448e0578b1ea23b02bc59050d3815e43163758719044d42be5bc8ac7218a1bbc3e78f7aa0d718b42188e1f8952387a3d2c41d0666168c3d250598b52416280acd9701ed3a2e73080051cad261e6f3840e839705440e5409f9bc209ac130809e92e731d41748bf092df181c81085730b7e0fbc29c848321a619c2477d11d0cb1090e29885b6813f027c121833b1a5e23bc428884d14e243e45568331202923be121833b013e34bc4c3915512ea41ac19880d111de0a04719896f12e615040588e8a92e74644887496f92de25cc62f48ef813e34bc19d88f311de2fac80ac41d202a15cc344868d0bfe12243518e1b225141ae45488ad167a317e25b86a30d4216a4837498784860cec4c3917720d606ec17480d1065a1e7420e80b1029203cc62f86cf096a1c7489186a2a0d70ba463650598b5e3f32697c6110b1a1a224c3c09f0c0e3e9c892868b031a12248ca88ad12be03440dd8149215d260e86d85b6848734bc04f906b068e416419880d10486260c5f8898718e20a0420e80b1202a03cc2b986cf0d12369c0b690b521b604f46318fcd0cae0b5a121c0d1066241f437986f70dce1b5439080b11f1203bc17e81e104854556892818d050223cc8ca5059813e22a44568b7b167a2dd48ca828101622ddc2a091931d1614ac82c4e8b9d16332a835c2b122e641ac5bd809f130e260c8ca9154a24b181c8108235055141ae196906b01a241f40dd86f30dee1b9c39091251f1141ae04f88a9115a4654174906aa32b181c810858d0b1608d415482850cf213ac29386729a5f34bc538519389560cd414082d5221a39ee311813d1cf54646058918f883a373a8b7c52722de196a835c32d18da2ddc0dd906aa31b107480a518b81620592206c47b00be10328c4c5991f1d461e0909185863e059a8c1c3850811027e04f8de0a30345a437946d9887218ec2fd90908d5b1b64356517f863e3e2204fc347013d45ee2da825c9cf30cd42558e791f1d027e04f8de0a2d30c7c82f409f84c2027a8b3cda31f1d443614082d2a1971f3c33f5073891212342074d2f955a45d45594c838c2e0aa215dc13d22d90ad63158f4683bf0e0c0e8c4b30809073e0ef8c8e813f459c04f8189039e0a040e882b505ae14d40e9801500ca017c15d4c81990207a464142bb85020aec69790598ab638560d58503055134be14090db1a5d0aee14090db1a5e0aec18590d120f608b42a08ca303ce348a697c28122d10ad60e782810569342629a806503a5074614081b914e22ab487c833122ea2acc719910d0dee1c8486541cfa2ce027c78381d11ebe3e6483981cf1f2a14ac0348d090d3e34bc755917a9a5f034415d4d098d3e45ca15dcc8503da337a04fc2bb013d33562cc840885770a0416982b582b60a9c116830a813f385415d809f056a2fac66a8bec856b45fc15a8b7516ee33562a0831f20b125d62ad87bb0a4e1a7a3cec4b7215d0ad60dd832b05d241ec4ba897718da335418f84b70d4642bc2cc83ff080604f40a48145027e0ad41258d091a5e1c7c211837b0dce1c3c3a781672016082c3ce517fa2aa45de1748b76a2ab0cac1748c6d22aa31d27b5c31f02ce1bbc7b5512180b6024c00380e2a15f0cb40b686f70dea1c84394824b217616648904e15813e459c870495ba2ee2cf215dc09f23020aec70a8fa722fe3e9c70a918523063e9c70a832b230e03440a4895b12be0c7c25b900d0d4643242cc824b024242ba8c3c32b01a205b437b86f50e421ca412590bb0b32188c34f517f915222b459e8b6b065a0524254831f22fe05ba8c2cfa71c2a06ec8c1c8f311de2f9485a831f22fd45f68058d9701dd0aee8be8b3d16f634ec15c84ab066a05bc15d86f90fb640ca8bed17d1a75460604f916710a2213418f91731c2a3e9c886917f8de61b9c0b381212192403625b863f201a1a8a8bec1bb22ed45ee59e8b6b16f645e625483351e76052473c517797d62fc48bac33122a945ce5388aad15162acc1959154a2e30ccc7ac516f89a6156a870c31f1f121f44870429f853e0c2a8b6c12102c145ae64781e71a2545a686c9040a2cf0394135817ca2cb0a0432182d4a2c7166435151538a72454a8adc52d1d0e196a869c6230d31) (ReplayFast.packedGroup 6 0x2efc1708bee8f3b1e7413090c2837b02bc0de4eef80923bba861d10300922e345f58ae9218616040c890d2a20701241708eef95b2412c5dd479d81ca1e740be4be5808a3bba3cec79d17de01241708bbe8f3b1e741a38b3d12b601245c6831905de2fb47d38be5216a43ae37990df8dce36bc0b382991da11e7602482e105d22ccc5de81bb01a20d1c8388fa7176605243ce508f86624492838c049178245d45dd50438c1213aa4b9c31f2272402a2fac09302c117c600c800b018113262fa84c90be123be2d5907090a3103c3d5c38308591aae1878228872315ac20740498092378215fccd7197a039c64c4067855601041544049809237b4024826500cd095e00d800d017d06960d2910284a30cbc04fd02d0dc9019e04f804904ae0ce4033828104a20afc3088390880b12ac19a816e87233a5c2c9425184ae019c3d58049050240c419c86890d1a17fc3088489091a3c841298251049e443416a815511dd0a8e309849b0d1d019e3d5839100ce25cc5594067813e02c442880670ae60c6c7d886e50dd61c64114822705fe079c86f4067813e2144024833904ae1a34244848d013e02c407280c506363ec482186e50dd6368c38c80670406088c0f3914480cf095c6ea868900de032418582a10546095c30885ff0092423c10c86ab0196037c12a80f3082210147f380671f9a011c1c2836ca11f464480988f2a0871b3c36886e72186404e19a902c9d3f057c4bd49879b4e25be19a8ff88723027c3d580e5018a02c4428825706363ec437586d50e320e443448e9f18fd0e4612b86110bfe02c407780cb01ee1044024833912de0c240c5821704a2449c2048133025e0d541c88eda92df095c30885ff0162012419c80f701de104406590eb0b6616b4879908a90a32ba452f82e916391eae04f80490672095c30390210d16423c244848d06120a043d58851164231c45f8832d208644620dec1bd044d2146024833904ae027c303908f06120a040589013013e095c303868b0162423c1418281061206342468489204215cc02489870e32089c0c781e7055e214409980e112dd404e12b86070d16123424490210ae6027c0248b1b066a404c821c0cb12df44b435547ab813e1eac4b74e9f82be3a7c157496f964231c47d88d9721e51eae04f82570c0e1a2c05887ab091a1224810896f130f1bac7d8496f8daa03dc0778411019644b420547ab84ae181c345848d091240842b9809f00922c6c19a841d202603dc06586cf0da21b5c3558da30eba1eac2cc896e92f7467401c82a692f3412c55646ab930e097212bc2570092441404f8257163e0c6c024897912fe25ec19e8281232643a437290431fba1aaa857c1e3191d095e072825702f91aae140833d1d2e0734126907f09d5095e024826512f2095c6f6809f2126012419e828121ea1aac857425780920cf4140809f211e095c2ed8049067a0a0404f90f521d21f0c768508fa11e0aa4283867884af459412b8450a1e7107405980f692f337848bb804904ca25e2824c9751873141c28182ae92f3012404f80e5187225e44be8b1f17de448c5588fb100e201cc03b832d0dca30f46f68da718ee3fe425580cd02de04fc0a486a9234a318261cc0491bda465c879809f187244748248ab318e21bac2c0871903ce089a61cc09f209630e28d3c6231e9930e6255832f01ca25b44b88aad213a02bc038807300ee1b9461c8da71ff205bc066813f02921aa462e91a58e9e0e0c1bd80c51975465e04f8ae9232e2c828bbc0491bda027c8bb8b1f17de448c63b8c6f1f620cb425586e50dd6369c36a8ff902de03dc065813d029210442118c61187a468e1c1914ca2ef027c8bb90f5a1ea2c828bbc09f22ee465e196902d063e465a8a6c4b32299468610b8f8ca33f12d4352519d854e3f740da519b8c661a62823c2810c1617ec82346aba1d21aaa8c8c5ad0b6613aa857c281215e43a48c882aa85830cbc2559033058205ba8ccc5730d11465621d8494a2fb0c3c1a25163827a06e416951198b06446289fc50d055144660599012a22f02cc8115107a27e31d2874c4ab066a369c6d190e89eff0cfc7bf4fdd854e14441554e718c4611fa33fc31d045239c433f47a58b32388238dc0d10e351c8e2bf867e8e371c8c83e42bf8552143484741bd8e361aec7d84049813e012415f81bd0d121a2c2b9848921fe2c6c20e80b10f4a2c847ee812123161bac36a80d101e51e9605887a4823303448094049813e2b1c5ba80af063622ac45382bf037a0a3407280c90d122d8c2b98fb10dca1bac20e86d50e321d7c3be83ef01ee0fcc1148227090a0264024802706c60c040c782af055204841408b3d04e607640ce86fd0d4e04fc08c50ff863602bc1028fb1213742c4114508186520d1265fc64305ad0afe04f909b037a0cc487f831b040a32fc840828122320afc5f750ff813e2c7c58d904f863e413c873c31f20a542be09081371ed62c2284dd09b16f14206057831b0dca1c5482190e6997f02bc18d82a90556063c8be9042837b06f46f048798b0632fa43ac53f0b8916e663780c50b2a160c66641bd837a21d443c85b90676081406886ab04930cc46d3871d02e2092424f91628b7321d443c809f06620344102831b015e42046388fb10efa1b94375871d0e3209242dc8228a10341f437986e722ea427243cc8750c0e)) (q (ReplayFast.packedGroup 6 0x124058829304c22cca149c33520fa03448c740719bc206f41308195052601c4357807722ea2ddc5ac83171f120cd425586e51b4e368c0b78f59206604f48d38b6a80e702c480a8f8880e306f48948293224e01c40ca82e112b501c60388072852706f418b8f890dca369c130822316e9091e1978f7c81d7034479340738d5e01bc80286e51b4e0cd4255909f02dd01c62f1821d0242065442586af03da07840f3807100e60c5c80286e50dd61ba435d8da70e3a1ae4393876901d6229c4558b6316d610c419a84ab02de25bc0a08735019a1ac41e7820f06060a4c22540eb8b460ccc1228247060203ac14e908f0b7d1abe80280b10dd61b5420e80f684470ccc83e41bda2ae449c0de8222851f17945d6422380922eec56c8583015e3ec43758719044e1b5454081e721e506f60de912701ca09e4893912f032a01247fc421f862a087c14b828f0d5d06f689380e504f2449c0de91392252212c584905d0dd61b54024909d032a03940588223083a45160f380f6a273449c897c5b9032a0644024909d01ca02bc111509d9e6206cc3444223818a32ca0dec195183e2c6c0c882230379423e2ed919884472c6c057804917760c5c4258c4b213a04ac37586e90e321c9c11382230ae60c048475129832a06f4893c1d9032944962599038a2470b0c0b741bf830211cc0df511d861a0d1288cc63b087211d23dcc7d50e3e1a6431187b8a22f081418a870e90a312cc428903e9cf70cf40e38335095640bc73d82d4a22b445458f858318dd44562bf85891635444e1939100a21f17dc3454195832a3782883cecf0de53c862878f208b43006400980e28a77168429d85c2a20b162c2c6906ea1ff190474250f98dc2052a87ac6430d4906560ca8261032a01241358a8121f20c5c05881690dd61b548118aaca1d717ac62750e1896e13ac83785af0d49175e2eb843b0515437e14482d49d93122476450d5802e00240604f919f22058a868c5d32165432e1888344a11f1a242ed829ca00b0c5c7c44f7d894e466a2f4c31f066217a27b8c38307913bbe8808b989b9b41743e88f4a9b330d146e6905c95171b9c77749878c9219da427cecf0e81212e24d90048f730c0413d89868f3700d40604731899e16da0cbc28705ad06566f0819714be09940ca4197832e378217bcda71b4625bc7c780cb05ed1c6e04881608cb70c6c8528fd485ef166412e42098b9e196a0cbc19504ca065c19a8a8a832f06541328aad10960124540884f015e0c6c1a18ded156612ac7c48583083a1b94375877d1b461b5438c875f0d72033406790f30452089c1f980290412065c17b85c50cd21a5238ac1cd04b906560ca8ac701a22c6c0248ad90e230c5c0588f89083a36622f4d11320f90656072819502f9152e19f9146832b02bc18d8049032a2eec59980d1040a152c5e0833b0492160c38a8f7c8a970cc438d419586361c445ba81950676152c3758f888a97160c35c84b70d4616647b8419586363e240578b7b066a21cc10486eb0d721d7c38c86d50dca368c84780cf019a22ac45383430b06089c0cb8195083a43cc1f982f7206619a42e242f789560cd43728da702de1bac35c8da305ee1e6c2a5859f099a40cc81685c50c5e0e9c3dc454b8dd61ae43728da30d3216fc28b83a70a950bde39886b3027e0bda2efc5df0bd21332847c33509560c6c88981708e23423c19d84b70d46166486583310e21432e868858321fd423e82686d1211e31c40689116a0c30c5c83046ed8dda0d1278fc43108911c46102904d1e3d0a4614a82910e22088a439c31510e5430e7be90b11fa942ce24d861ca1270cfc86a4eef8e824202767c31f21bd2ece143902e90e71b9437586370e3221ca4c3c2d503720912439c301051e088a3cec123024e1aca357c73b219516e60de90c28497141c0db41bd849606f41308b1f224603942dc46ad849a3b3a2bdc16f024204f489741bd84961e7419b82611bda1e7411d857b0d5e079c0de8b21130e2eca2bdc57b1f621b943778da30f9e3bbc87a90b3206637442ed86230ce6424a2bdc0cd019e0c7c0248b1b15b221dc4398b21176643842bd833521d2166c0b3827b0246049c3568636837b3ec40de86e50b02369c4b78c708d5f1abc6d38bb2a1c32ecc8b390f4a0e300e40db4ff995b20bbc58e4bb3863e012437287c31f62059c768829915b11abe4b791291641092e3ce804904962efc5bc8c6f062e45d463b8e33222a3182125c79d17661abc7198319066e0bbc86a90eb221d091e12582ff048d1abe3ce833717660394139821d0d5e4384882917e8d5f0c6445388ab16ea2dec7c483350dca15ec6d380cd1ff1178e324815508ba3c1c23d457b866a0c6437286ef1b4643a43e78f8f04f61a0c340859f0b3618dc2bd85e30d5d2ece0248b3320e238cc5d991812169441619886e50dde369c3e78f4b01a242d483e817102da318c24f813d18a219247424cd383ce334a881c15509663a12870c33117da0c648899106a1a7140c30f46098c1219e2861d0e11561417618b812b02cd2fb66e887cd0d7645fa557c32d20b92a9e0078005018129c681c86e492f30bbc5f6479d8f3a2ac45388de104c225e452f4a8b9bda2aca538c79d00922a045458a7105be2a4a538c79d14e22ac40248a8106322a2c1718aaf068e45cc7d39113154d1e766f080490f3a) (ReplayFast.packedGroup 6 0x19946c48d251aae0a5c0198ef71e2146e61ae8d52a36f15fc6bd51b58cde14042a985050a0e15440bc8689153e2adc33291b3082a34746b68d6f1a8e160c14b835d09fe392c26451b3822610b28d8cfc102c93f4624b8db49c1b3f44706858ea35f46148d6ce9902dd46ae33391489e1f0a047874dbb862616046dd917ca353181c34751a78b821ae43c251a5866a3d628d0c31702cd466e199902688d312a423451238622448a2d6c0df234108662d682189f6b12ac7da432f865e2cda8cbc32d066a2d12708c4a31c2212f2191c329064a0c8c5a25193863605a275fc1551d7d44d609b9134a2470c6c8914ecd83123b328c7cb011f962b8a8c6d03b15c53bee0978efa91e703444795181966e2d548bc8b4a9c2703447095177894a3f1a8b9c4b308ed21d62478874a2c7003c00280be9be737cc25f515995c645e457b5157864e45f28a3c45908ae18547595139866a1e7a886c21b0ae10116022836ea1e743cc648910d193d44be249848d08b144a618d8166a04b409425f51278622433a75aceb5081d448e18f8afea22f0cd453c50f3a1e635341cd8d62a21b0e6464a50f387420e9c6a150818626420277dc43b1df543ae192917ca18b055488650c39bee0db470b850f055d42ce2818507055142a609e8476a13f14141b942c5865e0b1272cc62b0c663062162ce5905890ab61888e28808b0114156508fa2b21e02843cfcd0d1d409e2519026a0fb04f4115507b86e2002c2755057955e2442792c281067e0b4a286c50d1e493bee1418efaa08704dc153501586223fe619383449fab275c55789de854b37dc1524fb7862218827d5ceed054b115c15284549f0b001c00280e29efb04846ca4f35a0762bf2781cbd9155e306a376c3110dd93bbe373903a9d4f357c6b583a11931193619f864d21bd39963cd8ea702c1393e192865a9c7705241154df39be605ba713cf15055d08ae252822b02dd372615c8dfe99a741bc3524c838502389a156c03f00860ab233ec5e50cf932065a58aaf166d2ece55789fc975b129425f4b59830e06345ac4b8d8626421c8a44b5989d2135c6414979894a0c9c35f495b894a36b2479c3311fad22b625283271f6d21d6249840e90e70aac2e78fdd21511ee63b084c08e3f0c3c18989d08d37122c2ec467fa0ba198674c8aae8bf30044002813a8bdf17e482145d5882a21d22dcc4e709aa1872181c49b0d190c0605c8583218a40ea10fc0b90b06430a105c20b043e12dc0ba8063136627cc18082e114090c0603189b313e63dfc1778a42841705d41054245893638bc345420b843e018c52389f313660b841778a051486087c03189b3148227cc105826113960644180884b145a417437587190b060912180c06313e626cc4e58191148229142c08dc10f961c64122c0b9044d082e19b84ab066a0c5c0318a41101e204c4f085e30b4628dc1228a45109628b4095905d08621b9437483011b4e368c3b4820b041a25bc0b7869901aa0504318862f089611242f78faa848b168c18b83031f1d08963dd85251cc9087e0ba8245096e38842d785a91bda018c52089e1043e28144f9833b0d422054408826b062e272c1028225148a386424d8a2d0172160c84d8f34844b081418b832b04fa160431b8f850dca1f0c71c829b02cd087e4f9833b0d4238cc7bf8a37148609ac18b89cb066208142dc8a450bce37042c087cb0cfe1c6410f82248b730c5c40a88111c32126c5168fd50bd604ac3b58dc8862b3db4181d0570fa909160318271148e12ac13589cb04ca278410283331482168c4f983150b72281413e83030e761c3c37c87dd0e3e1a6489182448b7309c4135826500c627cc52384ab1396278410283331482168c19b8f8f0faa1f643ed91170e421be413d824522c605ba180c3330dca1b9c3dc8636859714042848670851f0a3c8758bbe851f179c147425984b23a8a124c5a116b213aa0dec4231ae1065600b8e3a823b0b2c08e40ef9e0606dc286868880e3141c4ba4017802e004407140638baa06f403880e500c608d40be819503b2012419d85b90d1a1a24244849b0a221984350406381ca05f4038833b212a06542ea804900c603bc170897881df2e341748bbc80c701c42ea819503b216e4024864d175a018c26885690d1a42cc344406380e206f4130833b032a07642dc86530c9a375403186890ae61634882908b115a0cc4068918c80c701c419d819503b206f42dc86530baa0984180895b01ca018c5d6869b1766012434288f3032a0124439806f02ba0b4c1848239014a03bc36786d10dce05a480282fd04922cca5d9cdd522152eb67c0807080c7194c326833b0b423a2c25b8e210b52018c11c858d220a2d66727801b01c5018e184806305a5256e0ca81d90092074c02f806510e623ce83d82ef01a22cca439cc8103da334a2eac0e50baa05f2357c4b707f238822eac071067642540388639037a06540ec85b90e4e01242ea86af11a20b8447947278b1a180c34446af8676375480645d5a12601c2180c33b12ea140c2808688823b0474145c5d505150a7624d8454852705345d942918c1a3c3a0b5c873052205aa038c049224e01c45e08ab305260bac612429380e231c40248bc1062e0a4c20e8f8901621bac36a80f301a209845bd429380e201245e09139164101c602481bd00e22eec02483351dde)))) (q (q (q (ReplayFast.packedGroup 6 0x45ac0f081db1915067e0cf8d668e530a5414b8cfc86c303ac29383950ab90886650839b1aa5067e6a983971ae10446420884305be20fa03ec02700f9040e2f984cb1e0903ae276810d0a4e154c27681030f6e19248af855100d6067c01e822101d6141c337866504ee09e47758b8b0046105468e8d6f1a0e372469841039ace19bc276810d1afe141c2a980eb033e13b401e85270a0a354c1cb81030dfa1d243328d21006609dc11d8dff1e460ac41b0410389da067c28085070e5204440818d1d1ada066c65e47298a0e14142a980eb033e354c13c821d09fe3482276c5051aa632842a8803d033e154c283866f00520e6c3328d211afe37fc1588c42833f1404394819f0a0e46d20fccded04ed067e530819f007a03ac28285070cde3f942768c11153a2e7a0cfc03d0442141c0cf81f9082a30ca0fcca610a0a19bc0fc815f1872116c1758bb083f3057c5c8419f8aa2141c0cf91b5022234840ed8b91006e07e469d4b918a0a19bc6a98d7f153f111467c44ed8a0e19bc866419f8cde2a7c33285050a0e13b40cf4b8b8422154c28085071ffe08e20cfcd211aa635fc01982970992392c0cf4a9f844200f407585530a02141c10e82790b060434089841522c5298601e822101d6154c28285010a0e19bc8108e230e4e298454f80b9082a160c6668f091aed2a7e8dc82eb15a929865308ad115ea2a761ae8d51052e3452530ca61172a2a560c8830094c3160c1ae8d4e807b088407585530a02141c2a88a61152a301454790211c461c9c5c98bfb15e604ac0c880b90b06339c01e8cb0952b298411085530a02154454a8a9f0e4e2e2c52d4a958cde15442838501044229842a982eb1722408454f82e5152a188c324864315392e465d4872715a62e2e2c18d7a953b40841578c37188e048425383111ee642b43ea4a9597c240845c54a618a021ca68db822084df0ca42538d9f2101088607585530a0a140428385510cde188c530826f0e520abc0908221153a30041728bdf0c92190c61a8bf9188908862828d5304421ca433785070aa6149c6cd8d21236a076c1b0d15f1a75088611083610cde141c2a88553152a32841cd8b91151a310e6b3806b1bce30f668882b91a752e4633282b11afe37fc6904a958cde141c8668728844319bc2a885070a0214142a980eb14c209bc3948a9506260abc090862322662a841728be30c92190c1408c4918ae43642538b0b172235ec7b982211f212a568998c0c8e5319bc2a885070a0214142a980eb14c209bc54a8b9b15061ca422d81210c460b945c786490c862ed45e38bf9894e3dcc3ea8ab78dce4612394ca950aa214143948ba6952b15442a980eb152a2a741758c00952b19bc2838505156e2a5422d815f23692a5654a82971723141c6904a958aa603ac54a85050aa2141c2808a6104de188c16f8a8d0c92190c5548ab9094e3b446ec8f72956f19bc2a885070a0214142a980eb14c209bc55b8c0d05d62a8255bc5ed194929868108e230e4e29845cd8afb18022a54606835d03223452530ca61153a0bac5d34a61956e2a0c5508a61025602e41ae8cef007a32da55bc2eb0e53354c1ae8bae84df19bc2a885050aa603ac6148c43156e141c1758bc5055e44cc62a815f156e0d7464881e71a2903ae137866f0a021a242a880eb1886141c2828ef702ea292c5c886490c86319c63e84a70e52315422d913302f204845e29025062e10847e081668e5303ac137866f0a021a242a885070a0a3bdc0ba8b910c8631f43248c67094e310c5258729084212ec3c086e720ba366c5e24b919886292c03b8bf505c22f14866913319220d7462a472982f231ba390c49708a903ae075866f0a0e140477b826f02ea1a2469081e7194243346bf829713f103ae0bc866f0aa2141c28085531dee09bc390842300ee1ca432186410d122fe486680631bda2e441708b4317d20cc425080ea97f332240ed8c8d1bda3e625c8cbb917222f2e25084bb0efe2d7e6d38aae8e53154428385010a0a09bc3378ef70e42018c394842300ee1a2465090cd17960b845fc864918d6128425d87810dce41748d0905518b51ca633785510a0209bc77b872100c6108c3118f868e431a240ba8a270c4605e461e84251f0e311c321864117c230dc1968149155e1bcc37b86f50dce1c843948fb1160e09845af80d1037642ea7c3c4a5097e383c8194c339a3a079c64c426f986609bc28291b8994b0d746ad426f8cde15442838ef7194a46ec61991b504de3e1c86685ed174d09be137858916053e1e3378551194a05e4812842d144635ba619cef70a0e46d46528c3302ea05e48124c3382ea329477b85530a0e154433790cd18663fec5d78261145e2c2c7c38191015e32ca619c55100de3fec6198b65145e108419880d1094a3c9a8dfc4ad1ea546f624784c6a37714046bd51639a3a079c64d4a238836104c511502580c629027fdc5050cde3f960af845a9f0f458c7fd4d2589464092652c57f0aa205d465281790859329633785070aa2140428285531dee46ec652852702ea05e469290cd02be116c13080c51f0e35dc6668425083e3f927c3c063145a27cc7c389ca9a4b349402f81d29a4b34940ed8d3ea377079c69251b59a42079c6504ef78aa6141428085070aa219bc8da81791dee2a7455684131af635c42c4842d04de298277bc57f0686) (ReplayFast.packedGroup 6 0x6c0608441129a201c05884bb196e32ec3bf87811b4e1b9c0b28f8900620bec18b87df069205bc0b88057022a03343c84441888603f44008441016202e440a88250fd212ec3c086e70efe1db46d3848906aa0d6482e87f50b721fec196846902de42a440645b989ba005419b82811d8a09ac3f78f19066245041694441801a006c060849b003e0d4c65b8441198e1114656813b211e03f42e3444188820d4c006801b018232dc24d80fd0b721a1466283dd0e6a1dfc2e3c5c709762052220c353001a006c0608cb701fa10c42208cad188e46c44af4c478912316a400c00d0036030424d801f06a620046238cb7088210fc6568c7d198d311e64383e9087e35ec3428d7e9003200464380b107be03f440a8edf09752006006801b01823322221c489088613d462389068887003400d8801018202c466440fd81fa12bc1aa801506ae006c2218427080e325c6f680e2992f110c21384af098e12641aa8357080e032c0bc819f134224b425583111b5903f625784f506aa0d5c1a9842b080e131c07e83c5192d329624c84b1098d1ebe21383c2888713d42218179120d110e3d7835506ae12bc20380cb088613d400a801b062205dc07185b5128e12ac6d64c978932067c4a14c8d81a222c245ec0d111793226256847698ff12b4263473d82ba341a27acc7f0e7a08046bc84f50732321e1a98d5289eb1cf463f835509ea07d469644f586aa321c68c8c7f0e7a08046b1815d02be341467882d11b6e13d2643cc7f03f61cf263fc00d002a0e5439e810d01251ee63dc87cc98fb181c09d4c438c0a0a7239ec3950e7a310c8d9429d86a60d6414e4c5b86aa0d640ad8476986f12dc61b4c438f5e1cf61aa83530e7a324464a839719311cf61aa83530e7a0d541a98d470736357a5fcc4a5065a37ca261c98d084a20b2221c4af1fcd067e24e844306aa0d5c1a98359033e13142618494976336dc788444397f2127422183a3072e0e945d88355192a08046b1444397f22ec4221849d06aa357c1cd8399193208046b54bf986a6110c6a3835506a6350c5d8849d073a0e7c1a98c91040235325d8c443093a0e5426e84d506aa0d4c5d88d471a860e742ae8d4c97630e5426e84d506aa2ec41cb83a30aba358a5d8c39509ba13541aa8d5f073215746b5473d874a0e7c6a14443863e0d4c221873d129a2fe40ba891b064e2ec48714a6194c246125d6c2811edd28762548d908e7b110c2088353143a2eb43c08bb10e7a25425d6c411098128762088c4309811c860c181850e1d110e208872109821e043738daf230a3b442218daf1fea1b9c80583e1094a1c4a17cc33105f11c866e6811311a1127624e8bad0e4228744a68dcd153b30d44684a1d953a28742628d70943b12bc6e547218e4228742448c5a943b0d4c1ac8a1c98b72eb45fc849d188f0d541ab83530852101c07e83c4986f0d541ac8fee986b0d541a98c34975b30dc5d68c438f021b9c6d7900b07d23fd25d6ca9d175930de54e849d188630dc2148bf90e7a20748bf80b1188d315e0588f3298930d541a9855701220f1a61bca9d186d311e37586e70ebe1e0425f848307d91cf618f84c920a615fc241873c988730dc3d7c4c50f5d30de1a98d4a986b10a43d84a9d953a12725f0c0910ab52a76208835306aa0f14047867b09c61354006801b0b1e030454e8be097f3138c26e84d509ce2054827908a91a3205402488d097c30d4c5f083e71aad2f861a98cb897bf0d4c1aa83c50832106c047881c97631b9c6d7906723092e2e0aa87a68f63023c1e2449d8f6224ec5c58bad0f620d4c3bf87810dce36bc8c2900b1da23fd409085db08b624dc221849c97530c7c3738daf1723453c8054b8b8f6224ec20c893e943b287422a4a9d87ca0f8c80c4a618fa23fd23d8c1770f611c861a98359092e1c8450ed0bd08ad1ec6401904f127d1c861a983590e41127621e867b093a372c24f83e10e691ebe2618dca8e63133c800472d8c263c3a394c66b15091c163358dfe8e0315a4398858e8d8b191423a45f383c23a722e3c4bb009103ee07d8e5e89fb143c7e844cb82562872264c4190afe400a1dcc5830b12292a1b0c5a30f3d0be621280d104790ade19384a51c550ace18e8581200508f625286be84430cf4669403d8abe00f4293855c833b12647bc419586761a82011c023005a0d82011c6650cde0d8401181d9072a149c6a98d7f040208846508d67005201ac68882b91bfe040e7fe8d2080470d84011802d83ee34ea011c02d004629841008360804719bc6bf802306c207f46904023872a01ac68882b906c207640758665052e13f40118373087a0bd4396872b0f5e1d240814023804637fa080c04300f300ec0b0402d872a01e401683b9072a01ac746407981d60dc2016c361040200b4332866f01d60d840ec81f71a7635fc1a983950a4e37e41b88df7087a008c0218d211bfe3c44394912f09fa0ac437e87010e061d243d886c50be6132c2e3907b004601340e080790476039421684af1fa2198c2d48f85081d00b63378d7f0cca03ac1b081f71de607641ca852718fe323c64b8ffd1a420a5c27e802d0e0a067415882b3056e0ae437e8701190e1d2439787b11e460be411d8df906e210f402184c9225e0c4c70081130e7e37d431b8ea9047a321408081948e0b1c1427d4a619942359c1cf8d709083)) (q (ReplayFast.packedGroup 6 0x30c20881750842212c27a8119052a200e44487f5894a3f0a14ac0c302ea10840da80fd093a104425184bf0efe369c1aa83351f0e05bc311813d08f60a523e2c1ed03d2322a27ac11906aa0d5c2528835100e12fc3bf87811f6a1b9c244905d1ef21fd2210c0fd018610440ba849d023212743e284a3084106d60ba82650186104407e849d0d3e13d40da83310fdd1a7e14e8f8089eb06d43f7883506c22072210c19f1f82246a0dac1b5111222f43be41b5894612fc3bf87811b461b9c7d8887d1eda2182063c33b0d3d030e07e849d018e108406384dd09aa06d42ae81b504020d4c27a88031a920d546b080c7193609c41cd80c29007138c26a8592836b138c26a859309ea031c1aa83531ac235246b9839901860d546b083531a920e6426a801f002a003400d826904e23b340da8d33108d030e436800d0036030c735880289eb031c27a886d0b0624fa063c82d09c613542c9800d06a6006c6bb80c7188d212605887e8905b03f45ef849c8d071ad4341480d816220d23fdc3e91f7d1e9627a89468d27128c34946678f4a19ac3338d868f4b36343348d84888314e42e143fd86220c941a243dda34e13021accfaf1f590bce07e817c853b03f414e817d05e60a7407e849d09ea10a4656429d85e6104407e849d09ea16641ac83dd07fa1e9425f877f0f02368c373829d02ce048463e89370852110214ec2fb062e1a5c46f89590c260a723d2c0fd094a1272220c1671f12048463e880687fb067c20887c51286128c3cf8429097e0bec416905f0f01087e18d821e87bb0ff40cf898d09ea250c07e849d0232215426a82f308221374006801b094a12fc3c086e72076221c1ee80c1105a09ac05888590ab610fe2a08cca87bb10a4179435981fa1274179841109c613542738353087a0d6408c83fd0b1e185c26084a50f0235ec6a98d7f07ba10fc38943fd82ea0bcc1fe80fd093a0d0c20884a50882372a1acc0fd093a0bcc208859909c613742db83fd0f4a1fec2148835094a12fc3bf87810dce3ec413083588ff703f424e841122711f160cf89a086b30d541ab8fb511110bce1ac835506a60bcc2cc83590ff603f424e84f5094a20343bf8da30f8a3e3c1989006901b03f424e84bf084305d421047fb81fa13d43fd8907127e0c9c3e2877f093a129481b47fb86aa0d4c17947c59b46369c07e849d09ea0d541ab8353094a05c47c780cb080e12dc179894686b303f424e84f50b320d541a9811906b21f144c88947126a0f0c193853921961d1435c84190b851f1607e849d094a3e3c3ed876101fa12f424e435982ea03f424e811909ea0d644a3842122710d661aa8353078a0f0c2ab80fd093a04641aa835902ba45cc0cf880d0f8a1fec41a480d81fa127408c89910ff70cd470847c581fa1274212913901fa127408c829513411ec620c841b10391e9607e849d09ea251c49f833508321e7a179c2f307891cae09e8bf88987323440e42f389ba13541aa835317c20f0a0fcc3131c51046661b811912c6128427a893f06aa0d4c0fc84bb08221ec43e241f9823207e4491819f131a310c4a88c3712c61dfc3c08da70dce2abc6c9905d11ea04f449d88d483f31fec08cc4f5186e07e40ba82f302322272179c1f9098605d425287c51886201c25d87810f0a1b9c35c905d05e6181c3fa4119894a109408c87850975046600684c31886007c0fc84250d720bcc303813b0daa312408c8c37003e00548498ded02b2058403780f501a22254450867f111911167e0905c823307e42618175186e21244068119119a424c17088ec85e719e4344868b0a7215cc24487a50b7d046627184d50c0e408473a85730b2623b40588261065a04644524295894a310c33284bd0f021e1437386b9052a2524406905d084a2334303902122a619e214ac34309aa007c006844508623b84395886f05e60a3409d81b719f20a54690486f89ba007c00a82b103aa056461e472b86aa359c27a801f002a003400d872b0e9a21bc1308ecd1c9a34ea437c3531aa6095c1ef8cc8888b1e04373877f1b4e201c7d890b510de098445041f98986310c61b81f91292243418884a1097a1e2c35e8ff883f3130c27a8c3706a607e449c8907094212f46a987810dce41746ca88c7088a181c6bf41f9989230d40fc44c3833e24b40ba8c37033e25a425084c3105a12ec3bf87811b4e1b9c7d88887216a098445d492d9f6e24b2656c93f120e325e20c8c8786220ada473c4a10991227621089391006128425d877f1b4e2abc85a88e720d22272210cc87103a108449f4c87884a107c4014a238832288a54ec75f0f09265e065841112f1246e4168fb1110d216e777878090ab067c4cb47e389ea241a3efc85b107a1f8c8ba88548ed741743b5844a893b1f7c48d8311093a0c9c867497f850225323efc20b051a1f7a4a6c607055524ee140833f197d127627a893b093a25fa49dc12118fa253409584f5153a24ea63ec35306b2316e24d8456988f352c1f48cc092bf0a0419b82d291a306841574825a0763794260481586663842400c425097d1fee61b8963094a05d440e87fb09761f161aa801506ae006c20884b71bda1f123fdc77f0f02369c37390b51f6222c4130887c8fbf05d446847918f0236bc7a545c7867e45922dcc41b097d11a609e8d92888718348284441893603f41aa800d06a6) (ReplayFast.packedGroup 6 0x179c2f689528acb139426b818b030e17c41fbc58f0471043e1fb8eb4818315941074013818205e4090810f02ee004c4028829109e1ff2402c179021e004c402484f864e447455b8740900b2014494904f123d03060bc810f02ee004c06089291052201619390608183043c0bb801301820c9c18c85bf909e0d12060c7fd123e139426b800b003215fc05880c10b1e32bc14c8972821f05dc00987f311b205e4461831121ca45fa009c0131ba9007617082eb11c5004e4a1801d0016212c09d84991d8605dc0bc884b003a16fc24c868d0642139426b800b0026109c2c98861100a1b9c3a0889f02b2058408788e905be23ac3fb90b5112123a682b88e2913f0c8419e911d12221ff485a8898900b23a4403833d20ba255c4028223113d21863798da70dce1cfc88e88608b7f1264346884b031212b4263817908ba23a43728da70b7d23a643082df20ba23a2430d05d121516fe0c4845d02f20c8426b800b0dd61b9c35c87410b7e218416f8931121612ac095816f0572109c1ba8ce906ba240a430d01511c511760aa845c8b7f10440bc85731c66190443686770b3214e42df886105be247a4a1c1791186250c37387412029250e0bb90fb0fe524fe3028db4927312d487f493789be0624274818d05a60b6419f8658911703444454935815e20da496c65110d9248e3098efc9237071c701490d9486291c3158a0487730ee44e6857f13a1241e18f84a5099103d607a88f59f7a12fa477c049144123b62218df72265235619390a31c2521865ea88d517ce05dc50388df216a218246fd0fd0de523562588641032a2f541888fa706822cfc190886d02ee281c068889d027a3e2474c816c919b106c15b48c781a204f40b648bda29a102409e85991cf122ee2818dea916b3ef407a48b1901a1a82452c5eb08952286328864b07c52276257847b08f20fe424584c6912b1294709488d86264222444c38322e5221e32085f7107a21b2440c43109763944225487d82422ada437cda71b2521b625a869c90c337b459f4859893221562138ec28763126425684c71c4618147e88f431ea6010c1d848498dce36bc8c28dc50d01211e25884990d422034351476b82561daa41ec5af0b520f8a408c063102120e625b8e30906b022c0428020905b1a2c24486a11baa13b2412c7951ced207688787270d1a162c1f1480d8a5a1a342b48420900f190c739452f8ad214bc1f1480386263fe2400d1852052402a3f7c4a51be51fa625b83d30b52102a110c65f19061962006c00d04411f8e0068ff68fbf00348434245801a09122f7c00d0bdd1ec600691048f4b0034870474b801a411a35fc00d23211a7e00688ee8d07003482c4625801a40322dcc00d18bd038600680e089eb003476d44f3801a41ba276c00d1d4913ae0068e4689cf003482044e3801a37c226ec00d1f9902f600680bc89ab00347ae44c3801a394a24ec00d1c5d11ce006874a8843003470c43e3801a13aa010c00d004103ee11b80fa86c312d4320869c86af128c341435580760dba1a9c51b0f65043e12f8263012501f60878406809b013403e43498a4e1962084c10901890bce53d8a7d05ce2a1214ec3270dd90a567008da90445092619d919e838b157c29384ed0ab903f60c88226818f173c86f4015802a031c65e83e3196d031e1f383e91a8d00566b68cc507ca353a006c00d01fa127445680cb002a0034063832901fa12740cfc4a5055904662308734818f1e9407e8119018e03f424e800d053a0d541ab84b303be265c2074119801a0c443d2808f01fa1274006835506a60f1420882b6818f25ac24e80c71bca40aa063c00d062220340b4400d818e30d400640e3850243a2006c00d0fc5031e00682f28187188c81e401b89621a72006c1750019005614e835506ae0712006c0c3002a006c006826101c5003607e849d001a1ec440e80c3053a0d541ab8261081e1fbc25b833106c220d2006c0c304c203f424e800d0232129414e84e309ba13541aa84e704920a544588425033e22ec25f884b0efe1e0483988a11b461b9c7bc905d018d0a5607e849d0f6203f424e82950662129426186be852b03f424e84a501fa127419880d102e2369c3bf8800801b03f424e800d01862624212869f1336098419a83611169071625b840e818f223446f805389463db2006c4f5001a188c33280fd093a0a7427184dd09aa005427382950ab6074c12480c70fbe1084252829d06aa0d241a984250a8212fc6c18d551ad2337c69e87850a3e014c45e818104820ba435c81c50c4a166c2798472852b09ac061401f86660d82006c0c3003e0054006801b052a13d41358ecc89eb09840614295853a030c13082950cca03f427184dd09aa0d5c27382491f02214432c442189ba138c27384d50492130c66e42958cca030c26e84d504d609842ad8295107a22c42a08d86852b137426a80c304c20a7427184e7049233846c582411a81095e25185b8836b073c0ee81eb1a79030e0ba80c3082203f424e81b5104a1fa20dac1b50186104407e849d094a12fc3c086e71f6221f20dac0fd093a030c20881b50d3e200a0dac1b501fa127425180c3082212fc3c086e7084205d414a84dd09aa156c12b8fb1110215044248cca88433ec441c429582ea030c20880fd093a0464210884b09ea0a5443e899109463f0a14ac0fd093a))) (q (q (ReplayFast.packedGroup 6 0x2e005889e8b73002c45f4591801620d2297c00b0a5d1606005883c8acb002c45044f380162032276c00b103913a6005888689cf002c423400d80160032272c00b0fbd0916005824489c7002c2f744df80161ec226ec00b0f49135e005874a89ab002c35f449d80161a7a239c00b0d051086005862487ef002c2dc40e1801603821f1c00b09e50d66005910a85ef002c27641db8016139a0e7c00b09c5066e00584dc817b002c05e418d801613520c5c00b093906260058472830f002c210410780160f8a010c00b0041013602a8e94803b00bc47c401381723ea481d400b8026139426b8113020e0134136800b0b260052005c00b09ae0dc41ba88dd00260134136826704e20072026c013022604340c584df09ae002c02683710aba211407fcfad06b235d41d38c9c809b062c0098113020e214c0c380ff021a03940c48395031a213420c8d351982336464e804d1c8a1b0c37f819b07b9061e26b800b030e3474659841507ca10644228d17109a23741ba401d803a073c188832703b6079620c82b683b7196c43d41cf923e21ac10f8898836b045401586ca831b05dc009418b8312061c420810d002502fe0ed8d3c803b139426f84d709d2245c8468e4f115100660da81cf1a2607946914013803a382c00c80130aca0984442801d131620a421287f4803315940c4818b031a0fdc40c80190ffa20c41a3826105ee1f9c3e18dc08033007425c817d003a06341fb881910221094009856509ca135c0c4800b030e00641308591017e1604420806f063e01ca40cc3f7031a15940c4818b1032247c4c7834704c20bdc37288609023159412f826510d624c425182b287ef37b42b2418d803a027e1a18e0a803b2044410801d0aca097c0098179013d007640881790aca208412f8189031a061c420815d02be39a41fb801c813f027c4214821802605e404f886b123e1ff482589288acb20840098564904b2e4425f4821904a09d23fbc5e717191f866d18da709561f840b742b3884a0aca3f9cdef1e95196609e8e708b0320dc49a858119991686213840a8027168400983470ffa0c840c483110cb21fdc19f8831068a1cfc3f6cda71b4610143f0cf63206519662d08013068e1ff432c82e71041196600983470cb205f2009c5a110321f8400987fd04ca09ac3f6821f0fcd004e2d08189031a0d0c00983f710ce056c41082d305ce1fda009c7fd0fe60bb400988208fc316843f088250ffa24fc32c82f1104124fe412817c926f10cc2598925871a1b12009c01302f924463d0845a9207150c03b83ae859b0b34163830a91fb045402786a68d97013c04b86ca83e70a1c08f406d80da07ca082c3c1020923e608a8ee891ef18f414482d68c1303ac30440238ce6008c33c48eb864e0ab2474c64922051006248840082230cb4481401d803a0442471c49718fd237624b885491b3126c49f48d7866e380a465c4971e8505ae18d816a8e970cf43a5404588de01123d2c33f0f49230e0598fba8b730cfc2dc48bf896a2284350489f8676227a458c4331111227e4588e209123130470791a491170cec7d3487183be124c73b4867831a061c7c140e986220c9c2528c87068a03a46d548638622366230cc0b10c311006249840108e921867d8887a8b4320942d0485f894a38d2412c3471ba9007600e88c305ca22fa2d0c5a11bc117c61c188248b4312643468861222605e407285f101ca139426b859304be02c444c85a110bd2186889865902f2249448f80e50be2137c26b855b108615040588cca90bf0344655483f81a2201620e910921f519660ce80128c3322542c4c0d11b9d0fde0c68187054d09be2ed88e284533e5c263409f813e08a4137858907ee264a2c4c09f04de08a42c483f7864e0fda2c4c2ed11b10fde26b84e90c320c441a28b8d0e82201437388e884df227c04fc1890452004c22e809f095a06340c386410d3a455444e409f864e0c440c68187054e2184090899d11f2027c0b3422987ee08a4137858912ca218446b8ecf05be1bcc47b8937027a28722c4c2e705e20bb42c48659043a0d0c0bb82748cb316240c4883f0cb2217c438886310ce0c947008f250e7e04f46d3905a8cb30c44136886111961fcc44591108b13162432c825f107f218441f4659831221c443188671e4a04f419384a9218240522c4c6590b1220641938d9c8cb3099c4298589864e36ea1fbc891045308a400988d905da264a114c96704de062411483f70dca369c55788f90b8e227a1fbc31109ca135c0c5818702d202941fb4229910a0c4481d80b90cb61bac17f87190b1208a2137c26f0cb2224643080128cb3004c1888967133a0ca432c8013062206340c382a70242059c89e86e48cb3129c0c4818d030e188c31988f905b204f40b782a70de60484856426f89be13a432c826f11220ca446e8965094e264c0c482d9027a227c46b910702dd2376448832909d2137c32c818905da0b6409e889f11963d646d28404912326640c6818705da224446e426f84de23f4173899884df23ac4c9896511ee18cc13748eb85ce23e4475862904dd242e6f1902a9207052483548e9a30a238e0908fd08537338c687829b19fd232618e84c8913f06340c38891854e04dc5ac4861831a061c427d0bf055116262c4858313152016402899311b217ac4aa4805900a23242f288d6900b) (ReplayFast.packedGroup 6 0x42f41544809865236847b646b58d6a3d020dac809107206d442b84a5146e12640c487fd110a284c50182e71475215e42b8a1306220c9c4048839036a21ec24c868d147215cc1a287450d72221451d85d510aa287a442c63f09d921ee0be8857901206d441c818904d626c451b8a39206e10643c087850dce1ae425b8f810016166451585c10b8641742b9854113e2408451d4839947a20e45098837147120e642b84a51071215e51e8857146e28e40bc8837142521de0d582a890af28f418f84c9147120264048a13064e196c4e44809901227240da8189146e129442b41b590ee28f451f81b513be28e42d18f930fb61d842558335206e28dc6f48499095e15cc8088ddc90ef28e451f81b513be21c67c987d510d736bc87348678c6e09ec87442c1866a369c6d182c10c6d21861408f510ff121661408e7a907305e451b482b905644da0daca3f066a06d44e48859146e05e441c4859947e06d44e484ab10af28e4421c85b206d20e632d8a12901327248418a3c836b0d2c11d8335101209845098311068a1cfc3a08da70dce10144b781b5226d20ae1a581b5836a3652128c251226d209618390e88ff31bcc3ea9033080a1d96311813d0f191d8e372877f0f8620921a5c82b06951b1628285808d37143c1b6463b9f1e25bc20290330b32032c09e8623108511ae2e7868888cf16a42dc43eb89d21a6c2c04351867612dc41c84210c121a82144c2891fc50d3e322863b020d0d36219912486970fac1a5898509560fac1a6891906220d2c4c283290ff10d360ba83eb08cd0d2e1f5834b123205d4233434b87d61d8c4a5834f12ba0d2c1a88311064e11ac4bb811111e20cfc36288cf05020d34372876502ce111c423c1210bb63da21a6c4a906a20d346d3876d02de3ca423246c586a21daa235c3eb108e11ac1f586c512fa0d3c4ae8763129619fc46788318c0e19ca235c3eb069e25742548351069a188c321846b11e11d8e1f586c512fa1d8c42589768ec70fac362897d096e002c48c8763119e0b9c39688f08ec70fac362897d096e002c17689188cab10e4848434f869e12d41f586a110da0c1419d8341123222ac32a83eb0d8a25f4345848b0bb21a241f586c512fa15cc00988770b1a160232ac3eb069e12d4350833b123238cc478886d0d8a25f416f8473119d0fc62b5868c869f0fac32a88f10c8225dc32886c512fa0d2c1a788310b52159417188cf1a5e066c43b8689063615cc05c83f11dc61d8a418c3eb0c8225dc25a8e2110622462429c58d0d1d21361e984948d8b0fac3628919064e19ec42648138db2432408346c587d60d441a7881312ee222c4ae84a90e261bcc1f5888b12ba424c362481387d605d4409804917da233a426c3eb12e22464312897c8d8b2abc478417389660e34362847b02e621d2149c0890526020c0104847a12623c2235c149155e38742354845882612fa3f0d17d0fc21cfa421cfb9207d20ce1c7917290630fac17382ed11e21dec467482b86a20d3c2528ee08fc31f840e382789053242c6e8400b8936002a3ffc4b700151cde1df8d6288cf018c40943eb82ee05e41f584670e6e24cc1a5834f0ffe02c41f687630dae37b444d892110370344811446782f20fac2338905082e20a239bc17907d6119c48281770ffe105c255834b06a20d3c058873684df36bc373918504de3b4224fc4ad1d090fae1f5849e90170dc4465449f88ce24f440d841710610fae41b849f108e0fac193910102ee20cc255884487d70c44193834b069e329420883030ae60fac8318762893f119c422882b095212ac24f84671016251420a88311085202e24c846706960d3465284110d7e20c46a2842b10160fd41fc84710d39211e233882b9282105441881771055211618883270ff1210e0bb8832907b0d0427348378afe20d6193888c8ed717ac3b5483186960d3c62b90fa905305dc3ff446790b2119a40dc17710351cde39b83ec90471dbc06581711e8e1be431187db2312109c43848218c8239da40ec5e51719206632a847a88cf119c40c881d02f2244a40ec383069a359a40cc34d10320e0c6b34819864e05dc880880a901b023c0b047f986a20d3c83184868f47179471e901e8edf0e0c45e4467901a12a43d1817902ee12a41a8834d0de61d043b78aaf08ce119409e8623103223ec3fc88e51c26224c3e0908111fd2066379817902ee2064415892b1c2622e47808fa311b60bac42b481982ee0d441a784870e4a1bbc3e690990aae20648c381609033022c1a5834d077e3bac6a1480d89520d441a7880d132a121c377817722fe208a406c351101a2046316832d0292387a406c81109520d441a6834f11f605e4472880d0e4a11943e691aa902312a41a8834d102218a44068464902312a41a8834d069e204438987250ede1f342338465027a05e43118dd1235624cc462833f1e1920464cf833f096212a41a8834d02ee05e4415892b0622203423286230d4a23542da88b8901b1e8c3b747fd867e139a3fac6071ce91f9e0248a448fbf328c0f08d3c8b1302c42c48e128f63095c3d2cde520091e8e1a783510e251d2e2e187a31f1d0a3e1478bbd189a17b463946bf89321a7e237868c858723bc5d2424b9a760b0c68840a3842e028a020c04104951a0e1828dd68c4b15fc4464569884a3f0a1c8c569072117be284856b020d)) (q (ReplayFast.packedGroup 6 0xe0c88c854d020e0f4c03783c1080e032c07ac41b01e923d625283d3042a210401f82350822421425f85990f021e1437386b90162263a011c7a91c1609ac25c80230a0619bc2ae8979071a1494249842d03a11ea6705826b0cee19248a5867911161ea4304860d13121f7c83880be8f53382c13586770c92452c4458991131202fc11a822d0c8a1ea433c8511020e42143ef8f15217223d205fc0bf03c607a468949919c1609ac33b86492296222c25c842d144634d44c481e31ae925ce1c1911912e6153427688cd09161a24337897892e71c9c33b86790c9219141a7860721b625cc08e88888e0334ec0f18d78807f077c88d870106ea3c5401f8238817f02fc691498f8b86402c4798b7e91eb022c042806f0706129447a9173234610ec2088591098612fc3c286d520ea3e3247ac4b3029e197c26183d51f1a101c052841111ea03da4c4c41b131126362678ed69317186488b823c9313186453b825714f113e627c8e5b08f52616288834e8adf15bc2db49798ce619dc281897892fb0e3c23d4979896619dc23a8e77071a157226dc61914e5031e32486730cee140c30f84db018e42ac47b49779c6e434a2ebc5d7061525ce21c85d70fc50a2e1a7828b21b50b360ab84c305990fae7d3830506c219041f5492d8b5e24b21f5c72707d622124b4c9d912d22852492cf7912c6122c244892492e30af433649238936248a4b5cbcf06ba2f324b4ca1b12cf106400f4965915623348d44963919a40824aec60b01d619e2022c36d0a1e0112240c48109790fc6294847a86b30fc41ac49598866126c30288d91e5a388a4abcc1320ba2e824aacbfb20ba2e4a449c48b08721a2c449868c92a727ac5088dcd143125466e68c04929736847b9494987c21c4a4a3ce3f128b28c44fb89439b9a293a4a0c4b91261214e3018852927f0f2449ec3c5126b14141ba46c58706077c88d86c5079124ce19889d8926310b4495ca231ae124a653682f9154111fe3ca847e924324845ce8c2d0bda303a490ce6f173e17945ca491f865240b43bf48ab89163bfa0eeccc919ba34ec6508d211afa077472247df91561f7a45ac8b50981112e2f2844a865f0ca4199832e923312e42168a23057d245e2a68551020d244e1c6864508f5242e21c847891ff13047de80f691f721d48b948f982aa3c0232fc1530cbd224e2c6861c8efb0e0c75f47399ebe3e64124465f829e0082235c41914910f7621f81b50efa0f7413084b90cba129425f877f11f60cdc44943dd9bda10fc25c826b0efa06d4186865d0e720f7447f84c10f021e1437386b9200a3e041fb85991a5e170c2a08bb687bb06d439c843f09721974186833b1f0212dc2cc85af0d420f7432f857308d51df621f8261036a10fc47c84a5097219742c4890b16e60ac419b84bf0efe038c3be490b897219742c48b7316763e1c482c2bd17f123e6186872711f210fa47fc8f314dd23f637290048efb1dfc3c08da70dce1df444a80cf019a228c5b98b31080a468408a814b024e18e247dcda71b4622545b78b731e6e2cea449c893094a197425f877f0f02369c6d186e7112a40145b78b7316623cdc0718b3a91f30cec210489398c631748ba8b6a8efb22544b78b728cbb107420d8c5c8b43076c339443f836a444c47c81b5182e10740be830d087e2bdc05985830cba306481d877d0dd6032c3af86b907de0f3425785c10baa16642d0465d982e06d4186817d11f210fc57b85830166107424c819d172e031480283010dd61d7c1f9885517fa0d746048605052e331a21fcc17107a307425583350422107424c88fb18321a342b98ddd0b3202c444980cb0cba0cf412f825d15221de411b843e8cbb30745e8865d1cb208dc66748fb907a30742578499033a13b4425868d172e16cc60485730162401444986eb01961d7c1f983ef06ba0f342d0c5a117f923e60da8c17083a0c340be84991696226c2b9868c91e30f4c0c548ef8e4e0bda25dc35d0976239654e83f291b70454467c14b0c731b84001449d8c721272466c58d0b16041a462c2131f1914f629e857d0b8922fe60e8e5917a1215e6348f4517cd0c3645f803d061a06d442b8c60861b0c3445fc179007a306c88981b4917b0c5c0b4430d807a31840da8c67061a0be41308b70861b31846338425183623342528979061a40dc0688bb90efe2dc445e8be9067a37b414090e918d522f6172825f155500f645f81791179008e3398023007a19e245ec1b5222622f245fc1b5117e018a3bac6b10ee922fe0da841b094a228425f42579142095a45ed04f182d22e674c8fb0915707b485748a9863a1ad2450d1690f011ce64798b6c8dc712ac1938625062622345c683450b0a15e439f8da31ee63e3c2d3c51d0b92169c371873886970d2c47e46cb86961b2a400c34b100106fe1a581be80ff0d2c03f45df8696177a3cec34b0f39000e1a580028d670d2c35946a786961a9a000c34b00011ce61a587388eeb0d2c3ba489f86963a82266c34b09991dce1a587728d630d2c35846a986961aa244dc0b110f522662f68e389127373c4b748879ada11bc6a3487b81a203cc36786d11b4e1d7479f8e12844341fc110429d86321322074c0e90539215e2528c670ad22c5a210c4b708411aae393842085ff196c2c180b920760bfc85886aa88431a8431c8420909f0684140884e9073) (ReplayFast.packedGroup 6 0x382c00584a5004610cc08d85e3126e25e43118609008203d410a83d312820e0c458813d02ba21043ef8235068e14e48428599010a436c13d84190209010600580230022046c4dd8fb30239002e705888b0022008c25a800b0236191419d8041011622c40ae8064811712e42af8a23085a35d40f18d34808326d448389b8807f0c7c26440238236008c3228e0b22960cdc0aa914b1e0e19f4684847a8047008c01f80110236382c0a78041070608943ef80bf02ba022c444847b03ae399c8ad895f036d01062af8700807f382c08d803f12820d1c0d6403f92820e0c008811b1c16008c252814f09660d1c01f815d1e9a2224311849303ae01042cc8539010a0774038403f89660e0c88c80110236053c3ef88410a72154448b8235045a0f4c2b88599010a104401f41dd9f921a4a082c9e3140e29340dd82c4810b129425f877f0f0a3ed435c85c31499008e705833b096a1a8c0828e331116046c008894103ba0194042815d02be022c4448023035630e405f41dd936e07744d482e31a5e269a112c3830966046c11281d7111211d40aa916e83af0e0c008849310ea077c065841103ad07764db89b9135e0c7c25286b483af08f419a833113d106b62598972835300ec1ba40c799ea078c67540418cf202fc06385110082436a0a7c9b5134a259c4dd411d935a26d44d289bb083e007a08dc26b1c1503be02f815d09f102861c184b321e207443ca856e80e3106452640118022098470540659c661ce43ef80711081016e0f18352803318648cb87ee802f09ac11a822d01de1a34344830b035a06a486840118032032c008806f0966005c02d8e0b04d644841c180a1082222d2008ce0b002209ac032855f0706006470480cb002e3e04259811b108208d4283855b0a4e0e2c05084110776354c3fd8d7a81df08d4116811d01dd019670580190196005c7c0826b02363e143ef8f9500ca3c1c12c82cd08f5047e1c4855a8237106c4c540199c16005c259826b002212e44288493091a00642af8383081210441e083bb22e611d40eb8e910a4e1154345855b0a0e21041a7410f8cbe222200cc0170972214424980190972057444489308033382c00b84b910a212347c0826b021e08cc11b868d1312114c7838018821f005c25c885107aa123424984b3023610b41fa83951112043c1e38153029e075c6fe81dc8237005c204838312310066119822f0032452c75181551d5500e63e28ca2802f00e420183ff0022382c1358f85002e046c890805b1c82398408f87bb1da6407208fc4b30786047c7338e8706ea10cc4588b8b08e9047e13584b306761a8408285b70a2616e208ecdfb0d11046e705801104d600e41ff84030ac224aa082c33b08cd011e06780cd0d6100e6705826b0b3200440238e670f7600e41198aa70f26382c13580bf023500e608280111c1609ac023811f0b32046c7c68e670f763a1c1a3803904860c2a01cc7df02ba00e40db8efb218a00843d3897c8237106c25284bf0c321dfc8b38a78820b0044705826b008e399c3dd8e87023e166411c857309d6382c13580bf0836129426d91a7097d011e2598e0b023e09ac008833b1c661a8439c85a90aca011c1198aa721aa16dc2dc811d0abe21041c18105023516e67198739017e04722dbce33067634bc72e411d883612cc19d86a10bae0d3c0ad811d0c2a0aba08ec11d0615011e705833b04d6004402380710a0208e2023cf8d1c1609ac02381ad0356197c07780111c1638cc13587390bae1f7c037828b0822468c511428b894a12fc3c286d5016203da023cf8d047216340088e0b1c6609ac39c804705150b1e7e58a8c8487452c78382c9058e1e8208fce0b04d6004410a8231045a12cc121811f1cce16dc3dd838d0a5a114c75b868c88a702fc4c4411f9c160c1c10a826b048608b4118822f04260c2400885b9023e34bc1538e1502b60a2e05f85d6823f16e425986a11c1612cc13580110972011c08f841b0bae002c34488931d2222242168453051635d208fc841017e057c2af811f0b21175e259841b069e175c7a9404782b6057432f804706d624622ebc6af1ae1090e8a58e3304850d3e2eb834e8f43452c7558f0d0f26399c78d467d88f623ec164853513051916783914b0c3f055440c45f590e61e322ebc7b909b624a430c8a770afe19f22e9c43318b50e261c4852708f5152e25a854a8ac30f241e285050f751536269856088a71864535434f8c3229d2145c61914ea14fc53941f38f42114c3474037807600dc22b405d80ba01847a941a3834614520e8c3830f0d055e0ab81f2823712cc20383d50f35008e21d84c30bad004670582611c16008c25c8011085a12cc135834712e500460118e0b096609ac1a385e3002225cc29281d0802312cc39386770cf20d3c3038215051625cc0048011029e046c2fa40f5869e138c33940c78cee261433c40418ba60a8430f4023804610cc705826b0f5225e42928e9101d60d3c1e982150c92452c4458989018e0f041dd88410082116a063c4a5070612cc20380cb1f0a395c06380f480830d1c14f80408a4b1914075855c83a319cc4bc850309261574076c38d0a4a0742063c1e11a6a03b465a40239c1609ac3d480230a9a031c2a884b3070644640838539111626244c788f4818f452c8558649066e1e34063498f894a1ea401185510966))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf96131826d0bc501f6131831101ca077419283450e7e1d046d38daf00fa41b46308aaf17dd01f6072826303ba12dc321833f0d4a16bc2d4807d1276171c13690aa83bb2de45b588a70afe41b480c84a9064e1f0c05b8da720ca183c0b7407d86220c941a2873f0e82369c3738daf1b2a41b40908c61177e12a4832905d02de032c627813d101a138c89782d902c21e3c03e41d783ae308c8418af883af44540eb8ded18ee31c41938dbb1641075e44e8835163d061e0ee84b3030e0f9460f8c2517a6075c1f58c21125a0b8c1f38b9883af2be481d821f0b061bac5a686b91f4a16d40eb8c210baa2ffa1f2c1dd030e0f942398bf105be2f0428985678db22492289c2e718e911ce1f5890287cf34bc1f3869d0c9615944668e1a87cf16a423985810aca1952122c3030b160912109c2131eed0f960ee8187064e0f9432d8b2087cb37b4188832707ca22741a287410dce365409083e71612417456c81210966144c43686a108e63d3a289c64105ce2c721f3c4b3093610cc18185d308b21cc43fd43e597d60bfc5744187830e38cc612418782aa38cc193865b1642061c75f8649071a22ac27641879c660c9c32d8b21062231d41a287410dce3654090818717820a0415381a105e22aca0c3ce3309660a3482e842d18a2440c24d8657109a061a1e7c54107cd07760ee83cf183e30546128bd31bda2d3410f8af9075e308408882e3181603245cc43cf879e0f9442583af17e231446318aaf0cfe1bcc5e086e70c0e365409088d105ca2aca1d7c7270c7e0ebc44283050ace386c28986888acf122c2c588cd0d0a23bc2ec44d18d521b0c7ec43e592060f3e1e783e51622318c62e821f1bda2daa1f2c4d107ca2c6c47a8bea89a32fc447a8b2087cb37b41f28b3d11ea2b1a1f2c21f15d20b7c5578ad90de61b9c6ca82e50242297c4a6912b060a10821e7c3270cb622ec58e41dd83ba424c6388c25064e318c1e78b210e4e0f945e086072042162c2d043e585d609b455943cf862212a44c080e52076087c2c186e506022dec2dc8da7040e41940b78267028e050455980d70326197a0eec1dd1842307c60a8c251bda0fdc5a684cf09a2087c57c8d2f048a2e644588c0a83bb0f3c13183e516d6077463143e5879e0f946368c7107ee133c2688d2f048a2eec4588c4a87cb098c1f28c7516ee07760ee83f687cb098c1f28b7b1bda0fdc26784d11a5e091459988b116c50f961888325068a1cfc3a087451b4e1b9c3b386b9226e365405b80ab024207741fb8981095241940b7834b02821b6c1768bc1025a0a047b48431054e176c0d0844715660fa41f28f5683bb133c2688d2f048a09b40ee43cf8ace0f3c17f8b10879f159c17f8b1d064e0f3a2b3cb1b18e237b444e43cf86220bfc59083f7068a1d043738d9502420f3c58488b115b218447b443cf87ee134418185fd0a16116a106c3cf0b3a15dc1068566920709b485348f58cc240ea478c0b915f122ee1738ae8916b1d047fc48b188621daa0eec311064a0d143a086e71b2a07745de812b1899077617682f1150106160ee812c8307060c0c28636913b22745a682ff16e9227610f8e4f183d112e218844a912710c47b28f40911309fc00143d9895210c41ec48819d32384a428c49708b1091e1238aae90930c7c4244819a2e22062416cf07019633520b5c0b902d52066202896f2066045406a862b119d0f9e2de83e71ba520061fa84708ff723c422747ef9e2a08e23ddc4ab10111ee655781b48f53045440047a18c8222743c9c64100351cee202822f12dd1bc655786f121cd183e0a086ca8bfb17f430784dc8d570ccc8cd873b0c5e18c435547739bda2cd23b1c4510b8e149449d4739a0762bca123c6f90fb6091a392c2fb1f110f661ec87248e6f2abc571470595fe132457d4701a0762b32116c22d22a11b7630390210e4e162c41646af842e17da155c30905551aae13f87728d2704844bf467da076270a32fc6a90d91196672c862917ad18ee20f84c086d70dac1e54619871a103a305c8bd2342182609381230d9517de19e8e488be31a9c36041d781ba075a2ebc31f0ec50b3620c841b13c507461c1833102e205bc065813d0812074427982cc8b7340ec05c909a8b6f04f48d6456f949638b44e64531870613aa297c4292345149629890aa8a2717dc08345118826106462244f989161a32275cda31b4e12cc7da84052066124c32c44e9a076273226dc41b00e111fe252884288d7066c848446781623f82229c0b10172274a0f9c04303e510b6219889287ff106c23543dd8846240a1ebc4a11101022e743808a878714942af43bb87661cda1d7c4b70d550e2e19b8e488713002c1ee42898c7a0a221b2c66f11750d8e19e891a86a707a4382434f862220221a3c0cb1db240e2050d0f1014214b42f8430b8faa1bcc31d42cd896611fa162c19b0d15096681d8b008487180c274423786ca0d8c3ba422f822a1b2a112cbd91c5a2b8a0eec6dd0005075e21490f0836f06ec2a18d28835b02e44e1414f8c221a2208ec53f06ba0eba08dc19b0d11041636c860b020d03d61eb910c8117399c2974085a24605a2005ce0b04c2002a032c15b11610106294847480470c7c35a40118afe28ca005c023023612cc0058f07229605547a9400b8016008c08d80110082022c458822502ba1f7a008c4b30022) (ReplayFast.packedGroup 6 0x188419a8fcb204e25bc2028623009e04f43c68b39111e080c55e469d9246129425e87850d721e0437384b51c6638840ba8599001609cc0ec903b159226f442e8ac3157a1094058918b065a08f42e188ff024a04a406780cd00fe14fc565418580560612113cb450e5a2da2101c31b232602a40b3802b040502ce05984a5044e23ac5a94227894a089c7db869c8d570d84786469d96a22d2c815877f1b4e368c55791a5166e2d54140872d067e2d2434e841907ae436c1b084b705111a7625285bc8d2710645e5463f8d7a18fa059c0b30d0b3edc5a9466982aa14de32b82d90a6e11ea059c4a50166089e4758b4e8167089c07284a5097a1e04373877f1b4e02cc4598b51115a20ac6c940b38166089c25284bd0f021b9c3bf8da708be19a434288ad1b260bc40278d95226e0b9c08a802b012e052c13686df10761aa2342c4a5097a1dfc6d38b55066a3f2c8138405166e188c09e84eb05b209b47834669894a23ac2dec843157d089e005827481671dec0598b4f16fa0b9c59f40b392461dec05984a5097a1e2c35e822716a22d048ab8acb05ca16f2113c9230ef602cc25284bd0f161af411382f10d0a0b9c1368a68844f248c3bd80b3094a12f43c286b90eb22d2459b832d0832210c7eb822b157e032c09e852f168e077629f835d07560ddc29f85d50b8615cc2cc821520e63aac32884e48167129425e878b0d7a002c31f832d1fae08ac027813f01662d3c8be8ac881671e2c35e866905ce1e1435c86d50f021d7438b88971692276455f841b016603342c181dd044e03dc7ab802700fd1a16173863e8cd32d448ab8aca8cbf425c3c040e3866e038a32ad0931685192e5a99157159918fe31f8b36856727a45678b8105662e1a310c9e91f8e2b3a187c30f0c4118fe8ab8abc8b73128420d84bf0efe1e046d186e70b7218fc79d917f168518fe8278b868c67232450c460f8a86170a2fec6430511176632c88be80a7014c79d8bd48ba718b450642358c260a8c11a91308b0f18a43198a0886af228425e41178666081418d902b1c22466c1ab877f0f021e2c2d286330b0e18dc37387210d56045c0b345cb8946168c2c18f8a8b7b09b453a45b997023cec59f45ab9b0219a46bc45a18c52409a2cecfb1165115de5958fb114a514964ae842087af06841538f550242176c1eb4197867e190c0a681968013002400281588a2711bc3f7447386361cfc3a08da70dce25bc202913702ce013c05a80a904050a1e14381311eb505ae102816a87d70a04859855b1d62149c46b407d82ea01f21f3cf490fb10f9608a83db82521b2a101c125119d0646345868d0a120fda03ec07d0322080c6118c1f063e12ac18a8b4d04c6080c60f819118460c7c82987cd0d7640ec57c420781b60082101c07d0322080c1319115040e31bc8418b1a840f0ca417f888d163d080e03e84ab03220f94136851306520c4440483ea83a30a0482141938e5e000a0c8c07d01ca0f9c60f81d104ce2a4c131823b09560cd448a8af911e2160c8c9831b0dca16e41808da70406081c0c88193080a05c45cc804f0bee035c5e986c9027e1aa20e8c3e7183e01f45a6821f15f209b40e843d9846e11220e8cc1f169a2a4c2d184ab066a3e4c73c87d50fb21f6c09e86e70ece1ae437c8171019607441ec8bd322f230542978bff082a150c3a543d9969a3e4c3ea86e70b4639e409e84ab0bc630541ec8b9912fe1cb40908c0b02ca10c438983e107b63bc21ecd05d234211cc6058121010e023c30289111c45074637c8c1f184215046e983cf0b7a104420a88bd0ae62ffc5cc8689054607442ed8c0b07b23052239d16d23410f9e03e83e708e61494194865b04c62c6a292c26305fe0c441948a5f068a1d0417882eb05ca1b9c58e8ad915d21a4c6ca411f823e157a239c4730a2725b45ba827f15590b0630385a084ff0c442558329068a2a2c39f8741226e36546d38da3015602dc20281711f1e40cc08a804f047e000c38782c10b960bac13f447381ca0ca42558311068a202439f8741114e369c3738405105605c21f3c26707ce01f2228c30910490f9e13683e587ca0f9c44e8b1a87cf0c443dd43e5913a2b1a1b0c2810ca60f8c0cd8876842b085488f42cb867e43d2144c33f1c063c3429286a484fb10a483c41dd882a43b20ebc6a91fbd04be0978133004106ee81086070b1623bc33941879efe190c228848f091216c42d58289020e180c165868680fb061c0eb807d184a098c5a6827d17a60f9460a892d18460c7c60f90530f9a1aec8c28121037607741b08b990b52204a0ddcc23183e15fc1318b4d04fa2f4c1f28c15125a30841368645152615040dd8d3d1d2634fa1f2cc230de2307a13ecc23063e307c2bf9093067e30848639053203216643e586b904da0f3c54941dd863e414c3e18da7155e3054198827d1b9a18dc60584331272208409e8bff02da105411f8db280fb061c0eb807d18ee20dc638407d80fa07745f582e504da2ab20eecc6f21260fdc63682ed17760a040d588391fb901f60ee807d1c660c9c18883e483bb0774193831100fa0f961a287411b5e41b45f782e718e50776131831101ca424c19f90c703ba166419283450e821d143738daf0d7244dc8368c73079e09b4558407d80fa0f941f343eb8c4a2de21f3c32706220d143a08daf20da2fbc13682e51561)) (q (ReplayFast.packedGroup 6 0xc141839085020a041c859867481b7089c3038923202e036420c90c3003e304c04c8c0681b30e0c21480a1011e0f1406d80d91e2a04bc1574227894a002c11382f90c66270a113c00b0662181c80b82f91386172c50d419f8f861f346d386bb02de0aec8c24173904210a424981728237386c08d406d9c1600f4036819f094a305c1138251807e306a113c331094a3f5c06580c9097a1e1435c8c1712ce307460c8c090832210c57b826d152215047ab8dd30ae61664113855f17fa01141ae8d4c844f10a43f481c9a3063b24272406d807a382c036819f007a12940e48c29184e0c7c35a831f123a0cc4071c4a50456038c7eb410f886612cc1c18429011e0f141b4810f07aa036420341dd807e30b20e4c419036f044c6b8406d807a01b40cfc331033d01b601e8e0b00da0cc4252822b1fae12f409e80cb0f021b9c491852f207630346008afb06ba01146a9406d9c1600f44918331094a08ac7eb84bd12ce04f406587810dce14bc0368c2f181e3cd4601877b04da01141ae8bd72296157c0db8a9682cb02dc094816480db248c1988fd7019608ac09e852f0832129425e87850d721d643c0896700da304c5fd88430ef614fc57a85c304da09048a5855f1a7901b609e852f0dce248c0368259180e011404cc35d0226352a036c77b027a14bc036826d03ba2a3c1748bcc80db12cc373813d0e7214fc2e285c30ae616641ae83ab06ee41cc43a8eab0d1e21343088564807b006401e8b2d02ea00644ea84a5166a109481b877f0f02369c37384a501623e248c588ff05f615ea01ec019192e2cd200cc01700da00f40ba81c9003202641c488610cf645e42dc89d68393006404c8b8102ea12941c489e9084a12fc3bf865f1b4e2abc5a24019813200640ba8389066a45e41159027027a188c3c688311685006604c8b8720421c9c2b3858b02ea2dcc16084db13d22d140a48018834b05d41c44099813205d4252867b0566420c12b89bc813305d40d28099094a3f1c11341a582ea129412881a5094a40847bc86070ae6122424680c508363f0c25f8acf0efe3e1c2338623039233047da8671076a2b02128c9bd1086278a01ec06d002e0cec0ba803d04d60e242508251063e0a2426489e285131d8c1c48289209e2cfa144c4a1065a052411ad1af024208d2128c06d002e05d401e838903762dfc32a89e7084a2f2a11ad0c9084100f6036803d002d089e4f3884b13b90266566884b158500f619d81751116026401e8273044e08d432185c703ee19da11acabd13ae412c59f422789420cb40a491af024244ac21041a5959a15a45bf409982ea12944458099205606943c089e7209a2b3204cc4b9036a2b1432e8fc280db01b47db831f094a026210dc3270626186a0f7d07d127502662648b4e80db005c705806d01321a120e8c327094a1dfc0f7878082e7023c3624099846a06ec0728099064e07440b9822704362cfc8bc8b6c8437129481b8311064e12943bf8781123e369c373872116722cec6c981711b2a44dc0a083da83a312940dd8607216e019c0b981d1167e247c25f88450822086c5ad41d186220c9c25280e5206e1dfc3c0891f1b4e1b9c39081d11671086e0478383223624d41e44173992e2e0204cc4a5112e2d245a78419206e1dfc3c08da70ece086c5aa8335080a3e1c3cf896f027a013c31185990b3e166c0b98b4b230210c4317814112fe3b84090809907b105ce36c817312c9086e30387f5202e3202036ce0b002e01b489984431dda02347e9813d10962d4c6c986f30dce1c02036c0171c1601b45b380e516a60c9c45b84a50c961cfc3a081ef9b4e1b9c0e8d1271b2605c41f291368393104c25d406d839207440f7821b00ce0a245648b3f170202e412840678c0e0a0475f864908ba019c154806d0ce90a2625282ff157a2b3c48f9036844f25fc090912683df0c9c81581ef0f0225fc3738f7c84372dcc5b08ac51146455c39f901308e5074619386070fea405c0e881efa05608ac3c581490c7d07465b682ff1589072625280b38b7a2d3a00bc0b302ea005c0e4838920561dfc6d38aaf0f023d441408b3f209e275a0e4c017094a420c1ab89bc8167005c25280b316a20c9c0fc40b3802e129405988af169e0c9c1898ee50d6a369c6c9817101c73f1405fc04f0f52059a059c907002f02cc0ba801716fe2e0c25289e7084a13043bf87850f06369c6d186b90d6e3f1c5668389234a2abc5c38b43050202fc1eb81a103a22d9a05fcb7f170629dc2a08f570ae60a0425b82890c4619b42ed82a9042a06ac1f140178d3a005c0ba80bf16de2e148bc8335204e2d043b2822a817f005c34e84a5097a1dfc3c087851b4e368c37386b9017e0e2455791a5044e2e045a289e9084a0a041eb8a790a823d5c2e185730b321c940b78171027a032c3c6895f0a6a3c1c76090730d1d02fe25284bd0efe369c31080e30d85005e34e84a502ea12f43bf8da7034a0cec1358389002e34bc4ba8aaf07ee458405f8a68834b129425e877f1b4e05d413986c305020e2c0d2819b02b605440a68ebb1fba00840f7821b07c6235a0cdc38b05021e347928653039207bc75d82a9025e086c0cd46c3894a3f547e38ac5155e2af234ec4a5097a1dfc6d3869d0d862e1419a9027080a188c09e878d20262d02361c92302ea129425e87810dce1dfc6d3845f0016) (ReplayFast.packedGroup 6 0xa22000cded22ee129425e877f01ca030c332823b08be07840008aef20262caa000c4a5097a1e046d786e70efe369c7688ff5063e402c7a884f7015a029c13d80c115e22b9419a90271c2225bc20285e1019e0002060c4a5097a1e043bf832d04563f5c3908637027e011c06041ed911605f20f0c64911f107560e390c48187056406141af894a12f43c0831f0d6a1c84043415984ca0022061c4a5097a1e043c58daf0d7a030c8ab81af03a9030e25284bd0f0236bc074815903a9027e1408363018640ba004c0090046027c09b82a30c261434157409f813e00240f0823b094a12f43c086e7049228c440f89cf141244a48c9832d024a04a40f6424983c2129425e885b0491093620286cb12dd09264d182e91381083e25280e2820b12947d88fc30dca10946d38c65155e2fca04fc4a51f8e129425e87850eb21e04373877f020a3bec004806f041e298c5918425013e37b458282570a860eb41bb84ea841f00240f0820f1bda0ba4163420f80de2bac212828a820b12947e3800903c204145768069162904160828a5d05d22b9a082d02b0efe369c6d18aaf234a37b4578409f87ca1642011c02300120a3404f843d026e129425e87810dce25ec1408105104e2744505827f22520cb405480b504563f5c09f834b0b990416146813712f60a0425284bd0f0236bc21e810513821f941968086813f008c004823b094a12f43c086e704fe027c41389d1146644a405a8125024225ec1408a0b065a07b611581e78d963f5a04fc4a51b5e038c4e38f3d139d008e0118137001225ec14084a5013e3f1c5938a6505d22bba082c1531ef5027e25284bd0f0236bc09b8f752141008e2528fc700123a7c04f84a50046075419c8009097a1dfc6d387810dce07b4184828115de041419685771fae092406581e683db12941868aaf03c23f1c57741d59f8e2bfa011c4a5097a1e046d7877f1b4e027c00481af03aa2abc1868fc703aa3a7c1968fd7019a08ac09f84a5097a1e046d786e7047609ec184802310fe2c8c18f900b1fea15d438780ad008e083a011c2b1065a3f5c0658339094a12f43bf8da31e72008c12481e7a2be45ea0eac4a5097a1e046d78fc703aa078614081cb12f507565728f3d15d906be7e3815995ea3cf457e41538bb64282034c32d1c75002625c806902b20024099817d06720c1c126829f1d9600e43bc8688801305840ac8069097205f40e6800902a6075418388410fbe06bc2af855b0a4e136473b8fdb09f107560ea852b04a600e415087310d11073614083eb03d905666f6815903960b1a0acc0691bda129416384b9067a0a047b48ebb1fba17fc776817d07d60f1c27a81cd0a66235a034ce0b0672079c0348133060e093414f91b480d3093c0f381610012054c0f0400980124674183828300d205620f3c24f1bda0b1a01cc03903ce1f14691424f9c16072c19e82811ed23aec7ee824f10e6094c701424f85020cf430082b3071613d4356824f07f90f1e87983c70819072e14081cb0d5e04ba163c4a5097a0b1c3bf87811b461b9c20383d90ad2299c79b8a56880f101c531406d942e01b450c440d935a3f1c52d43fd8a660ff2203cfb1136d0ff643a90731f5507b612987de83c332840f081ed03aa14ac6bc43e5818a16b21edd02b086239fa1ecc9bb1e6e26a20fcca0b03f23f0c57740c3827a030a1ebd12915c5096e6f3840c801b0a0419e8e970bee073412d84f5001a123c23542c795720b1c55a42498b621944124438fa15a1e021abc39f1ac50c2e74b84d683c334ec0f08ca0860f1f7c77c884085f7153c2aa81068567185430084d485131e04373877f1b463ec48058aef1e762caa13fd00b2326274212bc59d14a109463c6812110e507e65fa8425141506ee602841f1851069603381a5007a019c06c81bb03f22c4a0ddc4a5083216240dd41f990be06ee0ba81b4820b2c9c7e58aee80472cac0118b2881c73f1481d40d9807a019c06c80e302ea002a071c17511e612e407184e9149a1b9437384eb0f560c2a071c967043e274a06cc03d11e6129403380d902ea002c06d8781206e15bc3e884e881b70ee43738daf20763fd44e840d9896a0cec71081750d421664005865101b23f1427440d9883240dc3c286b90b8215cc08d402380462c3a05ec0bf02dd021e18f80e280db270c4548a1080cf01b401e8067087e021c60b8325094a02f40fc8c66817b25847278b13037631a413f826d1551021e033806d007a021c64b84a504a1021e64b8419043e007c57b81bb1839019e036803d01b6019c0438389094a3bec19283fd0e7e1d1c6d3876102e2364c25f80cb027a10448a6838f017a449c109812104ad021e01e806d01b6019c7058311094a3bec19283fd056e1cfc3a084111b4e1b9c0b88d93019604f48a6838f224e05a409080a502c2023404380211eee0c248ce40999b4e11a40b04067894a0cc408280671852175c6d3817102de032c09e852f180223b4861841301323032033c1050662181c0338923202e2f5461580d91802104c4828d24820b002c50a885f15f5036e64b806d007a129406d810512ce00fc6184227883208f2082c2271df60cc42528641083212fc3bf87851b4e1ae40b7813d122611ec1c78105017a084c09782578042021c0b041058c82165412b85990b520414220867484af190425986d90d4a))) (q (q (ReplayFast.packedGroup 6 0x128411584bd02921e2c577903515c5008e1468001034a00640ba8022820b0a3400081a5021a0a3400081a5094212f43c086e70efe369c00c833104560524082800d025a1fd44bf81211b2a2bec4b38258825b117c5758c9703a10416146800d0002069422f80879ef2122481086070ce619e40758e9b1c421cc42c984e10ada0e2c331400d851a00040d284a1097a1e2c35e87810dce0064198822b02821dfc7eb80d501a6021c082800d087a04b48758139a24609ec8949193124e0612096c331051a448c13d816702d2220c0c2408782ea0a3400081a5094212f43c086e700320cc4479800d020a10f481d89d10fca021a082c28d001a04e4396800100320cc421e81a50942117c7eb84bd0456034c3bf87810f1605246d386e70d7a041487583d7232602d40964105801a054c3968104827305d409c406d8c5e030a006c00d051a000408681a4801b0a340368001034a117c082828100320cc41158141027a3f5c06a80d3094205d4006833f05ae188c0fc82ad15f907e625082ad20561e1435c87810dce1dfc4348afb15ea07863b684a10862119420c8165041a1aa4359874f0a7a14ec266837d0bba066e1ae83da801b0cc4156800c820b0a3400081a500320cc4250845f02ea0ab4074406d82a60a3400081a50942006419881050502066c0f0902b04561e043c5813d0dce1af489490eb024217d403641e1917242d20cdd02b11e61e044e389cf1f3a2742082c3310046128422f8e3b020a06bc0fc4153897205f409cc19b02720a3400080190662069422f902b04561e0409e86e712be1e340a991290a6a04847608f6883370a340008019066204e40d284a111e608ac4e7813d0b42274c0a982ad1385054e0cd827282730a3400081a5003204340114105820a2822086c85b2055008e19888f3045605244e04009914240aa000c0010012008c133913481c31f0c3e68da70d760a0a054cba90de5008e000828d049e043401181390e5a038421e823b015103861888327094a0a3409b843d01c242842ed81e10d02054c14587c283c340ac58b40e186221dfc3c08da70dce364c0708b2705e2299209cc023051a000421e823b0152008c146800104a60c44193824f087a095c09c8d9302a6038619384a504f63b92011c10d049e0004004817501c21cb419e827f03c200040048175049e043407082810e5a0cf413f877f0f0243a46d78ded004509fe09b8a5915fa003457d8541209235e2070c10d001205d4074825301c2078684181e084a70324000412d82e205bc0278115025a1b6c35388e10292243a086c24f051a0004004823b12460434129828904fd0a2e13d886e82a704dc37787cf02a64522144c43d015109fe18883270272364c12b84a5064e10f4401873f0e821b9c13d425795de0b94532410d826e0554086816084a7000400481751246129421e825304ae0c7471687c30f9a1aec1468175094a369c13f828384f605ba13fc335065a37b45ed427b9b4e05c40c180be84af210c6144253894a2bfc18f8704849f099c00441e1a056306a070c77f0f0203846d38daf034e37040eacbd5155e305a0d3cc1b02922f6209cd0d7164e0b9c57740e1894a1dfc3c08da71b5e364c0b7832d0449002625c8001001244d40be9133034e04dc30682ab02720ce414882850506038204fc41b13a5002600484a50979002625c8ff30011008e011809e8013216c00441cd9b5e1b9c0fc8fb11b82281a004c7810dce00240118aff22fe270a004c001109600043098137001204e4818913105560c141428283034e038626a80e1228505660348bda81d32bec571869315ed027e6158dc11861003657e8b0115ee0cd42d04001894a12f43c586bd202a000400680e903c2129425e87810eba1dfc6d3820f013e05645718af115d621945728ae702ea408419a90271c2210144b78141138202c42b9862f0c62166c0a38425019a08dc1f941599b4e2abc8098b18813f000400680e903c2129425e877f041e027c5808ae3094a12f4809877e813f05d47bc80c509161224664903908a5003625288eb094a12f43bf876d041e00340e6815905020cf48748b0f16022c640ba809f001105660ac91591601073610784a5097a1dfc006824f039a05648c741cd85020cf40e581d521d225ec53381cd1601093e0ac8afc801b129425e87830d6e1dfc3b6820f00020d040ac8afb15ea2bf41278af702222b8c14081cb1ed2027c7ee85db14b215043368623001a0b52127c4b9041e2bec20c8de10ef62b8c196822b094a12f43bf8da702e21e043738af50f0a1d643ae813f027a013c065816510d219f4127852f15e5093e08e835d05d213441e880ab07d903a60e5897e815303a419384a522fa449c39f87411b4e1b9c6c981712326013c08a80b5015204b406b86c70db5092648b867482b305d40ac41e18682181c7bc9021091244b435141d18e6e2bda000cfb703a20c7c252820f000207840ba870483c3241c4e641d1841e00044e88b0d02ea2bfc6f68b2b164a220c4e884a50476074406e84bf205618ec2088b170ede2c1a061c4a5097a1e043bf822b1fae1c8431b804f111103063dc8a0a814f023c339819f1ee9008e0ba8265004500068bb84a5097a1e043bf80e501d237b4000830d014e0a04060833d21d22c02060c281067202b684b90e91655029e25284bd0162) (ReplayFast.packedGroup 6 0x95c20f81e706623f5c11580d505c6025c091802b11c21e74001820d0409079e44b8b37065a079c5fc425785c62f52055c01f094a12f43c287591f6e02ac01e8b9b1182107c29f8191172a0d741d582531c662e5a129c3311fae034c06a822b094a12f43c286b90f021b9c3bf814108c60782055c4a5097a1e0c35b87850d721d643c086e70efe0ac403688bd234200ac0918191181a2d24484841f066202ac10681ef045603543ce8003040b073487c41f388be052a00fc07b04c605d400f81f3180e144464341f3803e128c0f98b5d18060d3c62041f3803e377c2d080e903e6377c2d080e9040a259c1768b4683e730041768ba6833741745ce401f80f6098c0ba801e82a7126c22c81f308a9007e00f81531f6e30ac4838c3082a7007c2888153190e30ba0a9c01f0a2213043c087850f161b9c35c86bd202a30ac2ea85730d1a1a2424d85db12ae304c059819b00cd007e07282530826054c01e801f04ae309a0a9c4a3097e1e04373877f062e22f48d0802b0246054c15b8c2684a7128c07284bd0efe1e046d186e7021a08ac7eb91a501d2094c01e825704b3259c5cd42539b46369c18b88bd2342060c04b802b0246094a12bc413190d094e40c86ca808b23b402242078176081a124c643059616a42d784e31caa0922126c33f04263c32112c26d0bf9064624d81908427137c10a8360841f1a442ec41e59e2e144a0d2c45f0cb1027e248809e827310742c4411d894e3e82086c32703c9036622f80d8802f0a3400b40e9851a069200cc28d003102ee05d821281b7105408e409f891a0d6203dc20f044a01ec00084a501d21e0437380db22fe401456f407b841e01ec09c884b09361ffc11284a5013e093419a800114460ffc7d985a102190936107822500f604e424d87ff094a027c4258001097e1dfc1a6824d021b043456b424d894a12fc3c086e70efe368c04f8001112209348028adc849b274c8d289ce82a7007c0a94139849a094c11289c7094a000409c8ad4825b129425e877f1b4e04b2086c7b10369027e04f810c84a709341298227094a000456f803f15b5094e1268253044f0c5c113425380f612940008adb02ea26fc21282f9097e00f43c282650daa427452a89bf018a02c48a28cb2849b45dc126424fa0261f0a126c24d044a11fc517424d894a08947e38001049a129442189f4849b0c6c113c12b03f108960ba807a840b00f45d38967175507e6252838f0979061e607835d180505ce20c88e5206d05660ac8c1c81d340dc25f841b1399038e25a8383223205ca040c08104f903763c8902a8167304c0368c2e80f7061c03d80cb01c6037425280b3066205c437986e701d201ec0c380e301ba129406580b30662089a0f7c4a5047a12fc19887810dce07420f2c33506622d520e8c03d20ba2d220c3c31100f6032c4ad414d829a0a1a09cc41b0159038e00080e313862b4457d84a50185038e2528fc71086285203dc4b900f605f205ac06d128501ee7db84a500f6038c57d407b816a12947db8139000211fc4348ad1157e106481b8317066208f43bf878101aa034c6d386e702de05a40b380b702461e741a586c110d20cc420c823d01a6035400186e1094a40dc3c086e700022b4414e8aff10963cd43bf8da702de1e0c35b87850d721d6410680e5030e0ac40a581cd0e7201ec0478429193107362ea853f07d20eac23183790bbe19b2045ced901161e5205ac4a51f6e12f43c086e7016a03a681d8afa816b02d425284bd0f021b9c7db800108fe2b4414e8aff01d23cd413382ef14b1061e0008ad1094a12f43c086e705c64632074cfa5030e03a205ac4a5097a1e04373877f1b4e08ec7db80e500020964202896f016a21a43058ad0816b1dfc6d384050f021b9c18d9129232602d408a81539b4e0cd40c1824c8273054c25284bd0f021b9c09c903b15e904e60a984a5097a1e043738001207604e20c2c5f100f5054e25281cd02a6325c585905d0dca1b9c6d387811b2640ac422813d162614bc5814153839a039417f81531c9e06145b2415382a607361888001061e079456d4185929e0c4419384a50476455c39f87411b4e1b9c6c9817102ce18240b44153864e218a09cd05d15a104b64b3824c822f126c1b4845b08ae062c1c28874821b00044e980ad15c1041616f8a0a81871094056c7a5097d01b682e86e70f0212043b5402398263c7c60e400d986245e45ec4001815a01b40118105051a000400c8331001a0694250822b097a04f40a487810f1624ec6d786bd21d60892056c28d00da00340ba8023020a000400c8331034a128411584bd027a05243c0893b039901b60118105051a000400c81a5015a043415884a1097a1e2c35e90eb0f0236bc373877f066208ac0a08fd701aa034c1029123010a04e405a806d18623b442f080c280db0cc411581411fae034c036919a821b0a3400081a50032041401180ad0662128411584bd02921e2c35e90eb17b6045c5ec40ad820a0004056833705020a3400c81a5094223cc25e877f0f0243a40ba909714a502b60118105051a000400c8331034a23cc115814902ea282c08b8a0c80470a3400080190662003401181ef004602b4082828d0002006419881a5094212f41568781212e2bfa056c105051a00040d2902b066e0a043bf80ad0f01008e082828d000200640d280230662)) (q (ReplayFast.packedGroup 6 0x30bc3168bda8047369c6d1886702e208fc7c7401782ea01ec1318fb7094a005c011808f0102014c04580e3007240dc04c403980f6005c01180391f6e023c0408053011602a4071877f0f02369c3738f0303a20c7c198806c815312dc21480bb011e190c0cb82cb044a09b42d485af0152054485580210c9a137448b836a81530b6440685f903a5022e0868c31063e01b2040c039004610a403d80bb002e3edc25283af00a630ac20c903703de1e0406586e70142255c0ac860712fe0a0485b812f21b20dd404040538072008c7db84a5011612f43bf87811b4614c43738f8f03a2168c029408b8072008c21480171f6e01ec13685e301161b943bf81d112ce02668158c168117369c6d187ed12de20b47c74039802e008c7db84a500f610f40878099011600e40c280e5097e02cc18f80a9094a132406c40e58efe1e046d38daf1e06439c06cc1e7014f2abc5ea408b875e022a04cc0231f6e005c03d8691011602640598335002e129405386231cfa40cc09e87d510fa203204cc023085235c2045c4290176023c711858b024604d409881cf040e0e1c204915d0791008e7db84a50116008c04c845f01d2049c25f87811b5e044c8738c11088a2e7a04ccfb7024e12947db808b004604b46d384bf0f021b9c0e8833102de02640d3890703a9026601180e5011601ec7db84a5002e02644838c111862111425b8225173d026603d80171f6e12946158099096e08945cd402381ca022c7db84a5002e01ec1d78c131856301c288835d088a18ec5d0878101b2181c3b381590322008a089c0991735039619a808b1f6e129409384bf03de1e7c072877f01961664259903902263b62093c41908263002072c08b1f6e129407284bf0efe1e046d38da30dce10140e8812702a6014e0298c1682a7129425f877f1b4e101419a8d2500f63edc3f684510f1e07946068c01182e0d742318d4281173edc252801701ca022c0a98419097e1e046d7819b035623a48738c3117b21cac49c41ab81ca3edc00b81530832066c25284bf0efe369c04588ed120e306c0d58aaf17b106ae00b84a5097e1e1435c8fb716a62e7c6028c3106620c5c25b82cb00da1664046860f1531066e25284bf0efe369c1a681270809054e07280171f6e022c47684a5185230045cd8413097e3b3c3c0412d8efe12fc2eb81ba811723b4252807b075e388c302895902a6043424784930336106425f823d0efe1e040658da70dce022c0b7813d024e2e848d0812108b63fa40b04127894a12fc3c086e70efe368c7c9803d112e2d2c8d088bd0282049c096419b9856305c81591790efe2f547da878f0fd906460908f68830b12dc12441239c46181424d845b08b20da421b82070115026661487f31819019e1978b5506562f6a00bc07b04c6005a01ccc31007e30aa00fc2e7171d005e0ba84a5003e019c61381dd00ce007c04c8c2f184e00e419880170852129403d903708321dfc3c0823d1b4e1b9c065816f0fd204f42978c19155e2f5c0c881b70336303a04cc01f00ce309c4b3803880cf026401cc01f16fa325c0ba8b50803f05d4033803d0662129400f8017011e01ec0c280e901b201a481581af1fae08ac3c280cb027a1ae413682ad0246069c54c83f7050206ac8598038824710a43f4807b024606dc54484191ba63d5c2cc8573039106de19f86aa830b005c2148067007a007c047807b04da061404c8b9714fa446c3228be5108102661988017011e0c441a291270e7e048404c418586621294034902b035e3f5c11582ad17121dfc3c08785173e0354069814111822e6c0c886e70d722e5420c820d03c2059429d853d0c4e1dd2059c4191851019e00f801700ce0cc418b808f00db07e415d822a80cf0bb40ba806d1692043c5a5806910522cdc0c88b52803f05d400b8067007a007c0748fb704b22e8200fc03d021a023c1ca80e50b4240ac7eb822b0f021e2c06a80d302821b9c35e9015003e24bc5d08c2b019210a4609841902ca061464e4067802e019c17681b70166043c60e41b780ce0bb40368017036e259c0f3cc0d021e305a0dbcb4b1f662d22033c10d002e0bb42d08c2b085210646b8401f8b4206bc618401780f6098c00b801f1882106464381751805007e00b801f02ea3edc60089071809007e0ba8017003e06dc01e83311f6e24046008b9300ce01a48158fd704562f343bf87810f0a0354069813d02820cfc0c886e70d723c345fd862303c106de00b801f00f601b41768c0117f612dc0c88419179a2fe4034813d036e2ff2055c32d064e2f5a00bc07b04c605d400f807b0156079c1468067002e0cc4115813d02923edc6138bd7120e0cfc78682131859079e25280ab003e01ec7db8b51184e2e74198841f088a12fc25b8c0f0efe1e046d3816f027a21ac616819117ae2abc60c81b79d0a194412240ab803e01ec055828d00ce005c0db8069066206bc7db8c2917b214fc1fb82811c2a35e20dbd02b0f0a1ae43ac801f00f601a4198822b027a3edc091841f0a7e093447085d50ae60a8c5e7896b04a60eaa091c24d17a902ae0558fb702462e6c4838b9e8247129425e87811b5e37440dd81b6815702ac25284bd0f0a1e0c35c86b71f6e048c5cd8b89083e14fc5fc89710bb646642ea412381563edc25284bd0f061adc3c286b90eb21e04373877f01ca22f48d0802b0246) (ReplayFast.packedGroup 6 0x3e45cd832700fa234c25481af178e06dc1119065155e05bc59a80cb019a033c5c7813d028212bc19e90fb01621b943758da30daa3d645e188f703762b6c8418bc50932036442a8411174e03dc461807503260bd20ddcb35067a01f446982110dc62f1439380b709aa1c520dbc0f9173601c446f89f4835f12a403889f501f22e6c46f807113ea384c3b9400180020a3a0d5c0010585069e000890c834b000410540638002018a0cdc001101d065e0008a04832b00044f04191800229020c2c00117b905ce0008a2c82b30004605415380022ffa0a8c00113e5053e00089ca828f00044d941318002290a097c001148904b60008a46824f000461f4123800230ea08dc001144104360688e6c81f300040bc8bba81d301c44fa829511a61b8a06ecb9b178e0cd42558bc313ea0c4446a8d9d166a2b6c12f82f11505026e255882280ef026c07c879a8093043c50c841101d2306c08d8c051852048c6f68c31001a02c4024825f153201dc07b86cf0da61b5c06e87570219048e254810f143204e45a9411b8002109c61140e98002308c0748427180903a6000811b024608441ca8c23095a043c50c8ded186213140748c1108660d34372900523162e7c09082a5228e383411c40e9821e28640588395087a0d740744123985210445a98001021e286461180b10272206c24186d10dce1d748c583ed02420d6c1ae8c11092e3f3a08dcaff021e28640578049821e03142ca80491999044e2808ec6821f00040bb8c22821b30441ae83dd185103a66a98f17199103760008c231b4e25bc0658405027a12bc6d184ab066a0d3434b869518361664311846105ba121c1e6840b081e109c3c740d98932131a059c5570aa2108419d80b302ee09da061c66122fd02d62548138816702cc05a40b7893213b205ac3411e3902ce24e8f9e815b46bc3798daf05321c8a047c4151b6501f60008bba80f7000403e4071800205dc5dd406d800205dc03e406980d22a942f38a7e80d317942f58a86809330a42c18afe807f12a4449403d86521f82011c0010fcd00660008048802f00040248a4302222812005c58701650026090844c8003005c705808f002e002c00c88f30002002c0748009149a45e45038281102e006419885a100f60a44517902b08621e048cd88151fae08ac3b3862f0c62169406a80d3028208dc223884708910006005801905f200644b3800101d212940048023007e294a011c0090e5a28340388bca800300644b38009146a0024000890714a50006004807101d20064198822b029228340a0813d1fae034c06a902b0f0a1ae43c086e70efe20bc0008c87015a257c3c686230a6a078403d863d12c5002e00588f300461ec401e4023807a129400480c31701002e2528069001600f414e89e28017002c0da8069066201b425280b522f2259c4fa8a0706320cdc01185d6816b00244fd829d149901b610d80ac80d3002c0da84a5001201a44f487eb13c60b3419a9037047a34943cf877f0c5e18c42cd8da7080a051c0a084611dc20f4406b86c90d52227c2be8367016e05ca034c06900da01ec42580b512ce27d41138a2e816b212c00489fb044e28d203dc00914a2259c5244069801606d4004806913d20b34448406980d201ea036c00914a6259c52540698662002c0da8069001240ac2d08fd704561dfc3c087850f0627ec4178071149a283406580d501a6083437387590d721adc18b81f902d2089c3ce80a5146a07340a68a29021e01b2056c00912d10266108825d0a6a0882004c0170012382a005c00b00f50026004808f84c201ea004c0170132023c19d8009007a01ec1c4800b0ffe12dc7c085a909361a8431180b520561dfc6d380ad20561e1435c87810dce1dfc6d38331112a3f5c11589ef13ee1fc406a80d30282078205ac33b096e1a847c085af023608c411040ad8712023c01e8009155e2254503836113e9026604c8008811f00240478099875e01ea047c017011e0e2403d408f801202643ff8f810936166405a84a1059a02b404740b589420be425e822708fe10643c28a31138e1ae41358dd3135d026625080090ffe126c25e87810dce22f482e80b1145d002603d8099016a005c005830d001200f406e8829002e27941a889dc816b02d404c801700f6002c004830c816b026403d80b5002e01ec005831f002e239c18640b5802e002c18684a1066202d44fa81af01b2292205ac017105203745248351145d026600b807b00160c342508099007a279c0618b7e8133043417c807b002e043404c89f9016a038c52740b5802e01ec04c89f90662209c005830d067640ac034877f0f021e145058fd704561b9c35c82810196034c06a813d02820b5c1698623016a04dc0f08a32816b0a0425b82a71fba06841f18f070722085204cc4b7002e002c18680b51efe09ac1a88a0b0cfe026205ac3170662005c413800b061a02d45278a33205601a43bf87810f0a1e0c5058fd7045607e437387590d721adc0a680cb01a6035409e8121117a1e740528419041a07345138161021f23142c8410d802e23cc52540e586761b74445808681c70cec25b842112ba065206cc33106760984135876314961efc11a40bb8a560b62059c5d314a102a60ed86768133280417089ae811f279445889dc8117190433b40818502053c308913e80a717ec2c04039834a)))) (q (q (q (ReplayFast.packedGroup 6 0xca48808d950996289c4f6819d1449049e0968c07024e05dc8898a28825b05e4093412982f205dc507410d891646f2071c4ad045103561b6846f01a903867c48a270c4a02fa06dc19d100e034c06d8ded165e062416f8b4681b703840ce81890012036c60040e182ee038480784e681c305dc0ce80db107e27b206dc80705be034e0698bcd02f2061206ac6031c49034e1938185220205dc4ff408186e213f41b7402381a21c4200cc0190005005e0318175000705f4001801701c604c4011826b0219008e06981968007008c00b800302fa038c0b1808101aa073c0a740d581c605f400b8197026209ac069c2e9028d020609780c902e6058c1468197065a117c098819b025a069c25586951e8e1f543eb87db0dce1d5c37c8405027e0514040831b029e09840ca816505d2034c0a381d70d521ac40d080db0e9e1c0c08d837b03320e0c68d4081827a066c0b481670056025c09082e9028e075c38d80db0235008e0d2817c802f05f40d280031c6604b40be83370562117c0cd828110c21fe4043812f0dce055449180810f1a05cc311864f0cae40cc7a387db01aa1be420282030fc6053a001c17d01c606d400b81a5026204b401182b10c5212a40cd808710c246947a387f9025e1f5c06a80d30dce03243b881731b8e000c09e82fd12be06e40e481cc804745e40cb4017836a038c0e881510046065c00b8aaf02e61bcc0648daf025e439c0b1402382fa038c1408087066204a4097831f1ea21bcc070905b004604f412841d182fa0a340d24129819205cc00b808107ed03860978331026e10f4140828d1ed23f742ed86011da216042a581b509520382001c337050204f416982d70a6a059c0908129022a3da40018ec10dc207ca0e7c21f1bda06520e6c33307ce1a62071c0e3025a05f40e781d1025e07340a7872702c6168c0d290210ace162c0da82c1048e065a0e8c1cf01c604b443880be839f021c0be40e382fa038c0d241cd843e02fa0e5d05d0fa222620e4c5a302c5000600081c712420c9c431800112420c9c0e38c5922fe1b9c3a0911c838f071c000c1790001071e5e489210626000419383450e821b9c0bb8169016227da0ddc009037631e42f68c5282c7018c03d80be82833a9c0a08163192906ce63d8f4517e501a603481b3157506ee2f385eb18a906de24c807a836719ec0348aa30bda2a120d8c42b00f5010e021880a835f147c70340439196010c7e84193a09e30120c8c4971d51063e7cd8c06821b420c0a740799c2e01e41b7407d863e043403e416b895e036203ec4ab00f9058e1ce8c9e82830ea41ab410d89560c5207cc4150afe03e2072c1c7067a1014072896e81d305dc05f40dd8762056c46c40bf832205e405f8a150282285405f810d031e292c06e884b145d03760c8818f149612640748a4d017e41743728da7080a25bc09e80cb015227340b1816b13c63e8c0e380dd205d05ae50a832702d602fa0b1ca15017e0bac4da40a989da214c26c8647017602a2074ca15017e03a40a0c2ed149103a60c88141017f03a40b18a49017e0bc44da40bf8326273400480bf149a058c52482e7140e0c445d681212275064e05f8a4d066a196a05fc19102f2285405f819102f228540b18a490ffa0b9c50340bf817e292a0b1c009032206740b18a4a831f02fc50a41718c1a3f420b7c6d90f26190433b86730a0616020b1c0bf01d328540bc8190817f0c7c40b8327068a2e34446873f0e8213dc6d38da30dce402c8c2802b017e293425586951f1e10144b7851d0b92158c0278115012e1dd205fc327063e03a41a287410dce1cfc6d38191102e058c0da84a9155e44440b78a07017e201c40e8a4882c70c7c1a28741171a176c0c8826f145e207480b8a4881d30c9c1a181911b9a1fdc5178a4901d229340a0c4b11efe043616f8a06817b12a405e40e9942a0cd42558191092e0c7c1a2888d0e821b9c424900b085e252201cc20f0072307203ec57f00f90396065813d1f460b4c06ec4f30d05026e213809a810f018c074810d01ba09a41308141029e051c0b1819705c20ba40a881311ef203942458489025a021c538903a82c7058c0d240dd81d20434134812f01ba05046f6812d034a05c40cb824f1fe905c60b8833905020c2c1544171828e04c4177816302a10376134826101b9058e0e58eba81bb15cc06e414180c609840a081b304d203740a0826902a2098479881b1036633ec14c8d88828300641348261029e06440c78300821b018c0ba819481f336c47fa40f781ee365c0b14073883a01ca074c26504e205e4031819481bb0ee46f4814f0b060642011c019004604c47b5817280fb0c7c8738a6120321f0c0158da7030605bc117817080eb26347f84071850a402200fc3bf00760dca004c009178601d45da807101f22e6c03e8bc71c66007a03ec69101b9002603889f501f22e6c46f807d00ea2ed407c8b9b00122b6c0868bc7080a04f448980b701d22f12086c0f9173601c44fa8075176a0c9c03e8fa50f42231c59a400980e227d407c8b9b00fa01d45da90fb0dca1c741938009178e3e943c98b350b320432004c07113ea03e45cd807d00ea2ed487d86e70e821ba43b486eb0ebe1b5405884ad080a420409e8bc509320ec406c8855175e10445d3835d21de03dc1f6857300de121434381610bb6002203ac07113ea) (ReplayFast.packedGroup 6 0xfec1fc806b031e356207fc4cf09a613ec747817c8067141409185030a0e14141fd83f9006600a46be83fb0a06141c66e8d3b01fe348438386ff1e2235fa019cc850066323a0c7c51f01fe3c14668418b840214142aa80428313413c8898c10830b02c465e4033994e32a46498c8b01fe00cc5d841239942354c0918d6682fb01647f641779a8e32640918d5e82cb309c2c18afc8223059442b40db9af204446b840439aa635c40978ca08033010c0bb848b02aa122402184790c92125c03c8019050205e4262817d01ba0d9406d902f1eaa09d20bec0430032125c0aa848b091211e4324828102be21ca0bdcca11ace04a46bc417591023ec20b9c4ad1b4e0d1c4b7416f895e05ac3d687d282d71f1c7214165836605943148bf682d3043464441658c5a06ca0b1c179000503861c180e0807f0c4c79e803f08621f343d186bb07be402a045c0d3021e171200dc0030036022c21887fd102227f200dc00302c61264258816500361a342848ca507f211d42e8858082cb000c0b184990d1a173c3288003119a20f44e180bf043e27620b1cf610005054e01d808082a30e542a24147872a15220a2c39506fd00f62a1803c82830e9c01e413f882e00f2098c423007904be1d2803c825b0e8c01e412b86be00f2094c3a10079049e1cf803c824b0e7401e4123873600f208ec3990079046e1cb803c82230ea401e410f8a7e00f2082c0b101ed030e29480c281ff01440d740678646019a07cc019058903de0878a18803f141400f40e989ce010a05cc0190d1d023e0ce8042811710fc0c4830c8047222c07b80ff0c821e4c2008191202e090c05c80e90b323e940bb808b0a7202cc01e802301f22e7a011c317011e2d4c0118a1881d330340048dcd185102e680b824301fe3e9c19080b9220203a205cc0ff02ee176c07f8fa70c821e4c20081910642201c07b84b5011602e405984c5007a2e340de810513f103fe03d81ec81ef05bc02140e580da09da031c06300050386213878710a9037607f83cb0079036e01e855f01fd034e20a803c803306dc24c801881870ed47fe400b801606d2043c3c9028200f203fd0f30079013e1ae803c808701b400c403d802e00f4070803d002e010c0c98c00808700f400b81530086301c65284e70362403a023c5732035010e00b803d02223014027804701b6010a027c03d002e054c02380dd025d011e00b803d009e048c06d8a0f180245d45a380c317fa2fec480807f1f62255482e918b02ca2bcc0928ec501a60ad4023870305d22a3c0cc81a11a4101fe01e801701b6283c6009175168e1a440a984ad0dca1ba46d1903909d61da4819846d010e063c47c8b92809f005c01e80c317fa036c5078bfb1202054c0888c05093206740b58b9312aa3004208831702561b943758da70ebe088c202896f168e04f402780cd122602c405b8af30b062a5407b83f3151e00a4072807f027e034a088c03d002e036c507803d002e413c60040c3802e00f45fd80c301a6117c06d8a0f02a6046c09e81110faa1bcc1118b47023a048c81986231e022e4c0978950823b1f548d24111802e00f45fd80c301a6036c50786e71f6225545798111024618a47a380d11d8a2d1a088c03d002e1b9c4aa82810222054a08dc017007a2fec06180d302a6101437986f50dce1dc44aa811d0502048c088c19d1ea23012061c017007a036c50781530cfe04445c98123033a030c60240e18252054a06dc03d002e05dc0a9401782f2005a01ec11b02ee00f40938131064a036c18883450e821b9c07040db825a046c1a180db01a6063413a40db828e036c08d4131825a051205ec3450e7e060c17687410dce369c05e9110825b0c9c32d9113007a046c0968177145104b608d883d062222d40968a2704c62c1a096c12d106e098c581412d9b5e41b405f403da1ba04c405f8329220200f4098811b106e289c09682f1024500f60988329007a44044d6414f9fa20e340c5403d807a0ca4312813106524404513403d823604b409181310956051c069803d069e051201ec25f0079051e1738122807b2164098834305da00f4569413182ee046e0369113023502e633989770ced021e0959039085e2292021c0b90d22048c04380d30c5645e4819843f0fb612b421986f9080a04f424f84770a9a14cc1048042810f048c05c80870262051c1768a0f22ea30020a3c0fd0dca051c4e289ed141e0bc44d68f7d1759051e0688f470c4618a421f8155093d04c60988b47028b444c4ed4131810e0cf40a2813122262e4c6df8af282630ac44e2813113d90516091814505da283a0a2c0b9024623f407ec4ab066a369c6d184050d2a469409e8623093e10fa05cc0630235021e25581231dde1bcc05c80fd0356046c1768e13010e054a07ec07b01733bbc3a086f30faa048c05c8405027a12ac19a91a50d2a188c24f817b17fa43ac1788b5704ce2a6a05cd03b0dd61c6405c8eef0de6101409e87d509560cd409191a50d2a188c315849f01a60c3421f81b50ff237a47098ba30ae62d5c07e82651535048e09181451449048e09191131805048e0bc8122828b05dc09141319d8a034a097c12d02f230042558499033a05e40948b9317fa401409c812f0dca2d1c33f8da701a61014072813d151e02a454a8af2825f036c0938f6717f604b619483110cca19ec4258177214a)) (q (ReplayFast.packedGroup 6 0x1b477d802100ce04b404f8d5302f235ec1f48cc9013a033c6b384710b55033e08e8d78813f02040db81c7013e02e60278d52813f314c0c48a3080cf020c0448efb0042057c0088091010200dc0ae801700da01bc04f8179082206dc0ca83d5011a12540d08439055e0a9c2848617060a2334074838d08f6188c279840f0196037c03380a91e8e2942054cf27095631ec4028c2e813f020c0448efb0042057c0088179012202040db803702ba005c036819507aa125421c808d03420abc15385090c2e0c1446680e9071a11ec31184f3081e032c07d8cc901623d1c50682e7143501a6034808d818a16b413a406384be0f92008c15f01220224040806d00f6057c0db8d4700c602440468047032a013c05f80d9002235b2031c20101220d5402380150122027c1aa80a900c602e40fa8091027e076422f8d270a36057c0ae8ced0f66340a05cc08d018a08743cd809521aa024409f808903b204ac66b80cf01a207d469881810a36070438386ff0d5213fc68e81a1027633cc08a873c8153024409f8d6a80c7100c031409f8122065404f8091027e02343cd8184813f04fc1ea840b00ee0612032c529006500660328c3900ca00640d280470152034c2938209017a45bc05c809e81a706540868474815301940d28195033602a423d847502ba10e430b82af01a607f42af40d3832a11d421c8ebd0d8902a60cd8527017a156c04fc091078a0d947134065834a04cc0af815b127a04b200cc1a5003201940af813312790196334815518721c6c2ad404781a6011c00b806d0ae602a404f806501da01ec7318187110d034e023806d0ae602a40329113017e027c06980ed1cc6047c51840ed808200cc24980ec813f011c0ca809f01b2044a08fc04f110d027e1c1809f023d044e4c68501022600cc2c7856b03bd047e8b9815d010d01060ca8033017a010204fc439092602a40328047032a0e0c0ef8d8f02e2057404f8091023e05320b8c3831ee20bec2b04065831e10cc0cc80651e5d02a60238195034a036423e40478046065406c804702e2005c6188327220202a20b8c335008e02a40ca80d9002e15cc04d81730e7e40540b88c2882e7368c7c7859902e5011e02380a882e31d6c37281310162462c80283f302422e7c0278171031102a60ca80d9002e01b42b980a9017d00ae015873a8153008c0e48a5301ee0c447fc80a90e7e404c50541c9863e3fd43e786bd1ff201f450d41b7886606da08fc501023d04b601980bd07e1049680d8c5880c7018c6a38d43024a3532031c0631abe04746b54063823604b46b1403d807a018a034c06900c5071e6f4806282a7054c03141bda37e018a0b4c16900c506de6e1806282df05bc031416b82d6018a070c0e100c505ce0b98062829f053c03140fd81fa018a0b8c17100c506ce4288062821b043403140818102018a0c8c19100c5035606a80628137026c03140b38166018a06cc0d900c506be2738062835720f403141a99c4a018a0d3c6bf00c506964718062833b2374031419b994a018a0cccfd100c5065e7b08062831b06340314195895a018a0c9c4af00c5063e24b80628317131c0314179898a018a0acc49900c5053603183830f5d03e6213806281cb04746b340bb90aa018a019c55f0066156205bc789000a1ed2054c77d0269027e28581a880ff0564606806d1422126403f8c13107a1a345a4841d0ae6226a03fc15900da28442558c0d093212bc34680b10ae6162c20e8139169201fc372875b200a0fbc5ca83cd011e3b1407c8c0f179e16cc15a917901961864604407f82b201b4508883d1826369c6d1840500fe02c40ac806d14222e5418b8f890dd61d7c606841d095e1264346868b0ae616341f783cd013e38dc30e409f827a056424c80b70152244c5e78149181101fe0478ec5181e3ce45e7403d8876322201bc15500c601b40bc80370a6e00642628135017600f403f827501ca01e40b1815f03ea2eb416c85971002354c6bc811d01fd01fe0bc84c5096609d4034cf610d1a23342e7890a807b05540318019026a02ec0bc84c500da14dc01b803d0d3e01a408485ad04f23e8c149809f00fd01a601e8063003204d426281550a6e12cc762842d0d1a11e432788cc807b05540318019026a02ec036803702f200f408485ad04f20a4c03c8162807b3b1412f8037026a055405d85971afe01a40dd803d1af104d60aa853708ba19244c386730a0607dc2ae40e381c6018a03dc0d3027e02fa00cc063021a018c259815508f2192401b806d098e006425984c70932165c6bf8947027e35c201bc06302aa05342198833006e00841ea8190806f018c24b8155086604d401b816080c701ec03140bb8abe00cc05d41639942354c0a08d78817702f405d8558800300044a340ff99e235946b182990cd6071a05ec55f0066376a04fc09f08e101f619a807c807f0c4401f85bf13f500fe18890971169000e0b189c3000606d44e78311138600fc4e98e3305ce270201fc4ab05da0b9c4df89c1017e20244de82f110b2268a001c00302c6270a001c9cf0006274438f8327007e02f2001c9cf0006062c4e087fd13a618a418880fe83170b9c4e7417d809e356a07fc4a70652252a035c55f1dea00ce0c585070a0a140c2aa855303b208040fb80331926356c6958d17004e3c4437e87490e9a17cc6ae80ff1a8a) (ReplayFast.packedGroup 6 0x2fc83687cf0d7a380417689d480cb01b402e8ec5109e269202ec06d1352097c4eb404f870610fa026c1a1055e08b423e8238809701b4021c25f134d010612f89ae807f01040bd403d821e19b201dc06d212600fc529402b9f2600aa019c0f9014100c60368dbc805b01b419a8327143500a603680b10359009e37786fb016243ec09c9005010a3c0c5a98ec5173d00961da8064803b03e47b8401580163e22007c3350135002e1888076800f0674002c015003a01b4003800500de01741fc800f00220b6c16c867720ee002c6c04015800a019c003801d00da00140078083004e02f43378d7f006607fc0ec80251a22354c54f8014804f36040408d66804b057c002401d80da01ec6b8400780da00140af803b0f6a0dc42878d7f1d72001a00acd21003a33e2003cd111a7635e47408cf8800b001401e8043000e036c6504007816e06946fc40059a2200140b18ca11af2001c6c08d790252359c0278df703260fe41fd86671afe34846be8cdd09e217240f5801500223a1403c40158a2e344469d824b009a3b9c1208709037e1ddc2cd8634800f32840948d6700da0fec29980a919ba37dc3c7839307f2348469d8d7d004e146c120804a800b00141bb81231de634440368007010602046c080bd0a4e071433786651afe040c0ec8ca1199200946ff82b90059001e0de8101213d001600a8005000e01b46888ca11ace0fec0328e0519ba0fd40c88df9010e354c33781351cca360415e8cc901ce00c200ac06d1a2232846b383fb19ba1ed46a98029002a1e3c3c48d3b07f235f4120851f009706040258017087e2a9c66480e7012e035c36586cd02861c2a00acd1100ca1ed433283fb19ba14a422f8195010e140c337855d1b0211e474281d9087607dc69d80150a420a343d9813b19f1021e6bf80871b020f0c0ec802d1942354c01480650cca0ae46ff80c31a41021e87b80648107005c21f408188c6344203bc31f185101d68898b9e803f0f1400f406b9f0a24fa034c1b1017e271c17f8a1080cf00043db4063829227f2008c0f90f1d002e00b80390016004408840338782149c019855c80c302f4035907680bf0bc476a405d9ace033c6a9405b9cae05aa02ac0550691016600f8f0b010d015e0368aa707261e242678eb301ba01dc01a816e80ab10d42e781b2809b145c2a38797009901460cb8074809f1a6c0c983f5089d00f66b88ca1024e359a019c4cf01d600ca017c1930315007e0bb801f1922046c64a401f82ee049c0978d42802b0144399400180da057c0ae8001001e01540de847b22e600f421c8015003e013c2c88f151a3234b41dd8cf104b63b74167802f05623afc10b83531e42359200fc00f02be054c22f815f02ba003c036800100aa06f400f801500b233ac1de80471a72340469b8d3109de015c28c85bb00b605143a9879902a20ba40a3405982ba01b4000800f00aa45cc21c847b037a007c01e803b02be117c0f8805f04b63b74167809300420ac475f8217012a3c84157805d1a1633d468f8057022a016202ec05d19ca33dc0f482970e51017628c805b19fe343c017835280b7015c03340599d5a05fc0178638809f003c0af8152802b01b4000800f02ba057c00a804e80ab00ec03083b30125013e01d819508be013c049805d00c2007c6dc8d0519e2358c7408d64809f0ecc1dd8d0500b633c200ac00f007600040ae815f08be0ddc02c8523037a007c00a8d0b03c6013c1de8145008e341c3a98d0d0f3213bc2dd8146809f0ddc0de8017006e3c4c6dc829b055e19e41794015801e05741bb81bd003e148c02c815f08be0e0415c81b90ea21d54370870d0296070c08a80c6801f0054007815d0572344200ac0631a75003e0318d3b02ba34440c08d5302be06dc00b806d08be0154007803719f20054018896b009e2f8c06688048063013c500400f80aa06040078d5302ba057c22f83b7078200f42c88095002a33c467a8523028a3a2416840158062236a007c047000201b400a814d001d0056000815d02d2038c1c183c2801f003c3cd801480c70574000825b006e0e0c0ae800104b6057c0ab80370b2201b423d91731dba0b3c164849304aa018a033c1151d060512031ceaf014500461888072801f001c0078092800301b400880830112019c01080630001019e0ae809f00790006048803701de0804044815f010207640ae845f0002354c0728d0b19ea358c7f58d36800300440008201015219da000c09102ba04b400080670112020c0ae801700da01a48b9803d085a0234010406980da004400081790112020c0ae8017032a027c1c6806900410006033815f0122022404081b700da165c04e8573015600044a2817d024902ae0af8091011202040db80670b2e35fc0dd810f1af102a60bc8800813b057c0488089010206dc0338597002200dc041815d002e01b404e80df007a00848b9843908f6165c2088945011a130c05580a90a5a1e9c2d480d2815345cc249847b00de23ec2b880cb015207ec28a856481bf00440bc80910112057c0408083002e01b40ca83f9013e008407a83f5071a023424a843901a7068c083409f82f2065404f409d82be0244044808100ce00440bc808302ba065404e8021007a027e1fa9194813b06dc2cb86671af6354c06783e91992027423880fe80cf00440af809101120204041815d002e))) (q (q (ReplayFast.packedGroup 6 0x2460681a500723b1405340078082005c01f801d001a00840038c29005a1b943758da70daa1d7c0098b4f00460cc401a8025002a05b42418039027a0fb40968141004e00c466d4013985208ec6f68012800f00140068021002e0074087802b1af2012402080ed000d007600e8021038e042c664401d82b200ba003c03f197a015c0038058800306746f680f901c20e0c0198001127d006602080010706006400e40418cca0012013c141198500460658010800b00340024003804e000a01fc13f000500f63888002807717a4001403980da0c3201bc139000500d67098002806701b47c2403180da3a2a016d17f0005009685a80028047034400140218162000a00fc41d0005006e03680c4802b03c4001401181e6000a006c3270041001600b806d0006003461380051856008c8498ded087e2f545a784a9155e05d43798afb0dce0ebc00a400580061a4419a84ab003605640478009017640142db8004801b005c001800d003e00b40588003083a00446f681c716a215cc43d4011800601b40c98c2f095645d45a88025173a40143728da71b4625bc20290331f1e032c09e86230b3200c421f803908c20b7439a83cd1f6a004420540319b4e101409e800f000900960368ec517ae45e421f8923004900b600f806d00062bf4057802d01f2031420e8cbc805b000c0988afd015e0c6c0b28f3500e61bac3af86b907e605042e2401f8326003406c801f021200a60148cc8803f212c03f81590176035405c400d800600ac6168049005a30c48ba8b53001a00040238173001e08643728105231640140428121173e01c48648045020e0e3400f400d80da00b4618843f001a000c0368105083a00c4062859510f22bfa018c003083a45d45a9825f1d8a2a6403a83170e2201cc065806f057e08cc619402d80da000c0118ded087e02d45a9402ba09e000a00dc0031852006c6154021a202000a00dc5e90027000c827901b22fe247461585790b0a1b9437784ab066a368c3e786970d2a169c768400780da00d402d400380da005c0098003017e006c50b80211422001c219800100fa03f407b86e5019219f44f581c72342162c090819d029e00fa003c06d0006005c0da801b142e004c314802114221a4405f8007033a043c0ad8d8100aa35e2010c06d002e000c00980bf003601f407b843d0049006e03680170006006c5088013017e01f407b8159011e27ac82e86e51b4e101409e80bb0009006e03680170026000c05f807d109603da009c01700da004c0018a1b00da000c50b80bf0042006c0d58a1113b203244f5821f05c6270c0c689fc804301b400180bf142e008408780611af100860368003142e03e401089eb05de26ac015843f034a254a015c06d0122000c07b80bf21ce1f3435d867d0952097c499819e804301b407c800301ee02fc50b90e70f921da401080910056048409b8133142224fc225804e805701b400180f7017e439c3e686bb0f86369c2bf90190cfa0294427804d176606d2010c06d000626ac01089fd067e0a04018402180da000c1748a16802701b40018017143600841d78012804301b400b8003017e03dc2bf8021142200ac0e589ea8057005c00180f7063e004c015830521b200b483b80530ce500b6036801300560c1486c8023036a000c00b909313fa02fc17b8e1b16be1f0c39185db1eaa19e405980508057149484a402180da005c0018ded13b203dc01181b5212600844f5819d11d90086036800313fa0cac18f80bf00c62ecc25480ac802701b400b8ded04e9000e03680030056023c016801313de008451a909305be2802010c19300da00ac01680130622000c04789ef01b20d0c05f84ab00d22024175804113b9004e015884b000701b4009802114a202fc255831105fe202400189e50066017c12f89b6806701b4010802d14620324015401380da0084015802d146203244fb8303035615cc4f280130006063416f8a08805b10f401581590176069c05c40258326056405d818b034e00140ae8123004a058a015c06d064e0c4401080bf202a1cfc3a08da70dce36bc0b3913720da00ac5278a530076008c060402180da008411d80bf0cca0b9c17f82f105da000c0258ec500b900860368343008600b405f802100661894529403380da0d0c0218021062200b405f86250f76279a010c06d00860d0c0168311017e0d1439f86ed0e821b9c6ca802b0e861adc3a286b90042022c2b983e10352176c019843f006e0b9c50640339b4e12a482d8119007900860368043068600b418880bf068a1cfc6d386ed0e821b9c6ca802b02421d1435c8033036a416c010813d0b320f3c38d89ba806701b407c803307060694000806a8043064c03680f906221bb41a2873f0e821b9c6ca802b0242369c25482e72222416c50680cb027a102c76c84090f7a0f341ea83d3070e1cd40108431022e28d2015c06d1b46369c05f81830055010e0368043017e071c2b9819b035e0c8418883450e8a1ae407c808a808701b41a1804300ca019c21f877b05ce282a026c1a1208a0abc0268f2b131a17bc0c8406780da0c9c33280bf05fe000c18882e714160a0419f8ec5068a1cfc3a08da70dce416c6ca813d02420b4c16b8161175a3b72032c06d00860bb44fc404380da199405f82ff000641b43e786bd05e20b9c700806500ce0bb4021406780da) (ReplayFast.packedGroup 2 0x14015801d01f20034001800f070630c430f8bd900320b8c5cf4003800a00ac00f8021003a003401c84a900061f748d28c3100163b1412f8b9f05de2a62005c00500820d042da87c1003a00347818bd90dee0b8c36a8b9f00220262004c005003a001c07c800d1852002c01686e50dde369c3e78dd11e82)) (q (ReplayFast.packedGroup 1 0xa2000c017000e00740068003000a30a45a7802d00761b946158da7004a000401c400581f200ac5a98023006e12a401e803900322e7a001c0070012) (ReplayFast.packedGroup 0 0x400b801b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28005 : (runProg 6 (evenMask 217) (s28005,get4 s28005 0) p28005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h38 h44 h64 h76 h79 h80 h92 h94 h102 h103 h108 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6649 u44 44) u64 64) u108 108) u128 128)
  have u77 := (R (R (R (R Z6650 u44 44) u64 64) u108 108) u128 128)
  have u61 := (R (R (R (R Z6651 u44 44) u64 64) u108 108) u128 128)
  have u125 := (R (R (R (R Z6652 u44 44) u64 64) u108 108) u128 128)
  have u88 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u108 108) u128 128)
  have u28 := (R (R (R (R (R Z7717 u44 44) u64 64) u92 92) u108 108) u128 128)
  have good : Claims4 f s28005 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4008,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 Z1034 88),Z4842,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u103 Z2015 103),(R Z5713 u120 120),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2982⟩,⟨⟨(R u76 Z172 76),Z4360,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u93 Z1281 93),Z5347,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),Z6734,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u80 Z388 80),Z4513,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1477 29),Z5463,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2549 113),(R (R Z7325 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4705,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1791 u39 39),(R Z5583 u120 120),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2749,(R (R (R (R Z7832 u44 44) u64 64) u108 108) u128 128),Z2749,Z2749⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4038,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z4863,Z1114,Z1114⟩,⟨Z2048,Z5744,Z2048,Z2048⟩,Z2998⟩,⟨⟨(R u65 Z233 65),Z4396,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1342,(R Z5399 u120 120),Z1342,Z1342⟩,⟨(R u45 Z2383 45),(R (R (R (R Z6868 u44 44) u64 64) u108 108) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z459,(R Z4539 u120 120),Z459,Z459⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,⟨(R u49 Z2590 49),(R (R (R (R Z7551 u44 44) u64 64) u108 108) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3540⟩,⟨⟨Z920,Z4732,Z920,Z920⟩,⟨Z1828,Z5607,Z1828,Z1828⟩,Z2794,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4266,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1167,(R Z4894 u120 120),Z1167,Z1167⟩,⟨Z2145,(R Z5783 u120 120),Z2145,Z2145⟩,Z3031⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4425,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1376,Z5421,Z1376,Z1376⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z7015 u64 64) u128 128),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3351⟩,⟨⟨(R u15 Z525 15),Z4583,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1594 93),Z5529,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2646,(R (R Z7632 u64 64) u128 128),Z2646,Z2646⟩,Z3615⟩,⟨⟨Z959,Z4801,Z959,Z959⟩,⟨Z1863,Z5646,Z1863,Z1863⟩,(R (R Z2864 u24 24) u64 64),Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4316,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1229 88),(R Z5323 u120 120),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2205,Z5855,Z2205,Z2205⟩,Z3050⟩,⟨⟨(R u103 Z345 103),Z4469,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u28 Z1415 28),Z5442,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u113 Z2515 113),(R (R Z7172 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3427⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4677 u120 120),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1727,Z5566,Z1727,Z1727⟩,⟨(R Z2680 u120 120),Z7771,(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3677⟩,⟨⟨(R u28 Z997 28),Z4821,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u38 Z1934 38),Z5670,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2952,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1051 29),Z4846,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2026 103),Z5732,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2986⟩,⟨⟨(R u76 Z181 76),Z4368,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u93 Z1293 93),Z5352,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2313 109),(R (R Z6799 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R (R Z3206 u94 94) u125 125) u128 128)⟩,⟨⟨(R u80 Z394 80),Z4525,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1493 93),Z5489,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2553 113),(R (R Z7376 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3503⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4712 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1799,Z5587,Z1799,Z1799⟩,⟨(R u38 Z2754 38),(R (R Z7847 u64 64) u128 128),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4042,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1119 u24 24),Z4867,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2063 103),(R Z5748 u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3005⟩,⟨⟨(R u14 Z255 14),Z4402,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5404 u120 120),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z6882 u64 64) u128 128),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3319⟩,⟨⟨(R u14 Z477 14),Z4546,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1557 29),Z5507,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2604 113),Z7591,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3575⟩,⟨⟨Z926,Z4787,Z926,Z926⟩,⟨Z1837,Z5615,Z1837,Z1837⟩,(R u103 Z2827 103),Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4292,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1172 u24 24),(R Z4898 u120 120),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z5839 u120 120),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3035⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4442,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1401,(R Z5427 u120 120),Z1401,Z1401⟩,⟨(R u49 Z2492 49),(R (R (R (R Z7021 u44 44) u64 64) u108 108) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3384⟩,⟨⟨(R u15 Z531 15),Z4652,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,Z5535,Z1659,Z1659⟩,⟨Z2651,Z7743,Z2651,Z2651⟩,Z3619⟩,⟨⟨Z970,Z4807,Z970,Z970⟩,⟨(R Z1869 u108 108),Z5650,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u49 Z2895 49),Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4325,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1235 88),Z5328,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R Z2212 u44 44),(R Z5859 u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u28 Z3061 28)⟩,⟨⟨Z357,Z4486,Z357,Z357⟩,⟨(R u28 Z1422 28),Z5449,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u113 Z2519 113),Z7217,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3454⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4688,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨Z1753,Z5571,Z1753,Z1753⟩,⟨(R u113 Z2708 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩,⟨⟨(R u28 Z1004 28),Z4825,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u38 Z1943 38),Z5696,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2961,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4030,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1070 93),Z4852,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2030,Z5736,Z2030,Z2030⟩,Z2990⟩,⟨⟨(R u76 Z187 76),Z4374,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u28 Z1310 28),Z5367,(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u109 Z2319 109),(R (R Z6841 u44 44) u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3211⟩,⟨⟨(R u88 Z398 88),Z4530,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5494,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7382 u44 44) u64 64) u108 108) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3524⟩,⟨⟨Z894,(R Z4720 u120 120),Z894,Z894⟩,⟨(R u103 Z1810 103),Z5596,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R Z2782 u120 120),Z3771⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4046,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1125 88),Z4886,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z2084 45),Z5752,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3016⟩,⟨⟨(R u38 (R u14 Z262 14) 38),(R Z4408 u120 120),(R u38 (R u14 Z262 14) 38),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1360,Z5410,Z1360,Z1360⟩,⟨(R u109 Z2411 109),Z6954,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3325⟩,⟨⟨(R u76 Z489 76),Z4550,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5515,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2614 113),(R (R Z7605 u44 44) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3587⟩,⟨⟨Z930,Z4793,Z930,Z930⟩,⟨Z1845,Z5636,Z1845,Z1845⟩,Z2831,Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4296,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1178 88),Z4902,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2179,Z5846,Z2179,Z2179⟩,Z3042⟩,⟨⟨(R u15 Z308 15),Z4452,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1406,Z5432,Z1406,Z1406⟩,⟨(R u113 Z2507 113),(R (R Z7067 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3393⟩,⟨⟨(R u76 Z546 76),(R Z4660 u120 120),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5539,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2668,(R (R Z7751 u44 44) u108 108),Z2668,Z2668⟩,Z3647⟩,⟨⟨Z984,Z4811,Z984,Z984⟩,⟨(R u45 (R u38 Z1880 38) 45),Z5657,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,(R u113 Z2927 113),Z3880⟩⟩,⟨⟨⟨Z147,Z4346,Z147,Z147⟩,⟨(R u88 Z1244 88),Z5335,(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2232,(R Z5865 u120 120),Z2232,Z2232⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z375 u16 16),Z4495,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1431 28),Z5453,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u49 Z2524 49),(R (R Z7258 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z4695 u120 120),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R Z1761 u102 102),Z5575,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2731 u125 125),(R (R (R (R Z7802 u44 44) u64 64) u108 108) u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3719⟩,⟨⟨Z1018,Z4832,Z1018,Z1018⟩,⟨(R (R u38 Z1949 38) u46 46),Z5701,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,Z2969,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4034 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),Z4857,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u38 Z2044 38),Z5740,(R u38 Z2044 38),(R u38 Z2044 38)⟩,Z2994⟩,⟨⟨(R u1 Z207 1),Z4378,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u28 Z1323 28),Z5371,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 Z2358 109),(R (R Z6856 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3237 u61 61)⟩,⟨⟨(R Z429 u13 13),Z4535,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u29 Z1507 29),Z5498,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2578 49),(R (R Z7532 u44 44) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3531⟩,⟨⟨Z904,Z4726,Z904,Z904⟩,⟨Z1821,Z5603,Z1821,Z1821⟩,Z2787,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4256,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1146 u94 94),(R Z4890 u120 120),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 Z2121 109),(R Z5779 u120 120),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3026⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z4415,(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,⟨(R u28 Z1368 28),(R Z5414 u120 120),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2435,(R (R Z7000 u64 64) u128 128),Z2435,Z2435⟩,Z3335⟩,⟨⟨Z505,Z4568,Z505,Z505⟩,⟨(R u93 Z1581 93),Z5525,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2628,(R (R Z7613 u44 44) u108 108),Z2628,Z2628⟩,Z3595⟩,⟨⟨Z936,Z4797,Z936,Z936⟩,⟨Z1854,Z5641,Z1854,Z1854⟩,Z2843,Z3857⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4308,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1186,Z5316,Z1186,Z1186⟩,⟨(R Z2185 u108 108),Z5850,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3046⟩,⟨⟨(R u103 Z330 103),Z4462,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1410 u92 92),Z5438,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2511 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3401⟩,⟨⟨(R Z564 u79 79),Z4672,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5546,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2675 u120 120),(R (R Z7765 u64 64) u128 128),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3656⟩,⟨⟨Z989,Z4815,Z989,Z989⟩,⟨(R u38 Z1925 38),Z5661,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R Z2942 u125 125),Z3884⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4352,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R u88 Z1253 88) u120 120),Z5339,(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R Z2238 u108 108),(R Z5869 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R (R Z3104 u92 92) u108 108) u128 128)⟩,⟨⟨Z380,Z4506,Z380,Z380⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5459,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7277 u44 44) u64 64) u108 108) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3465⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4701,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1773,Z5579,Z1773,Z1773⟩,⟨(R u38 Z2742 38),(R (R (R (R Z7822 u44 44) u64 64) u108 108) u128 128),(R u38 Z2742 38),(R u38 Z2742 38)⟩,Z3739⟩,⟨⟨Z1025,Z4836,Z1025,Z1025⟩,⟨(R u103 Z2009 103),Z5707,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2975,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4012,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z4843,Z1042,Z1042⟩,⟨(R u103 Z2022 103),Z5714,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2983⟩,⟨⟨(R u76 Z175 76),Z4361,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1286 93),(R Z5348 u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2303 45),Z6742,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u88 Z391 88),Z4514,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R Z5469 u120 120),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2550 113),Z7354,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4706,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1796 103),Z5584,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u38 Z2750 38),(R (R Z7839 u64 64) u128 128),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3760⟩⟩,⟨⟨⟨Z35,Z4039,Z35,Z35⟩,⟨(R Z1116 u24 24),(R Z4864 u120 120),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2049,Z5745,Z2049,Z2049⟩,Z2999⟩,⟨⟨(R Z244 u77 77),Z4397,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1343,Z5400,Z1343,Z1343⟩,⟨(R u45 Z2385 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u14 Z465 14),(R Z4540 u120 120),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u29 Z1554 29),(R Z5503 u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2591 49),(R (R Z7556 u64 64) u128 128),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3542⟩,⟨⟨Z922,Z4784,Z922,Z922⟩,⟨Z1830,Z5611,Z1830,Z1830⟩,Z2796,Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4270,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1169 u24 24),Z4895,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2146,(R Z5784 u120 120),Z2146,Z2146⟩,Z3032⟩,⟨⟨(R Z296 u102 102),Z4426,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1380,Z5424,Z1380,Z1380⟩,⟨(R u80 Z2470 80),(R (R Z7016 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3352⟩,⟨⟨Z528,Z4584,Z528,Z528⟩,⟨Z1606,Z5530,Z1606,Z1606⟩,⟨Z2647,(R (R Z7734 u44 44) u108 108),Z2647,Z2647⟩,Z3616⟩,⟨⟨Z960,Z4802,Z960,Z960⟩,⟨(R Z1865 u108 108),(R Z5647 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2865 u24 24) u64 64),Z3873⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4318,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1230 88),Z5324,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2209,Z5856,Z2209,Z2209⟩,Z3051⟩,⟨⟨(R Z347 u79 79),Z4470,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u28 Z1417 28),Z5443,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u113 Z2516 113),(R (R Z7181 u44 44) u108 108),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3430⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4680 u120 120),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u38 Z1729 38),Z5567,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2682 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3679⟩,⟨⟨(R u28 Z998 28),(R Z4822 u120 120),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u38 Z1936 38),(R Z5689 u120 120),(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z2953,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4027,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1056 29),Z4847,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u103 Z2027 103),Z5733,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2987⟩,⟨⟨(R u76 Z182 76),Z4370,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1304,Z5358,Z1304,Z1304⟩,⟨(R u109 Z2314 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R (R Z3207 u94 94) u125 125) u128 128)⟩,⟨⟨(R u88 Z395 88),Z4526,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z5490 u120 120),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,⟨(R u113 Z2554 113),(R (R Z7377 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4714 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1800,Z5588,Z1800,Z1800⟩,⟨Z2769,(R (R Z7851 u64 64) u128 128),Z2769,Z2769⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4043,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1121 u24 24),Z4883,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2065 103),(R Z5749 u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3006⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z4403,(R u38 (R u14 Z256 14) 38),(R u38 (R u14 Z256 14) 38)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5406,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R (R Z6900 u64 64) u128 128),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,Z3320⟩,⟨⟨(R u14 Z478 14),Z4547,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1564 29),Z5508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2605 113),(R (R Z7596 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3581⟩,⟨⟨Z927,Z4788,Z927,Z927⟩,⟨(R Z1839 u44 44),Z5616,(R Z1839 u44 44),(R Z1839 u44 44)⟩,Z2828,Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4293,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1173 u24 24),(R Z4899 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5843 u120 120),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3037⟩,⟨⟨Z300,Z4446,Z300,Z300⟩,⟨Z1402,Z5428,Z1402,Z1402⟩,⟨(R u49 Z2496 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3385⟩,⟨⟨(R Z536 u12 12),Z4655,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5536,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,(R (R Z7747 u64 64) u128 128),Z2652,Z2652⟩,Z3620⟩,⟨⟨Z979,Z4808,Z979,Z979⟩,⟨(R Z1870 u108 108),Z5652,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u49 Z2908 49),Z3877⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1238 88),Z5330,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z2215,Z5862,Z2215,Z2215⟩,(R u28 Z3067 28)⟩,⟨⟨Z360,Z4490,Z360,Z360⟩,⟨(R u28 Z1424 28),(R Z5450 u120 120),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u113 Z2521 113),(R (R Z7220 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3455⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4692,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨Z1754,Z5572,Z1754,Z1754⟩,⟨(R u113 Z2713 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3715⟩,⟨⟨Z1005,Z4827,Z1005,Z1005⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5698 u120 120),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,Z2962,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4031,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1076 93),Z4853,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z2041 38),Z5737,(R u38 Z2041 38),(R u38 Z2041 38)⟩,Z2991⟩,⟨⟨Z190,Z4375,Z190,Z190⟩,⟨(R u28 Z1311 28),Z5368,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u109 Z2322 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4531,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,⟨(R u29 Z1504 29),(R Z5495 u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2558 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3525⟩,⟨⟨Z895,Z4722,Z895,Z895⟩,⟨Z1815,Z5598,Z1815,Z1815⟩,(R (R Z2783 u102 102) u120 120),Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4047,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1133 88),Z4887,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z2110 109),(R Z5770 u120 120),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3018⟩,⟨⟨(R u38 Z263 38),Z4409,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u28 Z1362 28),Z5411,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6958 u64 64) u128 128),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3327⟩,⟨⟨(R u76 Z499 76),Z4551,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1568 29),Z5516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2615 113),Z7607,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3589⟩,⟨⟨Z931,Z4794,Z931,Z931⟩,⟨Z1848,Z5638,Z1848,Z1848⟩,(R u103 Z2832 103),Z3852⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4298 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1179 88),Z4903,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2182,(R Z5847 u120 120),Z2182,Z2182⟩,Z3043⟩,⟨⟨(R u15 Z314 15),(R Z4453 u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1407 u92 92),Z5433,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u113 Z2508 113),Z7089,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3394⟩,⟨⟨(R u76 Z547 76),Z4662,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5540,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2669,(R (R (R (R Z7753 u44 44) u64 64) u108 108) u128 128),Z2669,Z2669⟩,Z3649⟩,⟨⟨Z985,Z4812,Z985,Z985⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5658,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2928 113),Z3881⟩⟩,⟨⟨⟨Z153,Z4349,Z153,Z153⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z5336 u120 120),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨Z2235,Z5866,Z2235,Z2235⟩,(R (R (R Z3101 u92 92) u108 108) u128 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4496,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u28 (R Z1436 u12 12) 28),Z5454,(R u28 (R Z1436 u12 12) 28),(R u28 (R Z1436 u12 12) 28)⟩,⟨(R u49 Z2525 49),(R (R Z7265 u44 44) u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩,⟨⟨(R u15 (R Z750 u13 13) 15),(R Z4696 u120 120),(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1762,Z5576,Z1762,Z1762⟩,⟨Z2734,Z7803,Z2734,Z2734⟩,Z3733⟩,⟨⟨Z1019,Z4833,Z1019,Z1019⟩,⟨(R (R u38 Z1950 38) u46 46),(R Z5702 u120 120),(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,Z2970,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4035 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1088 93),Z4858,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u38 Z2045 38),Z5741,(R u38 Z2045 38),(R u38 Z2045 38)⟩,Z2995⟩,⟨⟨(R u65 Z221 65),Z4379,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,Z5376,Z1327,Z1327⟩,⟨(R u109 Z2361 109),Z6858,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3254⟩,⟨⟨(R u65 Z440 65),Z4536,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5499 u120 120),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2579 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3533⟩,⟨⟨Z906,Z4728,Z906,Z906⟩,⟨Z1822,(R Z5604 u120 120),Z1822,Z1822⟩,Z2789,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4257,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,Z4891,Z1148,Z1148⟩,⟨(R u109 Z2122 109),Z5780,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3028⟩,⟨⟨Z276,Z4416,Z276,Z276⟩,⟨(R u28 Z1369 28),Z5415,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z7002 u44 44) u108 108),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3337⟩,⟨⟨(R Z510 u78 78),Z4572,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1583 93),Z5526,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2633,(R (R (R (R Z7617 u44 44) u64 64) u108 108) u128 128),Z2633,Z2633⟩,Z3596⟩,⟨⟨Z941,Z4798,Z941,Z941⟩,⟨Z1856,(R Z5643 u120 120),Z1856,Z1856⟩,Z2852,Z3860⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4312,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1187,Z5317,Z1187,Z1187⟩,⟨(R Z2186 u108 108),Z5852,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3047⟩,⟨⟨(R u103 Z333 103),Z4463,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1411 u92 92),(R Z5439 u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z7152 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3412⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4674,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1712,(R Z5547 u120 120),Z1712,Z1712⟩,⟨(R Z2676 u120 120),(R (R Z7767 u64 64) u128 128),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3671⟩,⟨⟨(R u28 Z991 28),Z4816,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u38 Z1928 38),Z5662,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2946,Z3885⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4354 u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1254,Z5340,Z1254,Z1254⟩,⟨(R Z2239 u108 108),(R Z5870 u120 120),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3158⟩,⟨⟨(R u88 Z382 88),Z4507,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u29 Z1468 29),(R Z5460 u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2529 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3467⟩,⟨⟨(R u80 Z823 80),Z4702,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R Z1787 u39 39),Z5580,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2745,(R (R (R (R Z7826 u44 44) u64 64) u108 108) u128 128),Z2745,Z2745⟩,Z3741⟩,⟨⟨(R u88 Z1027 88),Z4837,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u103 Z2010 103),Z5710,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2976,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4022,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1044 29),Z4844,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2024 103),Z5715,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2984⟩,⟨⟨(R u76 Z176 76),Z4362,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u93 Z1287 93),Z5349,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2306 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3201⟩,⟨⟨Z392,Z4515,Z392,Z392⟩,⟨(R u93 Z1489 93),Z5470,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2551 113),(R (R Z7363 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4707,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u103 Z1797 103),Z5585,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u38 Z2751 38),(R (R Z7841 u64 64) u128 128),(R u38 Z2751 38),(R u38 Z2751 38)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4040,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1117 u24 24),Z4865,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2050,Z5746,Z2050,Z2050⟩,Z3000⟩,⟨⟨Z247,Z4400,Z247,Z247⟩,⟨Z1353,Z5401,Z1353,Z1353⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z6877 u64 64) u128 128),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u14 Z466 14),Z4542,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u29 Z1555 29),(R Z5504 u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2602 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3559⟩,⟨⟨Z923,Z4785,Z923,Z923⟩,⟨Z1831,Z5612,Z1831,Z1831⟩,Z2802,Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1170 u24 24),Z4896,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2156,(R Z5785 u120 120),Z2156,Z2156⟩,Z3033⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4427,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1386,Z5425,Z1386,Z1386⟩,⟨(R u80 Z2476 80),(R (R Z7017 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3357⟩,⟨⟨(R u15 Z529 15),Z4587,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5531,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2649,(R (R Z7740 u64 64) u128 128),Z2649,Z2649⟩,Z3617⟩,⟨⟨Z962,Z4803,Z962,Z962⟩,⟨(R Z1866 u108 108),(R Z5648 u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R Z2866 u24 24) u64 64),Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4321,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1232 88),Z5325,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R Z2210 u44 44),(R Z5857 u120 120),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3052⟩,⟨⟨Z353,Z4471,Z353,Z353⟩,⟨(R u28 Z1418 28),Z5447,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u113 Z2517 113),(R (R Z7208 u44 44) u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3451⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4682,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u38 Z1730 38),(R Z5568 u120 120),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2688 49),(R (R Z7779 u44 44) u108 108),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3707⟩,⟨⟨Z999,Z4823,Z999,Z999⟩,⟨(R u38 Z1937 38),Z5693,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2958,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4028,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1057 29),Z4848,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2028 103),(R Z5734 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2988⟩,⟨⟨(R u76 Z184 76),Z4372,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1307,(R Z5359 u120 120),Z1307,Z1307⟩,⟨(R u109 Z2315 109),(R (R Z6811 u44 44) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨(R u88 (R u80 Z396 80) 88),Z4528,(R u88 (R u80 Z396 80) 88),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u29 Z1501 29),Z5492,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2555 113),(R (R Z7378 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4716 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),Z5593,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2778,(R (R Z7852 u64 64) u128 128),Z2778,Z2778⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4044,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1122 88),Z4884,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R (R Z2082 u102 102) u120 120),Z5750,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3009⟩,⟨⟨(R u14 Z258 14),Z4404,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1358 u94 94),(R Z5408 u120 120),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2409 109),(R (R Z6910 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3321⟩,⟨⟨(R Z483 u12 12),Z4548,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5510,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2612 113),(R (R Z7598 u44 44) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3582⟩,⟨⟨Z928,Z4789,Z928,Z928⟩,⟨(R Z1843 u44 44),Z5633,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u103 Z2829 103),Z3837⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4294,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1175 88),(R Z4900 u120 120),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z2161 u46 46),Z5844,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3038⟩,⟨⟨(R u15 Z302 15),Z4448,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1403,Z5429,Z1403,Z1403⟩,⟨(R u49 Z2505 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3388⟩,⟨⟨(R u76 Z541 76),Z4656,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5537,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2662,(R (R Z7748 u44 44) u108 108),Z2662,Z2662⟩,Z3642⟩,⟨⟨Z980,(R Z4809 u120 120),Z980,Z980⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,(R Z2916 u61 61),Z3878⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4332,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1239 88),Z5333,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2229,(R Z5863 u120 120),Z2229,Z2229⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨Z366,Z4492,Z366,Z366⟩,⟨(R u28 Z1426 28),Z5451,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨Z2522,Z7249,Z2522,Z2522⟩,Z3456⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R Z4693 u120 120),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R Z1759 u102 102),(R Z5573 u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2714 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩,⟨⟨(R u28 Z1009 28),Z4828,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5699,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,Z2965,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1077 93),(R Z4855 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z2042 38),Z5738,(R u38 Z2042 38),(R u38 Z2042 38)⟩,Z2992⟩,⟨⟨Z194,Z4376,Z194,Z194⟩,⟨(R u28 Z1321 28),(R Z5369 u120 120),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z6849 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4533,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),Z5496,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2574,(R (R Z7524 u44 44) u108 108),Z2574,Z2574⟩,Z3527⟩,⟨⟨Z900,Z4723,Z900,Z900⟩,⟨Z1818,Z5601,Z1818,Z1818⟩,(R (R Z2784 u102 102) u120 120),Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4048,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1134 88),Z4888,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2115 109),(R Z5775 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3021⟩,⟨⟨(R u14 Z264 14),Z4412,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u28 Z1363 28),(R Z5412 u120 120),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u109 Z2420 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3331⟩,⟨⟨(R u76 Z500 76),Z4552,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5517 u120 120),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2616 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3591⟩,⟨⟨Z932,(R Z4795 u120 120),Z932,Z932⟩,⟨Z1850,(R Z5639 u120 120),Z1850,Z1850⟩,(R u103 Z2833 103),Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4300 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 Z1180 88),Z5314,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2183 u108 108),(R Z5848 u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3044⟩,⟨⟨(R u15 Z317 15),(R Z4456 u120 120),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1408 u92 92),Z5436,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u113 Z2509 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3395⟩,⟨⟨(R u76 Z548 76),Z4666,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5541,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,(R (R Z7758 u64 64) u128 128),Z2670,Z2670⟩,Z3651⟩,⟨⟨Z986,Z4813,Z986,Z986⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5659 u120 120),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2934 113),Z3882⟩⟩,⟨⟨⟨Z154,Z4350,Z154,Z154⟩,⟨(R (R u88 Z1251 88) u120 120),Z5337,(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R Z2236 u108 108),Z5867,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4500 u120 120),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5457,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u49 Z2526 49),(R (R Z7272 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4697,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1763 u102 102),(R Z5577 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2736,(R (R Z7807 u64 64) u128 128),Z2736,Z2736⟩,Z3735⟩,⟨⟨(R u88 Z1021 88),(R Z4834 u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u103 Z2004 103),(R Z5703 u120 120),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2972,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4036 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1095,Z4861,Z1095,Z1095⟩,⟨(R u38 Z2046 38),Z5742,(R u38 Z2046 38),(R u38 Z2046 38)⟩,Z2996⟩,⟨⟨(R u65 Z227 65),Z4384,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1332,(R Z5378 u120 120),Z1332,Z1332⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z6862 u64 64) u128 128),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4537 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1509 29),Z5500,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2586 49),(R (R Z7539 u44 44) u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3536⟩,⟨⟨Z907,Z4730,Z907,Z907⟩,⟨Z1824,Z5605,Z1824,Z1824⟩,Z2791,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4260,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1160,Z4892,Z1160,Z1160⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,Z3029⟩,⟨⟨Z285,Z4420,Z285,Z285⟩,⟨(R u28 Z1370 28),Z5419,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z7009 u44 44) u108 108),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3339⟩,⟨⟨Z512,(R Z4575 u120 120),Z512,Z512⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2639,(R (R Z7622 u64 64) u128 128),Z2639,Z2639⟩,Z3613⟩,⟨⟨Z954,Z4799,Z954,Z954⟩,⟨Z1857,Z5644,Z1857,Z1857⟩,(R (R Z2862 u24 24) u64 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4313,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,Z5321,Z1200,Z1200⟩,⟨(R Z2188 u108 108),(R Z5853 u120 120),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3048⟩,⟨⟨(R u103 Z336 103),Z4466,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1412,Z5440,Z1412,Z1412⟩,⟨(R u113 Z2513 113),(R (R (R (R Z7157 u44 44) u64 64) u108 108) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3417⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4675,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u38 Z1723 38),Z5548,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2677 u120 120),(R (R Z7768 u64 64) u128 128),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3672⟩,⟨⟨Z992,Z4819,Z992,Z992⟩,⟨(R u38 Z1930 38),Z5667,(R u38 Z1930 38),(R u38 Z1930 38)⟩,Z2949,Z3886⟩⟩,⟨⟨⟨Z164,(R Z4356 u120 120),Z164,Z164⟩,⟨(R u29 Z1255 29),Z5341,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2240 u108 108),(R Z5871 u120 120),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u80 Z384 80),Z4510,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u29 Z1470 29),Z5461,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2531 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),Z4703,(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R Z1788 u39 39),(R Z5581 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u38 Z2746 38),(R (R (R (R Z7829 u44 44) u64 64) u108 108) u128 128),(R u38 Z2746 38),(R u38 Z2746 38)⟩,Z3756⟩,⟨⟨(R u88 Z1028 88),Z4838,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z2011 103),Z5711,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2978,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4024,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1050 29),(R Z4845 u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u103 Z2025 103),Z5716,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2985⟩,⟨⟨(R u76 Z178 76),Z4364,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1292 93),Z5350,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R Z6778 u64 64) u128 128),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u88 (R u80 Z393 80) 88),Z4516,(R u88 (R u80 Z393 80) 88),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1490 93),Z5471,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2552 113),(R (R Z7370 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3500⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1798 103),Z5586,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2752,(R (R Z7842 u64 64) u128 128),Z2752,Z2752⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4041,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1118 u24 24),Z4866,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2061 103),(R Z5747 u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3002⟩,⟨⟨(R u14 Z249 14),Z4401,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5403,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2394 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3317⟩,⟨⟨(R u14 Z476 14),Z4545,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5506,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2603 113),Z7589,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3566⟩,⟨⟨Z924,Z4786,Z924,Z924⟩,⟨Z1834,(R Z5613 u120 120),Z1834,Z1834⟩,(R Z2810 u39 39),Z3829⟩⟩,⟨⟨⟨Z87,Z4276,Z87,Z87⟩,⟨(R Z1171 u24 24),Z4897,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5788,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3034⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4432,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1400,Z5426,Z1400,Z1400⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z7019 u44 44) u108 108),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,Z3382⟩,⟨⟨(R u15 Z530 15),Z4588,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5532,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨Z2650,(R (R Z7741 u44 44) u108 108),Z2650,Z2650⟩,Z3618⟩,⟨⟨Z967,Z4806,Z967,Z967⟩,⟨(R Z1868 u108 108),(R Z5649 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2893,Z3875⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4322,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1233 88),Z5326,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R Z2211 u44 44),(R Z5858 u120 120),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u28 Z3056 28)⟩,⟨⟨Z354,Z4476,Z354,Z354⟩,⟨(R u28 Z1420 28),Z5448,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u113 Z2518 113),Z7210,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3452⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4686,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u38 Z1731 38),Z5570,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R Z2705 u61 61),(R (R (R (R Z7781 u44 44) u64 64) u108 108) u128 128),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3708⟩,⟨⟨(R u28 Z1003 28),Z4824,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u38 Z1940 38),(R Z5694 u120 120),(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z2959,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4029,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1065,Z4849,Z1065,Z1065⟩,⟨(R u103 Z2029 103),Z5735,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2989⟩,⟨⟨(R u76 Z185 76),Z4373,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u28 Z1309 28),Z5363,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2318 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R (R Z3209 u94 94) u125 125)⟩,⟨⟨(R u80 Z397 80),Z4529,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1502 29),Z5493,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2556 113),(R (R Z7380 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3521⟩,⟨⟨Z883,(R Z4718 u120 120),Z883,Z883⟩,⟨(R u103 Z1809 103),(R Z5594 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R Z2781 u102 102) u120 120),Z3769⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1124 88),(R Z4885 u120 120),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2083,Z5751,Z2083,Z2083⟩,Z3011⟩,⟨⟨(R u14 Z261 14),(R Z4405 u120 120),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5409,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6912,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3323⟩,⟨⟨(R u76 Z488 76),Z4549,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1566 29),Z5511,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2613 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3585⟩,⟨⟨Z929,Z4792,Z929,Z929⟩,⟨(R Z1844 u44 44),(R Z5634 u120 120),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u103 Z2830 103),Z3843⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4295,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1177 88),Z4901,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2170,Z5845,Z2170,Z2170⟩,Z3041⟩,⟨⟨(R u15 Z305 15),Z4451,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1404,Z5430,Z1404,Z1404⟩,⟨(R u113 Z2506 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3392⟩,⟨⟨(R u76 Z542 76),(R Z4657 u120 120),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5538 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2664,(R (R Z7749 u44 44) u108 108),Z2664,Z2664⟩,Z3644⟩,⟨⟨Z983,Z4810,Z983,Z983⟩,⟨(R u45 (R u38 Z1879 38) 45),Z5656,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,(R u113 Z2921 113),Z3879⟩⟩,⟨⟨⟨Z141,Z4344,Z141,Z141⟩,⟨(R u88 Z1241 88),Z5334,(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2230,(R Z5864 u120 120),Z2230,Z2230⟩,Z3080⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4494,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u28 Z1428 28),Z5452,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u49 Z2523 49),(R (R Z7250 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R Z4694 u120 120),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R Z1760 u102 102),Z5574,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2719 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3718⟩,⟨⟨(R u88 Z1016 88),Z4831,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R u38 Z1948 38) u46 46),Z5700,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,Z2966,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4033 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),Z4856,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u38 Z2043 38),(R Z5739 u120 120),(R u38 Z2043 38),(R u38 Z2043 38)⟩,Z2993⟩,⟨⟨(R u1 Z195 1),Z4377,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u28 Z1322 28),Z5370,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2356 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z414 1),Z4534,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5497,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2577 49),(R (R Z7530 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3528⟩,⟨⟨Z901,Z4724,Z901,Z901⟩,⟨Z1819,Z5602,Z1819,Z1819⟩,(R (R Z2786 u102 102) u120 120),Z3793⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4254,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1137 88),Z4889,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z2116 109),Z5777,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3023⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z4413,(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u28 Z1365 28),(R Z5413 u120 120),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6994 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3333⟩,⟨⟨(R u76 Z501 76),Z4564,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1580 93),Z5521,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2617 113),(R (R Z7612 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3594⟩,⟨⟨Z933,Z4796,Z933,Z933⟩,⟨Z1851,Z5640,Z1851,Z1851⟩,(R Z2835 u120 120),Z3855⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4307,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1181 88),Z5315,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z2184 u108 108),(R Z5849 u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3045⟩,⟨⟨(R Z323 u39 39),Z4458,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1409 u92 92),Z5437,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2510 113),(R (R Z7145 u44 44) u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3399⟩,⟨⟨Z554,Z4670,Z554,Z554⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5545,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2674,(R (R Z7762 u64 64) u128 128),Z2674,Z2674⟩,Z3654⟩,⟨⟨Z988,Z4814,Z988,Z988⟩,⟨(R u109 Z1917 109),Z5660,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u113 Z2939 113),Z3883⟩⟩,⟨⟨⟨Z160,Z4351,Z160,Z160⟩,⟨(R (R u88 Z1252 88) u120 120),Z5338,(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨(R Z2237 u108 108),Z5868,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R (R Z3103 u92 92) u108 108) u128 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4502,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u28 (R Z1438 u12 12) 28),Z5458,(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u49 Z2527 49),(R (R Z7275 u44 44) u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3464⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4699,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1765,Z5578,Z1765,Z1765⟩,⟨(R u38 Z2737 38),(R (R Z7811 u64 64) u128 128),(R u38 Z2737 38),(R u38 Z2737 38)⟩,Z3738⟩,⟨⟨(R u88 Z1022 88),Z4835,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u103 Z2008 103),(R Z5704 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2973,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1101,Z4862,Z1101,Z1101⟩,⟨Z2047,(R Z5743 u120 120),Z2047,Z2047⟩,Z2997⟩,⟨⟨(R u65 Z232 65),Z4394,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1341,Z5380,Z1341,Z1341⟩,⟨Z2382,(R (R Z6863 u44 44) u108 108),Z2382,Z2382⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R Z455 u77 77),(R Z4538 u120 120),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5501,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2588 49),(R (R Z7546 u44 44) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3538⟩,⟨⟨Z908,Z4731,Z908,Z908⟩,⟨Z1825,Z5606,Z1825,Z1825⟩,Z2792,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4262,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1164,Z4893,Z1164,Z1164⟩,⟨Z2144,Z5782,Z2144,Z2144⟩,Z3030⟩,⟨⟨(R Z294 u78 78),Z4422,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1374,Z5420,Z1374,Z1374⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z7011,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3341⟩,⟨⟨(R u15 Z524 15),(R Z4576 u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u93 Z1592 93),(R Z5528 u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2645,(R (R Z7626 u64 64) u128 128),Z2645,Z2645⟩,Z3614⟩,⟨⟨Z958,Z4800,Z958,Z958⟩,⟨Z1860,Z5645,Z1860,Z1860⟩,(R Z2863 u24 24),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1228 88),Z5322,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,Z3049⟩,⟨⟨(R u103 Z342 103),Z4468,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u28 Z1414 28),Z5441,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2514 113),(R (R Z7162 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3424⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4676,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u38 Z1725 38),Z5549,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R Z2679 u120 120),(R (R Z7769 u44 44) u108 108),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3675⟩,⟨⟨Z993,Z4820,Z993,Z993⟩,⟨(R u38 Z1931 38),(R Z5668 u120 120),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2950,Z3946⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4357,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1278,Z5345,Z1278,Z1278⟩,⟨Z2241,(R (R Z6730 u64 64) u128 128),Z2241,Z2241⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4511,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u29 Z1474 29),Z5462,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2532 49),(R (R Z7313 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4704,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1789,(R Z5582 u120 120),Z1789,Z1789⟩,⟨(R u38 Z2748 38),(R (R (R (R Z7831 u44 44) u64 64) u108 108) u128 128),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3758⟩,⟨⟨Z1031,Z4839,Z1031,Z1031⟩,⟨(R u103 Z2013 103),Z5712,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2979,Z4007⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28005 ok28005)
