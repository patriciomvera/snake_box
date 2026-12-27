import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s17190 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008900880974053420) (lf 57349) (lf 57349)) (lf 106114751733905) (lf 942181) (lf 3457393)) (node (node (lf 3154239495) (lf 1144019866924712000) (lf 3154239495) (lf 3154239495)) (lf 106115288719529) (lf 7315693645) (lf 1144009973803499566)) (node (node (lf 10268893321) (lf 1107982275423682582) (lf 10268893321) (lf 10268893321)) (lf 1663171) (lf 2105529) (lf 7895891089861657165840)) (node (node (lf 128104984289447) (lf 9076861025044543668262) (lf 128104984289447) (lf 128104984289447)) (lf 1745093) (lf 3522863) (lf 9371729699350954491928))) (node (node (node (lf 1105927) (lf 9371765740242601426990) (lf 1105927) (lf 1105927)) (lf 31339638579237) (lf 8929278100447367282850) (lf 3473791)) (node (node (lf 114910844559497) (lf 11812167712) (lf 114910844559497) (lf 114910844559497)) (lf 516123) (lf 139654017663150) (lf 1144014371850010678)) (node (node (lf 303139) (lf 1071947978161569824) (lf 303139) (lf 303139)) (lf 1646665) (lf 141304358887647) (lf 8264925050528321617936)) (node (node (lf 15772000427) (lf 9076861034940148318264) (lf 15772000427) (lf 15772000427)) (lf 118211661586583) (lf 3522881) (lf 9371810764144247308312))) (node (node (node (lf 11208417415) (lf 7084369478396991160372) (lf 11208417415) (lf 11208417415)) (lf 65424633159703) (lf 16443547813) (lf 1144003925214478352)) (node (node (lf 47830433718291) (lf 738665108095631368) (lf 47830433718291) (lf 47830433718291)) (lf 8523341879) (lf 2007269) (lf 1008916280780783688)) (node (node (lf 1026919682631049378) (lf 130855843250208) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 630859) (lf 3482023) (lf 9371810759746200797200)) (node (node (lf 15906250925) (lf 1153056760375722092) (lf 15906250925) (lf 15906250925)) (lf 761931) (lf 3539279) (lf 7084369471799921393704))) (node (node (node (lf 756688309946753158) (lf 864791189114060854) (lf 756688309946753158) (lf 756688309946753158)) (lf 1515577) (lf 16577781959) (lf 1144006675268616232)) (node (node (lf 14429642887) (lf 1153030365385375752) (lf 14429642887) (lf 14429642887)) (lf 1441187619047702560) (lf 16577781975) (lf 1144030866671910996)) (node (node (lf 8486322024707295297670) (lf 8781478931584518651940) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1504262754990112782) (lf 3195173) (lf 8264898033328603856920)) (node (lf 131403384938639) (lf 778327) (lf 3408225) (lf 7084360466799689891884)))) (node (node (node (node (lf 1204359) (lf 8265105209906579554348) (lf 1204359) (lf 1204359)) (lf 864788446912512144) (lf 1892581) (lf 3195253)) (node (node (lf 11745222795) (lf 8265105220901695832128) (lf 11745222795) (lf 11745222795)) (lf 12416639129) (lf 130307833233580) (lf 1008905283517022260)) (node (node (lf 12416393353) (lf 140751448227862) (lf 12416393353) (lf 12416393353)) (lf 97926681115941660810297348) (lf 17181868268) (lf 6715371526736136437776)) (node (node (lf 128105521225897) (lf 1071957878195994680) (lf 128105521225897) (lf 128105521225897)) (lf 65426781003847) (lf 3506487) (lf 8264952076524132401176))) (node (node (node (lf 4764803079) (lf 8265006131814288850990) (lf 4764803079) (lf 4764803079)) (lf 101716973740197) (lf 7047258181) (lf 878285499884830736)) (node (node (lf 1466515) (lf 13959651360) (lf 1466515) (lf 1466515)) (lf 1564851) (lf 24696963176) (lf 105558217089088)) (node (node (lf 1400995) (lf 129754184122400) (lf 1400995) (lf 1400995)) (lf 57729259970569) (lf 1148553160883421374) (lf 7822230214356251344912)) (node (node (lf 1417261) (lf 140751448604740) (lf 1417261) (lf 1417261)) (lf 1843415) (lf 3260743) (lf 1008889885857775640))) (node (node (node (lf 13745036271623) (lf 864790089602433076) (lf 13745036271623) (lf 13745036271623)) (lf 101717107957911) (lf 7986815079) (lf 878307490654584856)) (node (node (lf 10256777027746147745798) (lf 114358336356360) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1581247) (lf 2023543) (lf 117653516156995)) (node (node (lf 88859811120682653817520134) (lf 1071984262045827104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 128656485138570) (lf 3260681) (lf 963849490866470928)) (node (lf 34637770711055) (lf 778267) (lf 3473749) (lf 7896071247040891846696))) (node (node (node (lf 9814001136677396004875) (lf 9371846809433940754486) (lf 9814001136677396004875) (lf 9814001136677396004875)) (lf 35737953558569) (lf 1908841) (lf 954857689941966892)) (node (node (lf 18143619768329) (lf 1153049057083326472) (lf 18143619768329) (lf 18143619768329)) (lf 141300197744817) (lf 17249001717) (lf 1144031966183538774)) (node (node (lf 57727112241189) (lf 1062963872275464228) (lf 57727112241189) (lf 57727112241189)) (lf 14027391120) (lf 3326247) (lf 6715389545532692463640)) (node (lf 8781505959783715651726) (lf 1827031) (lf 3514795) (lf 9371756731943835041836)))) (node (node (node (node (lf 1335435) (lf 810743595539005486) (lf 1335435) (lf 1335435)) (lf 7717937171) (lf 1876131) (lf 3449251)) (node (node (lf 18143082831881) (lf 1144030862041055308) (lf 18143082831881) (lf 18143082831881)) (lf 12953526425) (lf 909359) (lf 1144021519816441908)) (node (node (lf 14899396750) (lf 114360215437344) (lf 14899396750) (lf 14899396750)) (lf 125358554259650) (lf 1999084) (lf 9371702673355143708688)) (node (node (lf 8560118005452542083208) (lf 130855843790958) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 12617996332616565440534) (lf 3391803) (lf 819738700165857304))) (node (node (node (lf 4765048839) (lf 963865983540887598) (lf 4765048839) (lf 4765048839)) (lf 16443187381) (lf 7852564517) (lf 819744752043212816)) (node (node (lf 1253523) (lf 891820483057057819) (lf 1253523) (lf 1253523)) (lf 4362575925) (lf 16577896691) (lf 963875879145439267)) (node (node (lf 88255274378863047984037892) (lf 1044936275599491104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 128107132035271) (lf 2105569) (lf 7084369458605781860368)) (node (node (lf 1351139265865949226) (lf 140751448621126) (lf 1351139265865949226) (lf 1351139265865949226)) (lf 1745097) (lf 3440973) (lf 9371909843336049639448))) (node (node (node (lf 79791760605864921497911300) (lf 8265042163909842763828) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 135802102669463) (lf 7986798631) (lf 1008889885857701912)) (node (node (lf 10268893331) (lf 936838891573641224) (lf 10268893331) (lf 10268893331)) (lf 17114325175) (lf 13798732086116386258998) (lf 139648916504652)) (node (node (lf 100616656707719) (lf 140753998102560) (lf 100616656707719) (lf 100616656707719)) (lf 1495254456089550922) (lf 3457297) (lf 9371900831738748370960)) (node (lf 97318524510375) (lf 14899888330) (lf 3473751) (lf 1144006672785178664))) (node (node (node (lf 11476787339) (lf 1144014369366573110) (lf 11476787339) (lf 11476787339)) (lf 35737953542169) (lf 1049465172316979368) (lf 1144021519279570988)) (node (node (lf 1261025489527685128) (lf 936838891976294414) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140750441922736) (lf 2023609) (lf 6198790635077291409424)) (node (node (lf 31338833158153) (lf 140751448342564) (lf 31338833158153) (lf 31338833158153)) (lf 5839167571) (lf 3457325) (lf 8264916047727113371672)) (node (lf 106114751783085) (lf 1585320401457348640) (lf 3178857) (lf 9371765739143089799212)))) (node (node (node (node (lf 873787397950750854) (lf 819750794793762862) (lf 873787397950750854) (lf 873787397950750854)) (lf 12282388627) (lf 1990891) (lf 3359103)) (node (node (lf 14026940559) (lf 9371954912317672259668) (lf 14026940559) (lf 14026940559)) (lf 499763) (lf 140203773452463) (lf 954863182198366262)) (node (node (lf 35736342700049) (lf 140748494503968) (lf 35736342700049) (lf 35736342700049)) (lf 963880284776317062) (lf 14093884496544902398014) (lf 6641611572038928285712)) (node (node (lf 3154485291) (lf 1108015262517346412) (lf 3154485291) (lf 3154485291)) (lf 14967038103) (lf 3408193) (lf 864774696439644184))) (node (node (node (lf 13355786375) (lf 9371900848231422787630) (lf 13355786375) (lf 13355786375)) (lf 31339772698647) (lf 16443613413) (lf 954842291477438480)) (node (node (lf 1745049) (lf 130855843250203) (lf 1745049) (lf 1745049)) (lf 4362592311) (lf 2007157) (lf 1008913531800387648)) (node (node (lf 125906229502117) (lf 1107993268392067104) (lf 125906229502117) (lf 125906229502117)) (lf 15638012101) (lf 3187075) (lf 864770298393133072)) (node (node (lf 130304007577771) (lf 140753461969006) (lf 130304007577771) (lf 130304007577771)) (lf 1646745) (lf 3359055) (lf 7084360464600666636328))) (node (node (node (lf 84122371432583) (lf 1144013269854945332) (lf 84122371432583) (lf 84122371432583)) (lf 9076653869361651925158) (lf 15638257831) (lf 1144021517937393688)) (node (node (lf 100615582834823) (lf 7305793433487435923464) (lf 100615582834823) (lf 100615582834823)) (lf 1581121) (lf 16577880247) (lf 1008922871206674499)) (node (node (lf 6715398561535624495238) (lf 114361021792292) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7449862215) (lf 3326231) (lf 6641584554839210524696)) (node (lf 131403519221927) (lf 1826911) (lf 3440987) (lf 7822203208151649861676))) (node (node (node (lf 1417361) (lf 8265042170506912530496) (lf 1417361) (lf 1417361)) (lf 11511056563710617518104) (lf 16040943819) (lf 864786790463569966)) (node (node (lf 10268893321) (lf 792724803948953622) (lf 10268893321) (lf 10268893321)) (lf 614467) (lf 2007273) (lf 6715299469142098378768)) (node (node (lf 97318121824421) (lf 1044931881714122790) (lf 97318121824421) (lf 97318121824421)) (lf 1744981) (lf 3408175) (lf 7084333434206809341976)) (node (lf 106114751783057) (lf 193520556802080) (lf 3342697) (lf 8265006130714777223212))))) (node (node (node (node (node (lf 155653) (lf 1144008871808434220) (lf 155653) (lf 155653)) (lf 864788446912544936) (lf 827459) (lf 3482023)) (node (node (lf 9731956875) (lf 7896161332227578953792) (lf 9731956875) (lf 9731956875)) (lf 106115288719513) (lf 7315497005) (lf 819754092724666420)) (node (node (lf 12416393367) (lf 936856484699471894) (lf 12416393367) (lf 12416393367)) (lf 1728707) (lf 1908921) (lf 8264825971336519286800)) (node (node (lf 101716705222821) (lf 1153052357631524902) (lf 101716705222821) (lf 101716705222821)) (lf 2007253) (lf 3391797) (lf 6715425574329711493144))) (node (node (node (lf 1006706695) (lf 864786791067549742) (lf 1006706695) (lf 1006706695)) (lf 11363716799950966136882) (lf 1876069) (lf 3506559)) (node (node (lf 1204243) (lf 107756703186971) (lf 1204243) (lf 1204243)) (lf 1007679) (lf 139654017630382) (lf 1144021519950659638)) (node (node (lf 319523) (lf 1107976775717404704) (lf 319523) (lf 319523)) (lf 57729259987013) (lf 1153061708850118846) (lf 9371729694952907980816)) (node (node (lf 11745452171) (lf 936857587298123844) (lf 11745452171) (lf 11745452171)) (lf 135804116066455) (lf 3547567) (lf 8265042148516679974936))) (node (node (node (lf 13355901063) (lf 819754093328646196) (lf 13355901063) (lf 13355901063)) (lf 93696104730989123407855654) (lf 15369543845) (lf 774708756306296856)) (node (node (lf 47832447000599) (lf 747672307484590088) (lf 47832447000599) (lf 47832447000599)) (lf 8523341871) (lf 2007253) (lf 1144024269602144328)) (node (node (lf 1368103) (lf 134154378182688) (lf 1368103) (lf 1368103)) (lf 7181279307) (lf 3547567) (lf 8265042144118633463824)) (node (lf 15906218149) (lf 778323) (lf 3375445) (lf 7379517376979811090472))) (node (node (node (lf 900803498022609030) (lf 7896071254737473241142) (lf 900803498022609030) (lf 900803498022609030)) (lf 35737953558581) (lf 16577781927) (lf 1144021519011135528)) (node (node (lf 14429905047) (lf 1044949471886901256) (lf 14429905047) (lf 14429905047)) (lf 1441187619047669792) (lf 16577781943) (lf 1008923970718318659)) (node (node (lf 1384489) (lf 936856485638996004) (lf 1384489) (lf 1384489)) (lf 1504262754990080014) (lf 3162407) (lf 9371702677753190219800)) (node (lf 7010555477762724118670) (lf 8523604055) (lf 3440993) (lf 810742496027377708)))) (node (node (node (node (lf 1335431) (lf 9371909854331165917228) (lf 1335431) (lf 1335431)) (lf 864788446778294416) (lf 1925349) (lf 3277175)) (node (node (lf 11745222791) (lf 9371909865326282195008) (lf 11745222791) (lf 11745222791)) (lf 12953526453) (lf 1957999) (lf 1008905279020490804)) (node (node (lf 221203) (lf 9076861016248450646038) (lf 221203) (lf 221203)) (lf 116561655931074) (lf 17181868268) (lf 756683907336044560)) (node (node (lf 128104984289417) (lf 1107986675215024184) (lf 128104984289417) (lf 128104984289417)) (lf 52232641372183) (lf 3178809) (lf 9371756720948718764056))) (node (node (node (lf 4764852231) (lf 9371810776238875213870) (lf 4764852231) (lf 4764852231)) (lf 12148170917) (lf 7047258149) (lf 783715955024183312)) (node (node (lf 1728659) (lf 130853695766555) (lf 1728659) (lf 1728659)) (lf 1564843) (lf 24696946792) (lf 954868685058244672)) (node (node (lf 1466531) (lf 135251742343200) (lf 1466531) (lf 1466531)) (lf 114912455614661) (lf 2105599) (lf 7896017190651223769104)) (node (node (lf 1351112876580225060) (lf 1153049061109858372) (lf 1351112876580225060) (lf 1351112876580225060)) (lf 1761481) (lf 3293511) (lf 1143997876692156440))) (node (node (node (lf 22541666230281) (lf 7896071253637961613364) (lf 22541666230281) (lf 22541666230281)) (lf 105015777091751) (lf 7047274567) (lf 89620398833688)) (node (node (lf 84023517546404981246148614) (lf 1044909887320227848) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 17114341567) (lf 69826975031351) (lf 123156241842252)) (node (node (lf 100617059377319) (lf 1108013059601661984) (lf 100617059377319) (lf 100617059377319)) (lf 12249124504285601153092) (lf 3293449) (lf 1008885487811264528)) (node (lf 61026049777679) (lf 680011) (lf 3359063) (lf 8265006128515753967656))) (node (node (node (lf 1171595) (lf 954863182198439990) (lf 1171595) (lf 1171595)) (lf 35737953558553) (lf 13282128667113555558440) (lf 1008900885470511148)) (node (node (lf 31338296188951) (lf 9076861008551869251592) (lf 31338296188951) (lf 31338296188951)) (lf 141300197695665) (lf 2023669) (lf 1144037461594194016)) (node (node (lf 31338833174537) (lf 1071971071530221604) (lf 31338833174537) (lf 31338833174537)) (lf 15034097808) (lf 3375405) (lf 7084324427007554584600)) (node (lf 8781505959783715618958) (lf 2089183) (lf 3539297) (lf 7822239236948668891180)))) (node (node (node (node (lf 1597579) (lf 8264952088618760306734) (lf 1597579) (lf 1597579)) (lf 12282405043) (lf 1925351) (lf 3187075)) (node (node (lf 149535729000456) (lf 1008923970718318668) (lf 149535729000456) (lf 149535729000456)) (lf 12416524441) (lf 8523735143) (lf 864791188510081078)) (node (node (lf 14899724438) (lf 1044925280483049504) (lf 14899724438) (lf 14899724438)) (lf 5839069255) (lf 2089087) (lf 7822194185559232315408)) (node (node (lf 8560118009301034123400) (lf 17181573296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12618104422856248672278) (lf 3473723) (lf 7896026202248525037592))) (node (node (node (lf 9597689991) (lf 1008901980485681198) (lf 9597689991) (lf 9597689991)) (lf 16443154597) (lf 15906709733) (lf 864780748316999696)) (node (node (lf 1482899) (lf 891820486613844036) (lf 1482899) (lf 1482899)) (lf 4362575917) (lf 16443662515) (lf 963877535526600768)) (node (node (lf 88255274414891845003001860) (lf 1107986671322202144) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 15638012103) (lf 2105537) (lf 7896026197850478526480)) (node (node (lf 1351139265865949220) (lf 1153049061244076102) (lf 1351139265865949220) (lf 1351139265865949220)) (lf 1745049) (lf 3457357) (lf 9371954879332323426328))) (node (node (node (lf 79791760605869319544422404) (lf 954862082686812212) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 100617327796375) (lf 6912794663) (lf 1008913529116033048)) (node (node (lf 10268893319) (lf 114361021562888) (lf 10268893319) (lf 10268893319)) (lf 1564847) (lf 13798700558169410289718) (lf 139646433067075)) (node (node (lf 100617059360903) (lf 792724804888477732) (lf 100617059360903) (lf 100617059360903)) (lf 12249124504285601153092) (lf 3391763) (lf 8265105194513416765456)) (node (lf 97318524510351) (lf 6510321749) (lf 3490135) (lf 9371954888128416448552))) (node (node (node (lf 1187979) (lf 9371900852629469298742) (lf 1187979) (lf 1187979)) (lf 31339638497305) (lf 16040960235) (lf 810743601377476654)) (node (node (lf 1261038684137005078) (lf 9076861011850404134926) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 140750441873584) (lf 17248985321) (lf 6346364587667236257808)) (node (node (lf 57728185999397) (lf 9076861023945032040484) (lf 57728185999397) (lf 57728185999397)) (lf 14430150867) (lf 3506477) (lf 9371720692151699734552)) (node (lf 97318524526737) (lf 1585320401457348640) (lf 3211625) (lf 864785691555921964)))) (node (node (node (node (lf 2483101701) (lf 7822239238048180518958) (lf 2483101701) (lf 2483101701)) (lf 16308953267) (lf 1925315) (lf 3383707)) (node (node (lf 97316511015049) (lf 9371954913417183887446) (lf 97316511015049) (lf 97316511015049)) (lf 499755) (lf 139654017663206) (lf 1008906383028650038)) (node (node (lf 53328528744465) (lf 828753594659684384) (lf 53328528744465) (lf 53328528744465)) (lf 1035937878814244998) (lf 14093884496544365527102) (lf 7084333429808762830864)) (node (node (lf 3154468875) (lf 936856486981173304) (lf 3154468875) (lf 3154468875)) (lf 16577650887) (lf 3440961) (lf 7822284261949826400280))) (node (node (node (lf 10134610055) (lf 8265105211006091182126) (lf 10134610055) (lf 10134610055)) (lf 65424767508519) (lf 15906676933) (lf 1008895936393117712)) (node (node (lf 1745077) (lf 130855843356782) (lf 1745077) (lf 1745077)) (lf 4362592303) (lf 1675403390463279156) (lf 1144019866924613667)) (node (node (lf 810742502202319010) (lf 114362497417248) (lf 810742502202319010) (lf 810742502202319010)) (lf 13490495625) (lf 3195139) (lf 7822284257551779889168)) (node (node (lf 15906218155) (lf 9076861061328427384936) (lf 15906218155) (lf 15906218155)) (lf 1008923978503880856) (lf 3408207) (lf 810740297004122152))) (node (node (node (lf 92919001325703) (lf 8265105214304626065460) (lf 92919001325703) (lf 92919001325703)) (lf 9076653869361651925142) (lf 16577847527) (lf 774711505823563816)) (node (node (lf 12282159251) (lf 936856483759947784) (lf 12282159251) (lf 12282159251)) (lf 11806208975238779568160) (lf 17114783975) (lf 1008922877850550356)) (node (node (lf 8486322024707362447522) (lf 1044931881579905060) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 7449665551) (lf 3424537) (lf 6715371531134182948888)) (node (lf 105015240155279) (lf 6510338135) (lf 3473755) (lf 7895990184446622285868))) (node (node (node (lf 11543904394) (lf 954868679756578880) (lf 11543904394) (lf 11543904394)) (lf 106115288719541) (lf 16040943787) (lf 95668450983982)) (node (node (lf 12416393367) (lf 828759098526203926) (lf 12416393367) (lf 12416393367)) (lf 680003) (lf 2007225) (lf 7084234350616960499728)) (node (node (lf 101716168335525) (lf 1107982276497424422) (lf 101716168335525) (lf 101716168335525)) (lf 12544308438262509879364) (lf 3440943) (lf 783709903146827800)) (node (lf 106114751766697) (lf 17248821457) (lf 3285391) (lf 9371810775139363586092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896161321232462676012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 797232803100295312) (lf 942183) (lf 3506545)) (node (node (lf 9731956871) (lf 8265096213702441074752) (lf 9731956871) (lf 9731956871)) (lf 12953526455) (lf 15906726061) (lf 98961147322420)) (node (node (lf 12416393353) (lf 936857584211116054) (lf 12416393353) (lf 12416393353)) (lf 46734412161093) (lf 1153056760913526968) (lf 9371630615761105649680)) (node (node (lf 128105521160357) (lf 114361558761528) (lf 128105521160357) (lf 128105521160357)) (lf 16443416773) (lf 3424565) (lf 7084360455804573614104))) (node (node (node (lf 1543577607) (lf 7822284274044454305838) (lf 1543577607) (lf 1543577607)) (lf 11363716799950764785700) (lf 7315726437) (lf 3539327)) (node (node (lf 10109185075051814371347) (lf 108856349032475) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 417835) (lf 7449976937) (lf 900827140743299136)) (node (node (lf 1351843) (lf 101166881374240) (lf 1351843) (lf 1351843)) (lf 40136939708425) (lf 1153061708849987774) (lf 7084360451406527102992)) (node (node (lf 15772016811) (lf 1153030369411907652) (lf 15772016811) (lf 15772016811)) (lf 15101255893) (lf 3195205) (lf 954846689524023320))) (node (node (node (lf 13356032135) (lf 8264961099116549947444) (lf 13356032135) (lf 13356032135)) (lf 93696104730989123407855638) (lf 1892455) (lf 783715955561054232)) (node (node (lf 47832446984211) (lf 96766150311944) (lf 47832446984211) (lf 47832446984211)) (lf 12953575607) (lf 2007221) (lf 116553870311491)) (node (node (lf 30239724216359) (lf 135253889826848) (lf 30239724216359) (lf 30239724216359)) (lf 5167996939) (lf 3178761) (lf 9371846788543219826704)) (node (lf 1433647) (lf 778315) (lf 3391829) (lf 8264961092519480180776))) (node (node (node (lf 900812294652502150) (lf 8265006136212335362102) (lf 900812294652502150) (lf 900812294652502150)) (lf 31339772813353) (lf 15503777959) (lf 810742501865848876)) (node (node (lf 7896026202252887867526) (lf 1071971069651173384) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1441187618913452064) (lf 140204310421687) (lf 1008923977362178134)) (node (node (lf 31338833174565) (lf 936857585150640164) (lf 31338833174565) (lf 31338833174565)) (lf 12322920488879004368910) (lf 3260711) (lf 6420241640352802766872)) (node (lf 8781505959783715651750) (lf 1040479) (lf 3473761) (lf 7896017206044386557996)))) (node (node (node (node (lf 1597575) (lf 9371954890327439704108) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 1990885) (lf 3309943)) (node (node (lf 783705509597364358) (lf 9371954901322555981888) (lf 783705509597364358) (lf 783705509597364358)) (lf 12416622761) (lf 1040495) (lf 1008913530995081268)) (node (node (lf 12819030159) (lf 747687700647411744) (lf 12819030159) (lf 12819030159)) (lf 125357748953282) (lf 2097396) (lf 7822176171160722800656)) (node (node (lf 6789194545579406164104) (lf 114362498285638) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 65426780905495) (lf 3277113) (lf 7084369463003828371480))) (node (node (node (lf 2617434119) (lf 9371846805035894243374) (lf 2617434119) (lf 2617434119)) (lf 16443154611) (lf 7315693637) (lf 783705504496336912)) (node (node (lf 12013723795) (lf 17181311003) (lf 12013723795) (lf 12013723795)) (lf 1466539) (lf 7986913395) (lf 954868679756505152)) (node (node (lf 1351717) (lf 17181311008) (lf 1351717) (lf 1351717)) (lf 13490512069) (lf 17249067201) (lf 8264952072126085890064)) (node (node (lf 11068532865973856059428) (lf 9076861041537218084932) (lf 11068532865973856059428) (lf 11068532865973856059428)) (lf 1761433) (lf 3342663) (lf 9371900836136794882072))) (node (node (node (lf 40133852274697) (lf 8265006135112823734324) (lf 40133852274697) (lf 40133852274697)) (lf 101717107859607) (lf 7047274535) (lf 83567984533528)) (node (node (lf 10256777044238889312262) (lf 1107960283042938888) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12819292335) (lf 13798732086116386390102) (lf 123151745384515)) (node (node (lf 96218610196615) (lf 1108015258624950304) (lf 96218610196615) (lf 96218610196615)) (lf 1495245658989871172) (lf 3326217) (lf 1143993478645645328)) (node (lf 11142328850567594852390) (lf 104576584825608356753915930) (lf 3408215) (lf 9371810772940340330536))) (node (node (node (lf 1400971) (lf 963870381587398710) (lf 1400971) (lf 1400971)) (lf 31339772715033) (lf 15638257833) (lf 1008913530458210348)) (node (node (lf 31337759301641) (lf 1153052355618258952) (lf 31337759301641) (lf 31337759301641)) (lf 106115624272048) (lf 2105591) (lf 1144037459110920259)) (node (node (lf 57728185999399) (lf 1098992669294493732) (lf 57728185999399) (lf 57728185999399)) (lf 123159329702032) (lf 3391789) (lf 774702703892070424)) (node (lf 8781505959233624260750) (lf 1843297) (lf 3162467) (lf 7896026213243641315372)))) (node (node (node (node (lf 1335443) (lf 9371756733043346669614) (lf 1335443) (lf 1335443)) (lf 12148170899) (lf 1990887) (lf 3219847)) (node (node (lf 9731956873) (lf 1144031961552699468) (lf 9731956873) (lf 9731956873)) (lf 7084382990303170461848) (lf 8523735087) (lf 878307492667850806)) (node (node (lf 14899724430) (lf 1071946878649925664) (lf 14899724430) (lf 14899724430)) (lf 98531217821732469624815622) (lf 14093884496544902529118) (lf 7895981161854204739600)) (node (node (lf 8560118009301034107016) (lf 1071984266475061352) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 103367511432038389123694614) (lf 3350935) (lf 8264961083723387158552))) (node (node (node (lf 10134560903) (lf 1144009971320061998) (lf 10134560903) (lf 10134560903)) (lf 1098979476296319140) (lf 15638241477) (lf 878307490117713936)) (node (node (lf 1745043) (lf 114362363183131) (lf 1745043) (lf 1745043)) (lf 4094074925) (lf 16577880243) (lf 1008911880586788928)) (node (node (lf 99517413531813) (lf 891820483057057824) (lf 99517413531813) (lf 99517413531813)) (lf 13490512009) (lf 17248821441) (lf 8264961079325340647440)) (node (node (lf 97318390292645) (lf 9076861042636729712710) (lf 97318390292645) (lf 97318390292645)) (lf 1843401) (lf 3490125) (lf 7895981175048344272936))) (node (node (node (lf 79791760605869320014209030) (lf 963869282075770932) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 135801968320663) (lf 16040927463) (lf 1144003925751349272)) (node (node (lf 12282175639) (lf 1071953477465128968) (lf 12282175639) (lf 12282175639)) (lf 17114325167) (lf 13798732086115580952630) (lf 139651063988300)) (node (node (lf 127005875364007) (lf 936839992964333604) (lf 127005875364007) (lf 127005875364007)) (lf 1495254456089550916) (lf 3162391) (lf 9371909838938003128336)) (node (lf 105015240155303) (lf 6510321741) (lf 3359067) (lf 6641611587432091074604))) (node (node (node (lf 11611021451) (lf 9371909859828724056118) (lf 11611021451) (lf 11611021451)) (lf 35737953443865) (lf 15906726091) (lf 819750800632234030)) (node (node (lf 10330428900450345598984) (lf 114359275880470) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 565315) (lf 2105589) (lf 6420151563962208682000)) (node (node (lf 57727112224777) (lf 1153052357497307172) (lf 57727112224777) (lf 57727112224777)) (lf 16309215443) (lf 3522861) (lf 6641611576436974796824)) (node (lf 106114751783081) (lf 1585320401457348640) (lf 3260777) (lf 7822284272944942678060)))) (node (node (node (node (lf 4630585349) (lf 7896026214343152943150) (lf 4630585349) (lf 4630585349)) (lf 8929043885775664726162) (lf 1925283) (lf 3408255)) (node (node (lf 114910844559503) (lf 882780298318929928) (lf 114910844559503) (lf 114910844559503)) (lf 516147) (lf 1144045712696983726) (lf 1008906378532118582)) (node (node (lf 53330676293657) (lf 114360349671456) (lf 53330676293657) (lf 53330676293657)) (lf 8486466154191170060422) (lf 115457101795695841518534718) (lf 7822203192758487072784)) (node (node (lf 11745468587) (lf 936857586492817464) (lf 11745468587) (lf 11745468587)) (lf 14430036119) (lf 3473729) (lf 7896071238244798824472))) (node (node (node (lf 11208351879) (lf 9371909855430677545006) (lf 11208351879) (lf 11208351879)) (lf 65424767508503) (lf 15906676901) (lf 1008885487811190800)) (node (node (lf 116560313385106) (lf 1108015258624950299) (lf 116560313385106) (lf 116560313385106)) (lf 8523358271) (lf 2007283) (lf 1144019869408149568)) (node (node (lf 1026915284316102818) (lf 1107994367903711264) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 14027399305) (lf 3219847) (lf 7896071233846752313360)) (node (node (lf 11879686309) (lf 9076870070726705397868) (lf 11879686309) (lf 11879686309)) (lf 778333) (lf 3457359) (lf 8264952085320225423400))) (node (node (node (lf 92919001391241) (lf 9371909858729212428340) (lf 92919001391241) (lf 92919001391241)) (lf 9076626847213796245654) (lf 16040911047) (lf 783718705078321192)) (node (node (lf 14429642899) (lf 1153029265873731592) (lf 14429642899) (lf 14429642899)) (lf 1441187619047702584) (lf 17114783959) (lf 1144030864524427348)) (node (node (lf 8486285992611741450374) (lf 140749300858916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1504262754990112838) (lf 3490073) (lf 7084306412609045069848)) (node (lf 131403519221903) (lf 794719) (lf 3318163) (lf 8264925065921484406828))) (node (node (node (lf 1171471) (lf 963875879145537600) (lf 1171471) (lf 1171471)) (lf 101717107974313) (lf 1941613) (lf 1008901984982138926)) (node (node (lf 1253527) (lf 1062946279149895702) (lf 1253527) (lf 1253527)) (lf 1614019) (lf 2105577) (lf 684626313297985552)) (node (node (lf 101716705222823) (lf 8781478932684030279718) (lf 101716705222823) (lf 101716705222823)) (lf 1531274456545771588) (lf 3457327) (lf 7895990173451506008088)) (node (lf 97318390276241) (lf 140752589668560) (lf 3375473) (lf 954857684640301100))))) (node (node (node (node (node (lf 1138823) (lf 9371900847131911159852) (lf 1138823) (lf 1138823)) (lf 864788446912544912) (lf 106994141370981130044981282) (lf 3539313)) (node (node (lf 11745239183) (lf 9371900858127027437632) (lf 11745239183) (lf 11745239183)) (lf 12416639145) (lf 15906676909) (lf 954862087988478004)) (node (node (lf 1253513) (lf 1044949472826425366) (lf 1253513) (lf 1253513)) (lf 97926681079912863791333380) (lf 1040507) (lf 6641584550441164013584)) (node (node (lf 101716705222793) (lf 1044936280431722552) (lf 101716705222793) (lf 101716705222793)) (lf 1761367) (lf 3424567) (lf 810731500911099928))) (node (node (node (lf 2617319431) (lf 7896071250339426730030) (lf 2617319431) (lf 2617319431)) (lf 11363716799950966136868) (lf 7852597349) (lf 734170311808974864)) (node (node (lf 1237139) (lf 13958905883) (lf 1237139) (lf 1237139)) (lf 94905178124558540946620442) (lf 24696963180) (lf 105564055633984)) (node (node (lf 1368227) (lf 13960085536) (lf 1368227) (lf 1368227)) (lf 57729259986953) (lf 1153061708313116862) (lf 810727102864588816)) (node (node (lf 8633859947400709554314) (lf 1044949475913433156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1761493) (lf 3162439) (lf 963853888912982040))) (node (node (node (lf 1122313) (lf 9371765743541136310324) (lf 1122313) (lf 1122313)) (lf 101717107957927) (lf 7449944167) (lf 864774695835664408)) (node (node (lf 10256632912558071889926) (lf 828737101985218568) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12953575599) (lf 16443547829) (lf 116561319460940)) (node (node (lf 88859811084653856798556166) (lf 17181573152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 614411) (lf 3211529) (lf 954842291477512208)) (node (lf 25841409253391) (lf 1007711) (lf 3424597) (lf 9371765736944066543656))) (node (node (node (lf 900812294652559497) (lf 9371810780636921724982) (lf 900812294652559497) (lf 900812294652559497)) (lf 31339772813337) (lf 9076870068535266164902) (lf 864785697394393132)) (node (node (lf 1253401) (lf 140751448113160) (lf 1253401) (lf 1253401)) (lf 106115691389105) (lf 140204310323383) (lf 1144031961552699459)) (node (node (lf 22542605918217) (lf 1044949473765949476) (lf 22542605918217) (lf 22542605918217)) (lf 123159329702032) (lf 3309863) (lf 6641602569237720039448)) (node (lf 8781442908838841073806) (lf 1843423) (lf 3490145) (lf 8264952087519248678956)))) (node (node (node (node (lf 1204363) (lf 7084360467899201519662) (lf 1204363) (lf 1204363)) (lf 3691421747) (lf 1876163) (lf 3342711)) (node (node (lf 1187857) (lf 9371954905720602493000) (lf 1187857) (lf 1187857)) (lf 12953526441) (lf 8523735087) (lf 1144013272338382900)) (node (node (lf 12751913102) (lf 828752495148040224) (lf 12751913102) (lf 12751913102)) (lf 1026937276696404162) (lf 2097388) (lf 7895963147455695224848)) (node (node (lf 8560118009301034123428) (lf 127557308907624) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12618104422856248672326) (lf 3359035) (lf 7379517368183718068248))) (node (node (node (lf 4764917767) (lf 954858784151928878) (lf 4764917767) (lf 4764917767)) (lf 12416622757) (lf 7852564549) (lf 810737552788455440)) (node (node (lf 14161207443) (lf 17181311099) (lf 14161207443) (lf 14161207443)) (lf 12752142506) (lf 7986896979) (lf 954870336271843392)) (node (node (lf 29140078370853) (lf 114361557778464) (lf 29140078370853) (lf 29140078370853)) (lf 14027399367) (lf 17249067201) (lf 9371756716550672252944)) (node (node (lf 1351139264859291684) (lf 1044949476047650886) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 1843413) (lf 3391821) (lf 8265105198911463276568))) (node (node (node (lf 79790579942186610048679940) (lf 9371810779537410097204) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 135802102669479) (lf 7986798663) (lf 1008895936929988632)) (node (node (lf 10256777044238822162438) (lf 792723703497785352) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1564855) (lf 13798732086116386390070) (lf 123158389325900)) (node (node (lf 127005338443943) (lf 1108016358136594464) (lf 127005338443943) (lf 127005338443943)) (lf 1495254455082893380) (lf 3391755) (lf 7896161305839299887120)) (node (lf 11142328850567594852366) (lf 1827027) (lf 3424599) (lf 7896107275837910876200))) (node (node (node (lf 1663115) (lf 1008906378532192310) (lf 1663115) (lf 1663115)) (lf 35737953542185) (lf 15638012073) (lf 1144008874291871788)) (node (node (lf 31338296188937) (lf 1107963581577822222) (lf 31338296188937) (lf 31338296188937)) (lf 140750441922744) (lf 2023657) (lf 1144037463741677664)) (node (node (lf 57727112241161) (lf 1107999868549251108) (lf 57727112241161) (lf 57727112241161)) (lf 123159329702032) (lf 3440941) (lf 7895981166252251250712)) (node (lf 97318524526761) (lf 193520556818524) (lf 3260771) (lf 8264961094718503436332)))) (node (node (node (node (lf 1597587) (lf 7084369475098456277038) (lf 1597587) (lf 1597587)) (lf 16308936883) (lf 1892515) (lf 3416479)) (node (node (lf 11879456911) (lf 1144037459110920268) (lf 11879456911) (lf 11879456911)) (lf 516157) (lf 140203773485231) (lf 100060658950198)) (node (node (lf 122058542596238) (lf 1107975676205760544) (lf 122058542596238) (lf 122058542596238)) (lf 1035945575462789314) (lf 14093884496544902529086) (lf 9371720687753653223440)) (node (node (lf 1400875) (lf 1071986465498316908) (lf 1400875) (lf 1400875)) (lf 14430134423) (lf 3375425) (lf 9371765728147973521432))) (node (node (node (lf 11208302727) (lf 7896161322331974303790) (lf 11208302727) (lf 11208302727)) (lf 1499191) (lf 15638241445) (lf 79169938022416)) (node (node (lf 1482905) (lf 114362497417243) (lf 1482905) (lf 1482905)) (lf 1564735) (lf 1108019665060905138) (lf 1008911876090257472)) (node (node (lf 125906229469349) (lf 114362363183136) (lf 125906229469349) (lf 125906229469349)) (lf 14027399365) (lf 3162371) (lf 9371765723749927010320)) (node (node (lf 11879686315) (lf 1108015264664830060) (lf 11879686315) (lf 11879686315)) (lf 1843353) (lf 3539277) (lf 6715425583125804515368))) (node (node (node (lf 79791760605869320014209028) (lf 1008905279020564532) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 7010591510958326464662) (lf 15638257863) (lf 1143997876692082712)) (node (node (lf 14429659287) (lf 8781478916191355863048) (lf 14429659287) (lf 14429659287)) (lf 2089151) (lf 16577880279) (lf 963886874261880899)) (node (node (lf 127005875298439) (lf 828759099465728036) (lf 127005875298439) (lf 127005875298439)) (lf 7449698375) (lf 3277079) (lf 9371954874934276915216)) (node (lf 97318524477583) (lf 6241820749) (lf 3391835) (lf 6715398563727063498796))) (node (node (node (lf 1417355) (lf 9371954895824997842998) (lf 1417355) (lf 1417355)) (lf 11511025036863824265240) (lf 15906726059) (lf 864786796906020910)) (node (node (lf 1261038684137005064) (lf 936838892513165334) (lf 1261038684137005064) (lf 1261038684137005064)) (lf 581699) (lf 17248985273) (lf 6641512492847125954576)) (node (node (lf 57728185999369) (lf 828759099599945766) (lf 57728185999369) (lf 57728185999369)) (lf 8929188018558074372242) (lf 3359023) (lf 6715398552731947221016)) (node (lf 97318524493969) (lf 193520556818464) (lf 3309929) (lf 7896071249239915102252)))) (node (node (node (node (lf 4630814725) (lf 8264961095818015064110) (lf 4630814725) (lf 4630814725)) (lf 1482805) (lf 1990819) (lf 3441023)) (node (node (lf 14027202705) (lf 11811422235) (lf 14027202705) (lf 14027202705)) (lf 516139) (lf 131407344877742) (lf 1008913531129298998)) (node (node (lf 53330676293649) (lf 1044926379994693664) (lf 53330676293649) (lf 53330676293649)) (lf 1035945575395639430) (lf 141304358953183) (lf 7895990169053459496976)) (node (node (lf 11611234443) (lf 1044949475108126776) (lf 11611234443) (lf 11611234443)) (lf 16577650839) (lf 3506497) (lf 8265006119719660945432))) (node (node (node (lf 13355835527) (lf 9371954891426951331886) (lf 13355835527) (lf 13355835527)) (lf 65424633258023) (lf 16443547845) (lf 1008913528579162128)) (node (node (lf 1237015) (lf 1108015258960576620) (lf 1237015) (lf 1237015)) (lf 4228309039) (lf 16443662517) (lf 1144021520621748288)) (node (node (lf 1026919682362613922) (lf 127557308317728) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 8560226109437932765320) (lf 3449251) (lf 8265006115321614434320)) (node (node (lf 130304007577765) (lf 9076897092324469669996) (lf 130304007577765) (lf 130304007577765)) (lf 761939) (lf 3490127) (lf 9371756729744811786280))) (node (node (node (lf 110512261177481) (lf 9371954894725486215220) (lf 110512261177481) (lf 110512261177481)) (lf 9076653869361651826838) (lf 16040911015) (lf 92369916100648)) (node (node (lf 12282159239) (lf 936857583271591944) (lf 12282159239) (lf 12282159239)) (lf 11806208975238779568160) (lf 17114783927) (lf 1144030862041055299)) (node (node (lf 8486322021408760414342) (lf 936849888569131044) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1504253957554880526) (lf 3178789) (lf 7895963151853741735960)) (node (lf 131403384971407) (lf 8523620447) (lf 3375457) (lf 9371729710346070769708))) (node (node (node (lf 3154255887) (lf 1008911876090331200) (lf 3154255887) (lf 3154255887)) (lf 12416639157) (lf 7315742797) (lf 1008901980485607470)) (node (node (lf 101715094462601) (lf 1071953478404653078) (lf 101715094462601) (lf 101715094462601)) (lf 1630403) (lf 17248886969) (lf 7822104113566684741648)) (node (node (lf 97318121824393) (lf 936857585284857894) (lf 97318121824393) (lf 97318121824393)) (lf 1531287651155091538) (lf 3506479) (lf 8264925054926368129048)) (node (lf 106114751766673) (lf 843877) (lf 3408241) (lf 963864884029259820))))))
set_option maxRecDepth 524288 in
private def p17190 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25bc530842709d625b250dc5f90c1e286a553c54d0ab2032a53fc00114fe014a18fc46105fe0c7a4fdc021004e27ec4aa4a59804e29640938954863f011418f4a59804e00944aa88f7049a27ca523c06f07a125c64b684f512e116ee2f083ee8a9f109c530406986c201a42dd86170a9d13462248a74820b162c19382f706f20e0452c8963003a0c24268805280cb0414032433380860cca4efc9df11ed0e8e17f804307460c72228c16b004e1144523431b85fe011418d4aa5847628dc02a4aa3820e019219cc43506712a360188a8c86730e0419c458f8c36163c1534a3d94b228f44b14aa188f6127a54fc2d3021d290e0768a42953b0b240874a4382d6014c5218a9b847225fa54cc10700c52a5e09389f2948f015425684d3148e15a254ac2fd061d2a364bf8055046e2a344b74a938816127a548c6130aa9100e11c8148861b0bf418643ff880610041ff838d14e608f4520c5ab1482134a52cc381070629644b14a8f83a60aba02ac12300a90cce22b82ff066629a250ec1d714392a361cf80e48373074c0dc8071034d2966217896c948f16543074a418bba183250ac12702bd015e0358097011901562288a4680030154000805692cf11cc24f45a581f6285219cc2fd067113560d282ae89a329042d2440589aa1014268458b8b16259a52bc96b06b623c24bfc12308a605222c5c4fd12e10ce619c830e8a4303bc488433b83b2287213bc1d902b904260478a5912220424190833b11a200dc4aa8959146a257c0b6803712aa00d447b8009047203ac5338563020e0e0430980bd0b16087c13b433b81220c9c478803f12c9042652c808f004214844688039006e00cc4aa897f11e2295c0b1816d12be042419d806694af295c30985f108d528d6084818700cd14864888969012223c44ac803b094a25ac4b881dd0a4228d2543c2d707d6044a52bc12314ad29be2fb846a94b300844b18a5911a200741948911012223c401e803f007625544bf896511ee05bc54380e914dd2a2e0db82ae94c7048c075823902da031c531814894b300844b1803912ca00dc4bf8955006623c452c816d15132a044af4a5982462964543c32308d51096003842512d22a160e0807a87331094235439787320e5c1e84a83947217c2540c50112e129fe48880a7003a258c17e809111e201ac00c812b025204341574a7d808a27fa53dc95f01d624422f6c2fd0bd9032e01280cb0006014a53cc0e9122129de1208a6694eb0c84196846b0852258a539c44f071a0c52538ca61005229be2fb805314db17742a5425f88c200e418e425d84ba0aa412f4a678246299a535c1c5094129a61ce831c94cf1134016814894cb0bfc18b4a638aca17ec2ab49f3808a27ca50fc4df143d24c65318a65122605c44984a6582ea05dc4874a639196231c0b988c08277049409d45a384e60994137878c8ae3180c2b845758b4615d2530c44b08d5297e0cc81ce94bb0f9c08a4a5b859a095a52cc5f10c26295e2b1807f028d2946131879e93a3073c28389d08adb29442b6497f889611344bf4a55814e02f2529c06b00f5294630b861c815f02bc1e84a4f88c60582526c06b0119292e16482ec9493091430ac61f0b0f18442c346098c2a1822523c23b0291291610982ae9487128c2a245218a421282520c6150a8d28fe25185f08b8f18442e34a3d85fa0cec1874a3b85760b72183c2f5060d28e630985a6826304840984a3784ee158c309858a946b044c519c2d705a61282518c341145f0f541a6452787d60b5c29349d7859e275a516c11f14570fd417083558bce17a42cf434f869e0f041aa4a2987a60fba29ec4c30a2112c6286850f096210e4210453b800a14f429d447988f20d22513c3f50a3628964e685de9447178c2adc6110ab52886215813093f307844fc846505fe038c18f4a1f85a2148a50ec12708b206040ae4a1b89a610042354a198426096250bc6130be1285605380e494270acc4e4458d8bf61632506c2ff1419284617e81250031283e221830c8ac318542b0475984c61d62506c39d065e0c62505c33108ae2812504c0a9055d07560ea81d1055d281e17f8318940b0bfc18d49ff85fe27fa501c43d091127561ef8507091a0d8c28d85bd93aa16f2500c473093527fe232831a8b7316e430d85de816b02d400c49fd85fe0c7a4fdc465063d27e6093846502c110b6214842d095527de30d85b893eb18542d249f388ca057a2e5c61b0b9515062a085bc8ba7185c2b645cf8bd2174a29fc53f0b9d16262e985e90b1127c623585a50c2a17ca467c04b119d17f62fe84a693df105420c849a8c331024205849a8bfb186430d85fc93db129c300c5410c0127ae28383e5091a14524f4c2ad03d9279e094812b055d2726283848d1391276615c89d8815f02bc08945838c2e160a4f2c30106060f424f1c37106fd27861b8839293bf010c18d49dd8426276e0ce82ae93b3083c12249d781aa044a0c4c189041117b621f830e8947184c2b144a18942104c25145a18c4a0b742a1c5430b4116062a185808a7314e42f6840693a3274428d49d58c0618824e9c1cf13a318842bec6030af915de30d8576939f029c00c49cd8c3618624e5c3c106c1272615e83e50a36271e17089c58c32186c2cb42e587ba0fd2171c2e5052e0b8a1fcc49109510fde1fc83bd07ed270e13582b905c5) (ReplayFast.packedGroup 6 0x17a42df44078bd216d2201c5e90ab910062ca854c87ff17742d543cd8c0616ca1d1c6030aa10e6e30885848623185c188430b8c2e0c2a052c61701490e6630b85ae8633186c18c43778bf6182a002c61300090d262f78406863f17641e6431d8bb60f3218cc5d507990c462eb83cc854f164c153430b8b220a9a052c5530149001629b8004860700c44bf4301860211e212fc0431419069e09481a682bb049c0ae415b824e056a10ec301069105060928140827f049409f413d824a04f20acc12702b106e617e830a82bf0bf4188410982560872082c30306ed040609481b8813700f450e406585fa283a015c2ad05560962000c00102be2594084802b11e2019404d895880cb00040328035020a0404030410582be25940848031020a2552080c001020201920c3c0d10031057e0af82ff0002019401a839d0631057e19a800080cb061c0008065006e23dc017815f12c9061e0008065006e04240afc465066a2812032c8f712aa057c01689590002042419a8039030e01920afc8f712aa00b40af83210212000412f825d14f6041c4aa895f0472162c0b68001005a042401c84690eb6063c18e88f101362a6218ec001005a042401c831d049a25aa18ec2390b160004016810902da1d6c01c81cb0eee07dc54c415f82be23da126c45d1409057e000810904be25bc19a824d0072162c18e815f02c62a8a0afc44902be29da18ec00102120cd401c89ff12a9097e19a82ff0736097a0a4c44b0292285c5304317859a2772187c5950ad10c260b6831e8293048c17b85630b4e052418a8237070e039213bc2d3022904264b2858b02120c841918963018f0bf40634255848e0aba084c10912aa2a241268001020e162c225816d08d617c43098563063e23dc01a80a7151904260008037020e25640bf806101360422126c0010b16108c2148a3c82c30f7c513415f947e11aa084c8f1024e295c1ad815d08be25aa082c00102fe2562000c58b11a200040bb8a888007049c0af815d048e0752000c8d10b1600041908329064e258c4b282fd00060084013802512aa23dc2328a68800723442c580010652258c17e832712ca0c844ac800307020c3c2088409087610fc4b4896d062e0e1c1cd839d12de23dc224824d095a134c30585fb0aca299c4aa84a502fa011413b896a800723442c580010652258c17e832712ca0c841c0830f0812277c468858b00020ca44b182fd07020c84187843f12da1024193896512be000c1c3839b12de08f4228831b12a9000e468895f01da162c000832912c60bf41c08321061e10ec2048423064e259418e804502122554226831f0ac6184c4888545009e000c53140cb8bc2015630b85c480032564468858b000201541c3839b073a25bc47b816112be093408285950a9a1564065424d846e09044aa817d152d032e53c80ca82c308f407681050b2a2a9a082c44914350156000895911a20154082802714b205f44aa410580aa00042c5816111ee09544b784490086162c2d28237049a2554091810502910956000816111ee010c02a82510b49093e17a8308820b15a42ca85f908d6109c082416191a2093c53c8160849f01542c5854b0bba159c127895514ee13c44b7424f8a9a16542fc805500020bfc4ac858b024e0114232817d063a27cc127839880ab000417f88d113f6257c02a88d10a42058600082ff11a2014c00e8963065a031e1c0830a80ab000417f895911a2162c2a680550b2a00840138025004617e44aa88f711e211940eb831d02c20e6202ac00105fe25642c5854d0a9616542ee85f90ace095402180c712de112402a8a7512aa119418e40c78b1611841d18a75088e11344b580c712a90e7e091814884ab152c2ee85670a9a16542fc800105fe162c47b831f12aa01142328255063a0e66268896e863f048c226840284ab0c7c00041b988ee06e2000c96515020002082c4fb12d9031e0ec8160800304144aa895f11a200a4000854b04aa17744b7856700a900064af88d10a42257c0828955018e23dc4688555084a000212ac1230b16112c2a6854b0b2a17742fc8567028e07141cc8969092225ac22d8966818f234401480ed148608e454d80030aca17ec2ab80c6820b257c46880290b16112c17b8255070e0c542d585a70bba184c2fb8545020a25bc53083ff09d504162c5844b05ee23440148255070e0c542d485fb0aae169c3098545024e04144af839f08c623dc07680cb000208dc212815e84ab04144af88d112b21f3c47b80410a9e25bc52781270b16112c2fc860f14ae29840ae81590802117c11b8255099d1f3e082895f11a203b44b8896f071a1f3c1dc875e92e3049c08288d112b2118c4b885950a9a00042128a5702b925c623181270b16112c2fc8a5702ba00f4478835b12d60e644b3896889d723dc0208970820b162c234819112be2344082804109d6293e2ca854d12e314842aac02914fd153e52b816089d7162c2fc854f12e10956246896a82c301040938255149d04162c584690322257c468802905ee23dc07684eb0002014c001801d12c604140b0896f14e62a0c554416191a203b4093802912b2118c2aa842502c2295e0eb81d914ad109604789590b16001c2128a850211155611b8aa90be2184c2aa80c695530bf42c58a6108460c42275c8d111ee162c01482f70a9a16542d685f914e6)) (q (ReplayFast.packedGroup 6 0xc0b182eb009f00f40be40238602013c08388eb11e6008c0ae89ad003a091c0288a6d0bee02740e3854f1375071e28181c6813b071c04e8981089a140c4dd41c7809e041c47588f3004605744d6801d048e01442a284a3013a26040e3823704ba0e7c181825e838f071c0e481db022a029c027810711d623cc011815d135a007412380510a8a128c04e898100060fac1f480e5008626d42298a6b028d076e07e81c883af279c28c41c9821e071e5198002819b03f4087404f91e6041c47585a90006041c475815d135a0ca44dd8455064a26d41908a65070e0ccc485809d130223cc011804f0a8a2a444a680e9019a08e40ed404f82ba26b408388eb064a26d419489bb0666242c00e88f30046013a0aec09d1302041c47588f3004622f445f830106720e044dd815d12e6006c0e381d700a20c840dc41c78856006c22680230a8e15142b084a3024204cc0f0839f041e0ad40e381c9061b163c2b581b082bb0e040ae4301813a0bae4c0810711d6059c0b5816f12e626840c289ba84f326fc1c2815c84bf11344da83331375091e47981d7820e16a4475409d813a26620e5c3e90229062e259810883131104119813e830317341c7415d8886057a064c06f0601027604e80c8819f11ec0d3409d8006076422f8a930006076422f816302b6041c47580cf137605dc0ba89a112e6092c123809c819f058c08388eb000606244d0817112e604f409f81b504260abc16884a08193000c0ec845f11e603244dd833b03020114020815b136a03bc06785490b1a076c11b890b020e23ac076827905b2082404f89b681df041c4758321064a062c23840c98006117c479810711d603240678321064e0c6c4da40cf820e23ac01180cf12e6006c17540cf8006076422f810711d605e40de815d027a162c02084431342242c4d680ed003a014a064c00303b2117c064897302f2056c250849f05a2102c23d8a45027d0326001845f085603244da804513fa0eac50240c994da17dc08388eb064e2982032c0651359013e2ca804e800705fc4dd810711d6000c19083290b25000e4cc810711d6000c01188f3004e260401080a383ae015a001c0c902fe26ec051897308560c344de84470006041c475805314da29ba064c9b701de26d408388eb129a03a412f890a8147072c4798401020e23ac07789b505fe04940e588f3007e01ac00c80a7121600941868003065601442a28a910946028c0bf89bb011a0d640e283870192078406780ed130208dc4d0817b152d0d6601f810711d602344fe81c508ca0d62195c2ff024a00fc03580190152023c04682d3151e26620e5c999020e23ac011830d0006072c175c5a900a1072e08388eb004605fc4dd89bd0a8a29b425185f705d626040e581e0861b03bc4da810711d600744d6801b12e6110c4db832b0619100604c89b686b307844c040ef937a03bc2c842eb937a05fc4dd8447000606f40bc813d084611aa077c10711d626dc2d589bd02fe26ec223810711d600a44a680ef062a0d641ab89b7000622f445f82eb080226b421489f1049d100619b851a849f10a412742eb937a041c475802902fe26ec223894d01de0d641ab831502fe26ec4df8427136e22f445f82eb0be627d412789ad066e031a175c17f137626fc21389bd088e000c23540ef936e01ac08388eb0052000c2d684010b5e014402980ef01d2046408d89991342242c01d80a713820fec17586b50d7200622d7c10711d616ae00d801d12e6115e4d68443066e0c32183c18306622682127c24f060e0f5c1b88351079a0c720c2c185086e08bc09f44358426096a198c10711d60b9e077894c8287050c4d0890b04ba08e43e1418b886a26b2001c0031379026e08388eb01da08bc4d04003820e23ac04d89b5031626ec0b78177130226844cc804508ca000a0c5c10711d60b9c4b98167130201140c542e788ae058c21b89b7066211c20edc9a1031313fc4e0409b82c6041c47589b706b623cc04d89bb02de05dc0ba8981134226644b9803d03ae05640ae82470496102404ec13d036a0aba04dc163020e23ac4cc809d013626040b3816b12e6268421b813f027a06d411482af03b60b9c0c445a9812225322d3c10711d61656074894c8b230d6c479458b837a04f409d8409081608a400181d5000e056c0d3824b055d15a627c89be863f171c18f418b941626da083c107133103fe01a80ff00c105fe27e89c0820f041c4da8039066a162c54c41078b16041c0bf89810ad22a640338a35006a062c4d0825d121626ec2c883230b27031c4d6459184721e3c075894c82ff00dc0bf80608b1702844db4585859e0aba2b4c33d136d0e0e1c180bc8acb077402b41e1889a05bc0a3417d83c205f22b1c2af0abb06ec2aac4770aa915661f983110bc1155e0d284208aab01b40d3455385920bc2184c2d1055d092612480e4805b00b4184455185ae0fac08a454f885211aa2a6c5f308d5152e213846a8a2f145c4ab453782fe00dc28a45218512097228ec3e70221146e1c285ec822f0fac08b451980e6006228bc95b02da254a28ac1d902fb117c0ae400382fa000a278c32714e113ae17b8a72806300c454d412182422882099c1210265134613189d8862b0bdc18a41478246051a267c5070a2d11e6283851c88c7141c28c44618a0e1452228c5070a3511262f485e6884b) (ReplayFast.packedGroup 6 0x7940f4806b02f1045e16b81168283070c0a0442387c20dc421183908a3702a40c544f1806a029c07c80e4896713ec280850c894703e4030431d837e0c7224fc5710b3911c629982f088d712f42864465897a12da22ec2df06aa0b9222bca6d0bee153a229c02906291136209848881c303740708018846708cc0f54443834607a2220c3d504f110de025809287f7066403f83fa81c70b3c1f480e3022510c61ed83df111510ae16780d5021d109e1f480d70221108e1af85410ba110061f480d702250fee161849513a10e7e05c887a83670b3c06f810e835f06cc14d81ae8727269c4718325135d053614981f702990e2e276825c82930f540a441eb888205020a6c14d0319079e0f582ab03cd0e161b8831886b3120c12643478c3e118a19dc495039d0ce624a89d308f10cce14883318a660bba165c2cb0a5a0bba195c2c703f20bb218ec43d027901960e7806506c10c6e29a850e860f131411a430385160bba062c28f01890c0626f852485e70d441e283ee85d72734173c2c103110a0e2bb81ce844f06cc141822681fb14cc07e42a5833206c212fc2b304be166416e829f053a06c41118283873615ba12fc5d30b06097a13cc34106a1097e0d882a50445093e298810c849b0af4123c48d048b0f940a3424385ba165c4e68188846f054c52d422f857a118a0c4c3e5031108ae0a4862280af015c1c942018a66060a0f0c9cd031101d603a801883b7054412b41c98b1209120e3c48d028d066e22f815a83131234228418585220bb20c1c1c10a1d05fe09a823482fb0514121417b86820d820bcc03d003105762478146829311241f741478bfa11420a1c2c5050a0bb209fc2c5050a0bba076c2d301d904c61f283410241048e24a8450824311442de8360821b131428641078986143207ec1f9058e0bc2077c4cb08c503b60438a5c818b0804179409d810e07a204dc45902b501962c085c080af173c3114053843a0f42027c2c504f60bb2021c14b03c5009e0218a06804b0b1414182ee8047029c07e8382800705fc001401b8076273a001c0230006041c475801b004200940138029121626044fc89b48037006c03289b4806302a4084401b9376041c475844b064e00c400e89ad00a626ec225810711d60c9c018801d135a026c18a801b12e617c42fb84a300ae013a04dc10711d626ec193844b07fe17dc029c01b12e626ec04e854b04f1013e0ae89b68063006c4b9804f0062026c4c040319376041c4758327003625cc0298545018a128c027809d006203bc4d040c5803625cc48580c501da268402780ef83062662076c0230076041c027800304c215940c940c5803625cc027809b82f2266202bc387003625cc027810711d6026c062890b00ae05ec0914057803625cc0838057009e02744c08193060608dc2d240c5809e027408388eb01da030c4d0830302f6260204dc09d004600f401d89811216030c1814053813a041c47580531332015e183804e803726ec04e802300fa000c245810711d622f445f801b00ca26d4014832700ae00f44c0809b018a014a04dc42b0036151c2a285610946048409981e1056a066404d40c5804600ec2d3890a80af015c011406580ca008a04dc44d004e078404d839e809f008c0278065807e015e03280571331026e10782bf02190196001802303ba2662027c0ef020e23ac032897300360274027855f026206a404d808f00060314011404f8136023c4da80030046013c4c08453020e23ac013809d0946051c0e289b709420b5c1f5852507f60daa04dc9b501de000c011804f1302114c04d810711d601944b9801b004e027403e848b117a22fc02885470a8a1584251813102660c0c0a382b5041e0afc0cc810d861615e40e740ef80ca25cc21589bb086215a2062c99903ba081204dc0230006041c4758321018a26d4193809b1375031601f824c8137000c22a80ee80cb000c08388eb00ca026c190824d136a0c9c4dd8455086e11c204dc0650006026c4da845d049a0eac4fe409b813626ec21b800308aa019408388eb0046013c4c08027013a061409f89a1028608ac05380c50a8a0cc40a48052818b000c011804f1302114c08388eb004e02742518147038a043455082ae8137041c475809d018a05f40c4822f137e04fc213809a82fb03140a18065013a008c08388eb0312029c4df842709e2052600e89ad00d62842062c10711d60314091c2e71341031611780e70b4e242c032810711d6000c011804f1302009c04e80a7027e108c0a44065820e23ac011803b1216165403289b68137110c4d6801d09e101a62a0831c80cb000c011804f130200fc4da810711d6009c04e803b1216026c4dd832702ba159c181806500d2007419b89ac80d3041c475832708a60bdc0138123013a22f445f80530a8e15144fa8a39062a0e2c06283370a7626b41a3824e80cb000c011804f130200fc4da8453020e23ac013809d0076242c04d89bb064e05742b3814706060bdc091807d091622f403280530a8e151451c83150716031429d8347033601a2032c10711d60074032415d813a041c4758a6d00a6007422b41438006008c02789811216041c4758027013a26840a1803101da159c5368053003a26b419b89b68137000c011804f130200fc4da803b1216027421b813f043e026c28189a1006208e451b409d8046))) (q (q (ReplayFast.packedGroup 6 0x89e097822692a7023c4a6c55303f60812113c2b5044d249e15982428b43168407748c3918617fa488c08f0b5116ae0c1855282b3023c2d5414590521f2c14a81590289242e16085ce91ef0ac411148f185620acc3f341df8432077a46ac59709f72734465430b83320ad41854281892a05ea0efc287099d0656287848503f61ad435c850d087211ac210846d032a077c169819d045a0aba0cac293028202c40ca41df911a20a4247850d109a2194107808f0f3e077c4788889030613ec1d588d4848b0eac1b741fb8a1e143416481bf05e20a0411681f503f60912479c00f001202320efc1df14a1096610d82588b2b0af42ca48f18582173c26580c3149123ae16982ae91c7105c20e849a91bf02b408948d586de26122e7c3e30b9d234615889c8913f0494093818e830b0b240c247cf891a124441f45fd8186099212dc21904b5164615c82bd10ed077629381dd0aa1147e295859089cb0aec161888c88df11bc0c944e380860ab426741df84ce09c443240cf83be033a132c2c10996292407741d184320aba0cdc1d1005505e60bc884504de21920bcc26504d22132027c5fd04fe05e40cd85fd059a084c26a89e70a3e052c0278259021a131411a813709ca136427185790baa1ae450986ee8a3f05e42fe8213098a2302272c51f13ca1392027c1f5009d17f605b819b05a605e404784c506620834288847d0bfa227c14687cf0be5227e432889f111917f6262850d0a0217f2198c28b0661232e15e81888b4f125c2d348c38ba606c2460c3750a2122fe003807a917b0b4c45e436d86da24ba45ec061011600d408748a188fa091a2fec5fd041624922fec5fd10ca1e7c13687ca913f0b0412342db85720b6a3eec19703d908de06f82368f1f01040f345958b2a11422e7c4cb08f1155606f80db003107a60f4804103c507a60f481e308be2852273c8cb118605a4460419b833611ce280845984621432067c071019d0c06287845908e6149a106c4c50a5614320cdc08f0bde05e434f808f098a144410384e7016e2284492889f0aaa11540cd85cf03320c0415987c3041a16622e7c5cf0ff1139e262851108fa023c34f8179040e1f7441f8829016e0af415987c30efe16642e984e70f1e207a273c21309cd1f0e15982e08d3f14cc08645f78972278a2c9c6cb0d9e00622c2c3e3099603bc1b880c300ad0c06124888c85a30b4418044e7859e06b20edc2cf03b511561098584841b174c106830a835b08d4157812d032e06b21bac235087a175a122c555055d08fe1618577047d06ae0cc81aa841b08342fb81aa842b00cc03041c185860cea0cdc2bf058621da0b9c17312f105e61ba828d03820dd418b84c50a221214243819b016e05fc0bc86b90d3e1f0c3294179842a0aa409581ef026a06540bc845509cd07061ba828d098a0dd40cd80b702fe084c288847d0a1a14ac12285b508fa1f3c17185970b3a27343008593031220fa0cac0770382065400c47cf8f8a09ac12688768f8b09343d947c38c221e3e1358924848b20a4432888d057e123c122466d87d627921bac66d06ea08c4308466d925a14041ba44b184621442090c3e502410dd60cd84b1016e0dd42f9c08f0be518460e0851086eb0c5c2fe83750f95135e10982cd055d0dd63cf831706e912c6258819b0c2112c6047845b86d6249a22cc5250a4e0fac22d84b0828b21940a2879e83370a2c0cd41bf85920bba0cdc53314960bbc15484c5066606fc11a415982b6066c0ac845911aa26240bb899486eb09b4432421786ea135c25f82168cd70c8c46f461b8426095a30bc11300760452309ca4d021d05160a2826d12ed05c601e81b282d7184c0b8816b1219184e461816511811846047820883b7037c0ed460b88fa12aa301c2b904d60b7a2fec5fd04ea09ac3e245fd8f2a09a43b045fb87c6151a2fcc47d036112c64f284b08bef04b411a45f386d624ba091c3e5024517be16b83eb0bdd040e08181128b2b1654312417985520ab40bc45bf825616fa09cc139098e08d211fc23f0399061e06981868be308544ed44b7811612da0cac18f006e06522f7c11500d616ba2f6c3eb13ad17a603885ae8bcf02cc00c45dd818603ca0d0c1a1055d176e15685568bb30ab411a44b781120062057c113015e039210bc217096d175e09e82348bab19ac3368420880703cc201859e8b9f1fbc13587708b8b149c27685288b7f085400c44e793b6279c10b842089cb0b5427384e50aaf279c2ab82ae8b6b0aec15c881e8b67085c15745af8226045401d808c8b5b003c0724159806e05622d5c36b132516a61b589468a530fac16b85288b4f126421045958a860b7a2c9c491094d164626f85248b1b150c170458b85a607b22c4c27505c50556210857902aa09622bcc4d909c610822b4c0470125159e1a884070ae5159609a819482bb0b0c0ae41618a0e05822a3c2c3024513ae164854687f70f6c4f0424987ca0fea085c0ad0491029608580a481df0b0407740a3807a028a017c02f09d5146e1648a5c828310f40a0422d845a146a2b0c2c90801153e1ea83f4838f0f7c0e3454b80d602d2267c14b14b503be1f180ee82f308540bc423f939a114426783c9047e163a2a4c11d07ed151e0ff82f08a8b0fcc512846280870b34021453b857a0572292c3eb05ae1492199c4c50a150796164833282f3) (ReplayFast.packedGroup 6 0x5521b1c00d0af1038600680e0816b003405a41d7801a075a03ac00d00e90c3600684208033003400c42db84c60b6a17fc035014e03941d280bc85fb1244246883c84ab124432441e1806a03e403141bb825e06ba0d6c519001b095400681ad0cda0eb41ee836f061a06ec0f086e907de13ec2ef41e186de0c3433683dd07de177c1b186e10daa0bf40f086c285fb0dc417f82fd060a0c4c458863e86c70d8c311844907ba0dbc18683ee86c7232c0dd409d833a02720fac087085507861dc81ac837f171c2d841bb83ea19b435f81f5035a144c0f086b303760f8c12a800d085601f41b786af07a60fbc2ef89f707721a340df836286df0ecc0d6435787c6141c1b883d307de177c4e685cb08c611841c782a106ad07861d681ac837707d434a86b307c603bc3118449035a07d412a800d07de0f541e9839e835b06b412a800c835b06b41b781f5037506b60d689e503ea19b41f486b3037e078423e86b883c307d4288853d0972173c35741ad83c219b432c83f70bc217ac2e9854313860b8c351826104e209d43488663098a15c4109847d02fe19c415987c3056e06b20f0c2bd07be07841fb48db856209c416f409d85a60272459c3df0ddd20b61f4827683c307842ef4161857a12340b041bf83ea123435f4103820606fa377c22b0a8d07d60fa86e58a6616aa360c47d0881164e1ef85468a2f0b0c314441b87be0fd2207c52d0a4d0bb6299833283eb106c207859282e707d4176410b82160aba0b2c5170d8205940b946db87be0572367c2c3092a01fc09046c192ee05a44c34277810e09da35cc56b07ed04fe299813e8d4b021c2a8468d8d660c4c3524653864e236a31fc2ff05fa0d0418288b306310c7e2dc83ee802f0d5416f400d9222003429986b8801b003420d840f002e1a3418f8653023218fc03c84890ae10c7e00b80b70d190b1603c82c4802f087c18f800d0836103c00b8653017a046429e882d0c7d0c7e4f283e90dca02e436d837107d61bbc28383d907721b0418986cf05fe0bf41a0830507ae0df4458831e922303ec287863f0836103c416c0790911164e244857e801b00341b7c41b081e01e424480138a1e13d4288400d8c7e03ec299882d002e003417e80130d722444138865307721b041d986db0b260dbc1828936922318fc35c80fb05c6165c4e6852b11961bba487c36b12810b16244850e84f70b5c2004257842609ec16282568c2b0b24181416b82d61852117c3df045d072e16481ca921b0b4c20040cb81960df247fca2301e522be24689408cd70ca433548ad879a0d2a416c63f009e1a3212ac3e713c9092e1258254889b102422644a3806a128a1abc35706311d1e08d83f08d8f023c1da836a8c9312344164027873a009a2d7c1d30b5d10a6214832314c118d6273817502de2432314c48f02c1186e1f382c902251856487891b02ce231a2e7c3d307b6278c2dfc0cb07e116b6298850c8b1f083c2fe42f18a6a0bc22bfc5330a1d15c626285108adb1234172856b894e151630085e48a4711f40e34243857a090a285c533020d141616a852282470b0c09144e58582205a25ac2bd05760ae44104459855208d221dc3df057a28aa21cc3f706aa0b8a0ddc1bb0c52047431a41bb823e06ea219c2bd02c10f261ea83d310f50f1e1ea83d30e8d0c361ea83d30d8d0c261ef8544860316fc11a81250bcd0a9e092812703210636092812703190a1621d815e8503084c184425f807600f430d42518b2e0f1c1e4858e846709d41358708844711241fb41dd87b60e3a0e9c0070b5906ee08d8648832b0a942b6854682fb10e424441098212154a0acc43308721412015c287029600ac02140fb81f605620abc2d713ce0c0207dc0fb05ae0fac04785510c2e077452641098a4a06fc16b83eb022609442a8852702120abc54580ce828b121c260850a821302b425a810881f705f4488850d028a1bac377808f101a06543d980b101f6055c446880d016e217c15a850d0466143c23e84b9107e081c2728199054a15c415a825f115e22b44ae8221054d03ee0a2880d1222065407d87b2832b143c23e850d0972046444681bf03f6098422c87d3044e217a0bec18302b105e61f2807f05010516287847d049a05120abc56f05a612dc116810f055e068c0c3414583a6143c0dd850d02ae08b415782d3050a074c0ab8145016e2134432820f1052123c0ca87cb02f2088c16084cb0b9e18540be415783a601dc14286b50d72051405880190a1e1214286843901b20a2423585790842055c12e4145850a074c28781bb0a1a0c3411682af05a620a42478183098a06540a2430d859e0abc10c8213020e02f2111c3ad1111074e14287f9061a088c432850d03a620a4116850f087212240d288ea83a70b0425c81d3098a2132111c2850d6a1ae42b582230adf02c425b842a84471fe40478829040e0664111456b811e143408384c5073702f419dc00f00f50ce609787ca861b120c43f42239052123c27280d50856038c4eb807d11120f6419d84a10afe23fc19c8425071a0d8a07dc08f01f5074e15a820f0a0e123c0cc82a5061a15ac2b783c9139a15dc1cd8479039a08ec11140fb8a1a009411682c9037e154c4a682af01f6074c087430d8332083c15a830c850b07942d581bf12a60b1c17884590a1a0a1411682af020e074c05e80a7021d)) (q (ReplayFast.packedGroup 6 0x61e005854a82fb002c2e74177801611d20bac00b02f905be00585da82cf002c2bc4155801605520b2c00b051d052600585a6827b002c0d6400d80160032095c00b0a3104a600584fa824f002c0c34125801612da082c00b08c503860058420816b002c1b740a180160d8a044c00b01c1017600580b480a3002c186401980160062022c2b10875005616189d08017002c331867102920054022805d057a01e40448643063601440e384830c95022602e8089023a0c6c028408980ba005418d814911962724311862505660ac4224854305c6098404482e507a601e433480bb0cc90226095868880bb00544718149091a01743108601094e01e40b2866680bb048c0b7867680a3052403c8015083a105c208841f0baa0d643654045829201e4471816f04060174162825c802b238c0a48045002a01740b7805080bb017409e4015808a1af447181490caa05bc34084910142005404482b30cdd028635e811d06361baa044c14911c61af40b7810505c2167c224831b07ee1baa00ac8e3029207f400a8660808b238c0a4804502de1a02022c6bd11c605240e2849102ea19840948045014226e404489e6808b049c092804509fe258446b816712f904a6094826904de1a8422a868e82eb1af415d8469029207f433783f90c0a181c22485430f860c6c37583dd023a28a432a80b90db905be0938129010e162a0adc199038104f614982a681130524174805180f2080a022c127024a260c4ba816711d900e61cc85ff094d00a61ed83ee803b022c044801909f6077a001c00306420d6c49c84a512962514191893d0652233401c892b01422a62001c945027a2334022893d0052000c1ad8939003a056c02886c709dd056e252894b008a24f4225835b1272000c22b4045865e13ba001c0450006056c09e88cc82b7058c252894b02ea24ac18e8916827b0cf42774045925613bc252894b008a248c0b7833d11990116252894b008a245c0ba849d119901160b184a51296011428a8284808b058c252894b000e00f401b804511de233449e8177126604f40da81d8827b04ec09e82290812102c0ea815b034e092a277c9451256027c1b44419883212221adc0c7066e25120ecc1d906b6253a252c4fd12a10cf619e8944893b14dc142c4a5129d054e1c0828480eb0b340ce81e302a6074403a4173858e05ca219c2670b1d0e7e4f3855485570aac1cf40af8c2e02ba11fc507047d0ef60e9807a870714ac0834361823e0fda183c2bb077a0f041b080650b820a6c2c64017802e0fca0b2c4830d4d04ae0958125060d002e0a486710cda107420b849d02ca0e0c0a484110016198424780790cb6122432f8483132d002e00581488707052432e800b80f2002a0b2c25d02921074208816500f2122427b851082cb0524093812502ca0b1627980790c9d09760a4841d08220b120a4c6630636052431989e705ae1904167863105a618ac31d85930c3a160c0c6847d0a2212e426282390c5d06361ef853a82930c6c331818d0d6a279c35382d305ae19dc35e859307be0524311418d93ce0c6c047818d0706047c16982cf05ae02dc344867d0d361bac15882631476165c4e684328473098c10788f6831b0634047831b0aae279c331825c831b279c16b831b04720632219c1230cf9097616b825c820b0af415d868080a70414029431b849e196212ec5310d6a1bac02788d10d1108e64f382c9056e097411c86290d7909764f382c9077a0f4c12e853d08fa08e40ae86bc84bb279c16486ab04730aec11c83bd07a60f54368859302ba189423e85430a7a15c417082b10d0d08e64f382cf057618a435083dd14560fd415885eb0d1e150c05b89c30ca9063616782d3056e19f43408675031a0f7c51583f5056217ac3398543016e270c322418d87aa19ea0b4c48f086500560938125124224540b48948802309f418d400b80160a4c44f84ef00160a4c30d818d024e03e412e82390a3618c2005c00b00220054146889f09f20c0200ac0150c9f10742088627891214421c1c3830232047431d43838c4e047c3274015802a0e0a336c12702520b4c336466585620acc332469187be1142346c5070332123c11f467185ae279a11dc2bb145508e63388239047623ea11cc241047225da338c98b04722402336c08703c5198e16489e684cb098c10782648cb30edc00a83af017918d64e28a3a89cf18d4273891f02ce244a324c2d3040d186e02e818c8a37023c008807a8637052c50c423d809e1d0a017c23d005d0bc616483e70c2e186c28d831b0a6a0bc417781010215173e00385ce8c7f0d341e5837c8bcf0b4c043810e8bb70b4c2bc45cf87ce061c04281108b8f14cc360850e851f045430b836e82e70a3c0b945b18682229c2ac45a78c36152c28d457f88fa14f22bcc3e714ba0034089417d8a1e143423a817c8adf11f42bf4239847a08e44bd423b920208ec47c455781f618ea0aac41304fe084c20a840902a915561f38a5d0226152e035800c88eb11ac0a2850f090a0c3221fc03f140d0e361e983f2843b0dc41ed8390805f00bc1c68a4083b3117c0ec824b02b5057e142815f087e144200dc47500de0872006c00d00350c0600683008a3300342f344fb801a15520c3c00d030d12de006856e88c700342d34421801a12da1d2c00d0aad0e7e00685da86df00342a54155801a) (ReplayFast.packedGroup 6 0x40c39e839f059e0b4c399871f05e2151c15886250e56150c05b89c30e010bc615e89c70a8d040e1f382c90a6a040c17842f585ea0bdc39e816107aa1d22129c253015b02b415142f787821d5217ac1090eaa0bd41e9850b0e9d0bd62b7856c85470104072421b84361192102c20502290a6e094810e837f0fa41b98111148e02220a1c3e901af08140df8110819702c41028426805300a4065829b01ae1b241ef82f505f20f540a183ef05461b5a06bc1cb01ae032c14d82f7057a0f7c17a82f905f60f541f785e107320d32183c47d00250bee326811d061a0fdc36285eb0176150c46d868485ef032c14d86a907aa0f7c17a82f902860fbc35682a38bc20e642bf834a81af0bdc065829b00520bd417d80d701721b5c1e9837d0b920f3451886c881af0be405882a30ac2035c0af86cf0cf10bde065829b07be00a417b83ad060d0c3617a82fb07a10c1e17a82fb01720f4436b42f781960a6c014811f054602e436481430dad0a8e200842705a602e405882a3040a18b2151c2f505f602c4102863907a60c34091429b867a032c01486e3067a072c18386b685270ac4190415382a6004a0e5c3e903960b2418e41bf80e602220abc2b9002d032e01480ca821314bc08440cb8196055c29586d282af032c0ab86d281970cf4065852b0dda1b9c0a183a70dbd050e1ea82f505f20d3417a82fb037d032e287850d020e11f425c815705460bd417d82f90dbe0dec45685c8805300a419e8143019618f414980b905450a4e19e82fb05ee0a4c4fb85cb07c20a6c1c8807d00fe02fc54f867e8527170c19e82f505f602e41be86d8819700a414983db05ea0bec05c82a301961b12149c02902860c6c1ed80e705ea0be41ea834d06b60e642f083f1023e0794149431b8c6e02e41ad863883bb0e642dd4143805202e401480b105460c6c0ee83c1051e1b7c34c85070285077617a82fb05ee0df42e185c90b960f340ee80b105ea0f04147831f099628c434b431f85ea28c4369431b81620cf417a82fb05ee1b641be83c1051e170c376869d0b960f8c265838e85470cf415183370db1050e265814285470f4c1ea86c4840b0214102428f88560604102c0830031057e16980e1021d040629980fa80530cf4080865100520f543264029867a194417b82fb02be13240ee853f0bc600a20afc15f0cae2a1c05f82d7067a19441ed82fb05ee0be41c885d10a820fac2948115091601f41b241c983020b3c087819b81b604f20c0c0850365057e19e865107b60cf432882f705f2123418f835c82870f6c17d82f703ba060429f82a1068d04060cd81c902be030c0a182a3017e0bdc0808699150e0b3c36f810f057a01f44ea4101817e04041ed811d01860a3c10283d5059e1a5a147c0bb017e0a3c34142a3817e1ab4349828f859e040608780b5007e00cc080425784e210e2102c2b104e20bec17c801705420a8c2ac4143817e095c0618a9d040a02d434c80970285095e05f80c307b62a7417b82f900fa081405a863902360d7c1fb4205817e002401f803d0066040405e82570d31040617a82f7040a03a4080420585ea0bdc1c088d882030e0449a40a98aa60b2428781fb0b56040410282af015203820e4c15f03360bdc17d83db072217341cc82f505f2072408d811d051e28bc354428f85ee0bec1ed83910a7e187c18d86c50c6e01cc02e83c1010a06cc147431b85ee0bec1ed83910b9a0e6417a82f907aa15bc1a9428f8da603bc34b41c983360f6c17b82fb072214fc2f183f68337057c19e86d903360e0c376419b867a02ec34581c90d3a0f8c17d82f705f20b3c147861f0c4214fc2a08391017e043c03e819a851f0cf428588cb0d6d07261f182c10996030c1478267041e07220afc31b06f2057a18dc32d072a0c6c1c3833d06f20cd419b832e866b0cf417a82f71162227419a83ba86370cf4196839506360cde1eb86cc86370f8c1bc8387065e0fe417a82fb05ee03a418d8390865f0bd417d832e861b0c3430e432d87a60e5417a82fb065a0cbe1b785c306f90cb61bc8387067a0bd417b832d116a22c419783ba865b0de41c3833d05ee0cdc19688b6866f0cdc1bc8387067a0eea1fcc33d05ea0bdc452832d1145042630a8108872b0cf41fc83950dd90fe617a82fb07b60f4c065c0cb07dd0cb619683ba86bf16e41af439585ee0be454383950aa10f461e985bf06f90f0654381870aa10d6e17a82fb05f20d6a1cac0bf00fa108a1b7c2fb05f2141c1f1831886c70b5c1cf418185f60bdc0c0435b87ae08f61a681bf837e0df20b7c07702dd060611e8180867b0f9c1d783b70a62093c05e850f003602aa190c48d0b290c760c38112860f0af40c485bd060d0c6e2e6830d80aa0df2183c3e505ee0be4246835c85d314c4170c3e707f90b1623e851080eb07cc03a42a7891a048214dc2f705f20d7a149c64701721ab2147c2fb05ee132c1ca419b891a0d9207bc04b04e603da015c14b050e0b34015819b03d90a0e03f82bb023e0f741838a2b05ca0a6c14185de850b145c1e086ce84bb150c4e1423d85f20bec1884229816204f2101c1ef008507f61f381290225079e15982dc815702ac1e841df87aa106a0ecc4830ad90756159843a838b08f442841c1855227a20dac079089a143a0d6c08703cd069e3058510803b0254030400b8016007203ac00b00e9)))) (q (q (q (ReplayFast.packedGroup 6 0xfa405980d6807b08ac228401b87d200fc01e81430156006c009403f807e04340838003073500fe1f4850f003602ac0a1403d807a000c529403d8756000c01e852b007e12841f6836b0006081c469898d132213f412a8327131d00fe1f48003022201ec1d08a46807b22fc0314037826a15940c7803700ee0c02017c3ed0b5100b60ce88ea80430ac411d4003874e00f426e851303f60fb41c383ab005a0e740018367128e24ec27a84fd089e250c49f84ad099a18341bb83ff0bea00840dc893680430c8c214831508a6058c0108aa3119100b61d5803d09ba144c0fd83ed070e00bc53e800306ce24744a388f5048213f42808405127e24bc307830f005900be1d5803d03f606e41f683ab06ce137401f88f5126e24ec00184f509fa14042278943127e24bc2568323005d0bae39782db84e20b8a12ec2b1091a09c42ca4245872619ac32989a2845f0af416184e4842f070c3cb82630f15070e1358271108d045615882da82270f4c117403d875a00f201fc245128d00f61d383e900ee03740448113022212840468177007e00f410b84c5021a15c424384850386014422c84e109fe119a06ec3e905a6045408980dd01c108be1ea8890844b27dc1a441fb87d207ec169831d022904c6161813083f7072c11283ad03f6047437a822f04ba0f04382429d80ee006212ec2bb063e1bf20fdc1fb07821d020fdc22f00fa1c6c0718731057e144c0fd422f87d20444113c077011108961d6811b023e1de43cc83c104021e820fdc71b0e8204c439c41eb84c618d20eec1dd0881069e299801083070abc018c22d00621444206841882ef002405e414183d60504288412d8022079400880a98a66142c34f80a9017a029c54e4011867a0042066c0ad03c500460818011019a22241e0889b025a20241ac8892825b049c4498201107503360088103019a047c1e0888b025a209c09381830fee21f4310848d090627b2096c3c1066a222a066c011025a05dc1698a530199060e09282f882ef0044093812c828b11a427981a6825b0f041974105825a0b54295850d0a1e12f4260844d020a0e9450f822c825b14ac0a2817708d6041426d8504802309740818183025a08941a68227069a00441598191065900463ff880b07aa077c0fd843b0bbe17ac16982b1139a150c3f2822f05c6270c26482750fda00443da422583060cec11242278ede06443d34225841a0e0c05e419185660f5424182250a9e0f141a885b70a8615d40c84225856617842f585d30a860646177829f0f8504b6081834d0782060c3fb888b044e0bd442583f7056a0bac431879d0bbe17842f285e3139a160c1d186010ab612340c484a709520a7423e84690a1e144425c84f701ee08943e4812d029615a40c841d987aa0762175c3f705d6177a17ac57108fa0bd413f8455042608dc0d1812a85eb0c6c43142279116209c11386db07a611f429e888285df120c0d842e58922297a163c52b1259060e0c1825d9112040c1a6804f10b60ac41e089c91135060e1a5810303060d3417a825d0f4e1ec41ea816084bb097416382e50bd6150c171827105dd0b1e1ea889511a2215212ec3170ae20c8423e825d07aa071c44a425d85ca0b1c12e85ea85eb0d3443e888b08620f541fa85df13ee273428386b105ce06241a089eb0ada0bd41508319090211fc257830c8307040c1a6852b0306116a1a9c487090a01421a5c10306960d3422d434b82060d2c1a6c34d0f5e0464444434d823e046c3ce434b8696040c1a68889009e216c468889a869b08241a682cf03b6184454584c3043202f20edc27d0426076c22a434d86960d343be87a706a61ec21a6c103069a0d6c41e881d1062270c1aa81de86b7040c1a6835b04d610e21adc87510da0d4e1ea8516869b209c142888a8697147c1a541db83b6067c095434b87d60b5c2d7811286930f7403f8347892205ea093c0b102be01dc09343378906129a19ac20110f90bde15e82f6865f0dac25082fd12810cb64e4889486430af415c8874861b134c1bb830c80530ed41b4400580520012186c02906910c0e014853885f30b9c43142f7857620f217ac49308c2113c1ae428389220a0a177c16110b90b1e0b08874844f222c28b8826840305e42de81228117022c05a41fb9016145c3ed41f183e2116a081c2f703f6040c16385310305040e0fd8103058e19241cf41fb858e1d4c0fd8201044e1cf4186871f016e184416981250162062c545422783ca08060fd8753058e0bd4380811d04021cf20fdc2c703f6079439e80b70e56089c1318733024a081a113c1e50e7a0c8438a41fb8e2a1d4c17a8701023a1cf429982c903f6143428782ef06061c3c25c847d04c2089c39542c7858e0edc17c873d065a1cac15882c70e0209c41cf82b7059e1ccc16e85990b0608e425c85ac865b093c1634321857a249a0fec2cf03fa01ac52e42f982920b1e1e0875305ea0be438f82c70e7a047438082d3024a02dc05880e102be049c0d18443055e27bc01842c785f20b1c38f431b8582071a163c2c708e10be63a982f906361cf218fc07d02631254098431b8eaa0c3617a811d0e0202e43a782fb87a622ca17cc2f90dca1c5217cc7530eaa0f7c34f872b056a15bc0ca42f585ea0b5c1cf82f885eb0bd41f2875485f30bd41ee875285eb0bd43a982f906c61d5217cc2f50ea6) (ReplayFast.packedGroup 6 0x208c2bb815a81e703cc024802281e7035c00280f307be04d415e814502c20f4c085872706c210e42f5831d0286150c40887c304b61f8a0a2c2bd00f202d418f4135826a0f2429e847d06960fda09ac0050152178402a814510f6278c25c81350a21051629e813588fa15b208bc0b514aa179a085c3df04b903ce00280d7003621f400882bd00f202d4011831e81af0b2428586e50d3e11c417c8a55012e043a067c07d021d030611580ee80af03bc0618056803f13ac00f40b5830202d40e440b384360bb2054c3db07e5029616b819d0be207cc0438317022e0a8c0f1403789720b14220403587d60b5c2f48550800b0f04002401f87d60b5c30b8a870aa2103c16580cf0215005e03e8346800b001408e801f002e00dc01a826b03221fc201bc017004600da049c1a309ad00de00b8005023a007c049827103221fa200bc005023a005c2a485eb0a8616242f28601003e029405480b30872098413587c7098a07bc2868145006d02ce08e81c3087102a62a485df13ee00d413582fc814b001408e85490bd6150c2c4801f014a0c5c08e825b04ae1efa052c049000a005c2a485df13ee007c049827106922052049c005006b047421c4017803e001408e83d50036024c05480c1014a0f6c1f985df0bc617ac2e5855b0a86005c01a871701ae1cda01ac2d3023a021c08780bb017e074c0958035008203cc130827504d61f1c43981f7043a0c4c2378868802f0f6c08e83f30bd6150c25a80b304d6005a059c7f10166208200bc3db023a0fcc2f1855b002e0acc2ee87f0814b040c43a880b04d60acc09a83dd0149030608e82d907aa070c09980c100221cdc1ed81568183030409981c3023a0f5409a83db07e6178c2ad85e7017e03ca09ac11d06420b7c2cf844904ee0f642a740c18266070c08e83d5096a03041ed801682670acc15887e8818312d408e88751016217441e820f0566029408a819904a102a61ea811d05b201e4008873707b609ac06188ff07e5024e00f8005023a0f5400d80a9012603041ed83f30bd6150c1aa845503460c4418040c186aa040a049c093023a0f5406083db07e617ac2a180f70e2e02cc39140f7830201cc09540c1823a0f5440582f707ba0acc51540a98036001400f8093023a0f5405483db07e617ac2a182eb06aa047406082db1029030615d80b311b61fa2054c0930206202c1ee8355014b0acc08e83d505ee28aa049c11d07aa024c1ed83f30bc217ac02a8543014a01e405d87510602084c13e85f702fd029604983d507b604741f985eb0a860294166819d00f20abc10c85890e2203840dc40a581260f541ed811d07e617ac2a180790e5e05a446d409380f2040a024c213059e0abc0cf81a10699008e26283150ae1007e17f800587aa006c01180a9002210c40cd87410d76046c3a385e10bca174c1cc83a30c0203dc10f80c10ff610dc2418351069e12ac35c81af012610b41e58343068a111c00f81330092157c181800504220292060c21f07aa004421887410e8e178c2ad85e50c02178402a85df0b96046c262857108fa030443380c305e61f3409a828d08b2176405d85b3110e0d4c1b883fb06fe0df422284ad085e0c1425d86090a9a12aa060c11b018103de01180a900360044218819b07aa1d043a385e30ab617841cc811b109e089407b82f50ff5089643380c3061d03de1ea84310e821d1c2f1855b0236089441580f704b61f32112c3d50e8e03c611285de8183084c13f80f102fe1f32052c0c101490c5622a827f08ee280c2ec418983be177c2f089cd13ee0622188c21304fa04a4267425b801606e209cca5504b602f2078c2cf04fe084c09c81a1014210d405f804b01e102a601180a885fb0d2441042f381860c520cdc023033507b60f681f9889a28020cdc01b062204b202bc4cb00ad06261ea81888047006c0cd802308620f541f785e1073201e41ad87fa8047006c09f802307b60f541f785e10732171a011c07905920bcc0fc80870bce0cac2d28041035a078c23d86190912008a179c3d505fa202c1ee82f3066d066e1ea801b07be0cb40cd82a110c60b9c03c861d0fee0e641adc4830881066e19683df07aa006c150818107be0cec413819b0bcd0cb61ef83d50542006c09f80fd0659008e28884b100450cb61ef83d504560cb21aac08703910d3613f8139014204a421a431187b60f54150c3ef0bbe17844e689f70313141c1a0848d13d606241ae838905420c421a5c48d0ad50cb6173832c86770f54377433589960d5a0f4c08703d2179a197c18103350cb6091881c863f0c6c08e832d04e20c7c1e98a130ff90cb650987e2863f047422e431d84ea09c43dd431984e20c6218dc2b305621f8a18cc26b10850c56025826d01e90c3e433884f04ce03ca186c6f3023e1daa180c5890e210bfe1ea811d02c1006e06e801a85f3142c198839a85eb120c13c42f38a8a0fba177c48305de15cc15242f1859211c2177c3d50892101c17942a987ba09061ea83ee84770b240ff847084370aa41ba401b8396006a101c1e5015107ee001812c8067136410d401d806600720dcc19d04050556166815481f303e417f418f80fa00520b4c2bb057a1c8a055c5df139a02aa0a1c2f10a760ac423e853d10a504361ea8168820f0f541e987a481af0acc30140b385761f0a055c8cb0f01018e1598a3a807f)) (q (ReplayFast.packedGroup 6 0x6c297801e818700d40248785000a2122059c0c303ca00d4059803507be015c19d8786818700d4024884f07be0cec424403f806a039401f8049018503962f7803f009200d40f280e481d30f6c37740e5909e080442440c383ca1c9201fc035009200fc07981090f0902ce02b878a807f012401a8203109e1c940598784806b02dc0618035007e029a038c071003100d606183eb05ae15445438617006a23cc00d828101c9035e161887d01521fda061c0b70185033e224842513960fba062c76b058602a2061c0490d3e03cc3d0857108fa1b6a059c11b05090206077878c80930f04024406581e61dd2024c0650102012440a82bd00f220443ea80ab8906071a040c3c1009202ac032808110b201e409982ef0fd1020606583dd0246188c2248241024618942a186210c0215f424a80e70576215403c84a906361f8c16e819902b602e40e6808110a605b4552835681570f0415d80650092015c3c5878700f21d9c054c3df091e120c0a3406580ca012405b80a9014e015c3bd877d07aa0f6c05583ee81530eb400d40658092019405b801b014f035c0854065809201e405b806481330acc0d5406580ca03cc3d5877305660bba032c4c50a2211f40c640498092026408f80650132047c02480b7078202e439782fb0e510266024809900ca026402480b707821c9c086872e813301241f68283016e0f04250836b115e2052032c0b70e310126024811d023e019437a82bb078215c42918704809303cc04c8775014e07ec02483db0ef61ddc2a785df139a03bc1e08780814f0b641038765058e0acc050c9c90f01026607982830dee1bf41ea8517041a1c1204ac47d057a071a032c11d023e1bda02cc0b1051d005604b8550802701e402c8013002a0a2c19884c50165016600980fd002604fc00982c90a66026200ac0130a660312009c01501ce004a00ac0150782223403288650582016442680a104ee20b42f383d9111202fc265848d012a11e2050c01500b221341e0806510ca20a401f888d07ca123c426879f1112132c061890b012b187c29f89e10176221202cc01500ca21941e0888d0f3e099c1078095002a1fe415a83c1111a20a443f87f909060162032c0f7002a0f04446887f00ca045c414406586821fe424683e5059e0664161806500fa043c06d80b50179026601885630a1d025641685fd11110146167829a804702840284015804620041e082b3012a008c44b82bd002a21bc13580d103ce224c2cb882d0d1a20ca00ac073059e0604094810f07ca075c2f3807d091a282441981970029025616c80128047025416c80130782203401187ef04d6090c1358299056217f43f3803f1011008e04a83c1101a0af416c801301ce0b3c05a80230682123452a80cf0241025604a83c109060b64009824d0b22120c073887704d6052c41f808705a620b42f380a701ca010415982dd0b3216742e986010151025624182d90026039c16780b50046045c05e80db1412043c2ae8097012a0264469892901d223f20a5c2b30295034e1a0817e8067160c2cc80628027004c43f810100f220041598033112e0af4069890d03ea0f94449886f01a2123413188570ae211f40a340d3857a200415988330332123c069886f047e165c16e8263016e215a069c9d708560f640c740338d4a154454385ed106601f405f85b510de066424881cf0af6161c29585250a4e132426d84d112ce0ccc42b4013806604040098079010a1fe40ab882881a30af42d04085816204f406985e68027004c019408380fa066a009c01308fa093202cc3e5032900ce0198101111a154454380850106034400c403380f204040a68059101a0b540194059829a0d0424186a5016e02e4114885f028222641eb83510b6e01642ba81bb0fa505361a083c1107e203415984830172226415283d70acd016602c814c806702dc058852b006606d4286817503161352019c2d109be287c14483cf0932125c019805109820564284419b86820a9a0bfc3e10709040619e810082970a9424f8062820305fc0a581010e0505fe0a5823b02961ea43b8848302fe1c0c07d852d0f66123412384a7053e0a5c461417f829603f43b8877f029604243d987a902af120c1f2815c82971e7c0a58157033a0b4c1e087b3049a11f450485710a7a02f20abc7a90efe055c38183c104021eca0abc07902971e7c3d4877109060f043e240a1859a052c14380a104b105160a282690eb105163ad826f0f05050e06682ae808707dc0214135833a0b340e8410b85ae0fac543861703a604aa079c3c100ad035e1978a868153129c0d8848b0fb9015e002801b00ae225406b8881023a02a443880c304d6100c17140a9800a015c00d889501ae220408e80f30176044c05485eb0a8616243e881db004503ce02b800501ae220408e825710b1035e34f8057000a035c00d889502361d3409f887101860b24285853308e2295404f890881af006c0028057112a04fc43880c305920cc442c826711fe0fda02bc00500360f7c06b80f30216047443e88610866015c4248371017621ea085c0050036042c0a18861028a05841e98134828b0f7c18c82931085050e1ef82c10996015c1df8308826b02ec435410b90fa004403c8a130ffd03ce00280d707be03cc08e811b0e720b3c03c80b500e61fcc1e4812907de043c2f385df00fa) (ReplayFast.packedGroup 6 0xdac41a8371115216c2010c0210586125434882230c4500ce06a852080430f0402b83c1006602e40028001003604b41ed87ab07aa008428587a080670014000801b025a0f6c01983c10226000400d812d07b60fd42ef89f700760004017c533005d00ee1e0800111020d243a0403385760f040898001043e00cc1588a2c80670f04010872e8063049c00f401b8036000c00f401580321bda007c3db07be1ec2000c00f000202a40ff8041012e2a742858a5480030054352800f002a07cc02080a9003602042f38a5503ee07cc05a85e7017e04ec00087850f161d9c1ac8786800302b4018812f013e0002018c75f0ec61d7402f875a802b00c400a800e806300140078033015201e403282b10102029c04c809700e6014401883dd00760fbc2ef85eb139a150c0918217147500ee059878080670304002400f85e2003c05480330bce01e40208a548067003c00280a9013202f403c803b010200c4183803280770b3c504855d0a1e144427b84e9027100ce04083dd014e0772018c77b0f321e44019876c801f02bc2f3808705a61a94054801b00ea010405a800f0062017426a803b0c32122429e40af800a0bc4054801b01820fac16b80b5015e03242e240c1815201e403280b500360204060877d0ede00cc3c940c1815201e403280b5013202041ed853d08fa03043c08773042e052a032c08100ca1de2060c53b0ef602ce1ac8764815b1dcc3b7876b04ca1da203ac19d00ea050a055c887104a04c443d40a980f2007a024c01b0091003e003800e814f041c080409d800a204a04cc21f0009015e07380568103039c079400f801e04f2031c11f032101561ea830500aa17841f783c5078608f202ac39900aa18fa00fc3b3003d017e1588080803f0f0400f4037819e188a00fc01f013a001401b81e500be018c158811f1391018e41282490fe9017e41c8283110d007e04e8005006e007c3a8871d024618942a1861d0ba6125416185070e26079439d84a1040e026403188ab04420c2a01bc01f14a6109c096842b013a00dc0f2822f06e20f7c1e983ef0bbe17844e6805501de1a441be805f060a0ee412a409d803e027202cc3ad025900de00f8059003e00dc096809d06e20f6c1e983ef0bbe17844fb839900aa0dfc25c851108fa029c0f28881069220aa053c4410e9900de00f8037014b04b402cca53084d00de00f809d07b60f4c0028a53085612d401b8058813b0104042c2d3024a01ec0d1818280b31c5c39180330e6d00de02081331459007e00f803700b207943fa4059803e00dc04e8059010a0794443887b045e02a204ec059010a20e43ec882f10360b040554037803e016404280cb07ba00dc04e81e50fed02761e980a703ca1bbc3fd4037803e00dc04e80cb03ca035c445409d810a032c0f28826806f0f4c00f805907ba00dc04e81e50dde219a04ec085000a0ad41e983dd03ca03041778880806f007c02c8085006e079440b4037803e02140f283351055007e02c8085000a032c158801f006e201c40280810fd500de04280cb006e029441b403780b202140028037010a016425a8005006621cc054886a806f0ac441c80811035007e042800505620164065809d003e202c3ed87ed03d6048a00fc3d300b2021405383dd00b200dc042801f000900de37787f0803f00dc00f8802806f0fbc2f08583073200dc11c40a78fbe0cd43eb40a5810a016425a8005019600cc43a80a910d9027604e83d3010a0014158805907ba00cc177805f10e100ce0cc82b104c600cc03182390b3212e42e985f90a21027602c8085000a0f741e984b505620fbc2ef85eb139a150c46582dd04c62082040c26301a1017e377881880830f0434f8041016e017c00d8011043e001407980bb013a047c0118080813b1a7c02080b70036004410f800501e602ec37f870506ae132c01186f881031e843c683350f35010610f800506aa010201cc483007209e2020c21f016e00142f3801b03a604ac020821f000a1a9404384c50ae2113450081ad038207dc25988c0807700ec3c7405f816e0062011c4c50a220b34109827f046a135421e815504fe084c26280230bad006605d8019043e001404081f3010e017c00d82d3098a135c157810f014e144405681ec8103020400c84c50c210206079801b07ba017c34f8011043e001426284550a22041423e80b307a60e342ef85eb139a150c021808103aa030c3e1405f8032087c002819d00be07dc06f405f843e00140d1819d00f5006610f8005019a0064169819d010e027418b801b014a078c22f849b034217c4056815e8033087c00280cd010e017c0628019043e001400d808705a6050c08740c5843e0014066805f05a60d540f4405f843e00140d280cd00360fb406f828d00be176409b862680bf0a3426384bf0556031402f83ba81bf11cc26282ad118103361f6845a818b053c2368192803307dc00c40c385721e5a059c79b049a1eb2040c76901de1dca021c0810f41006600c827d09c5006602180df01b6068c00c4071855a0332032c799018a1e82024c0f30f39007e1ed80c0800b007c0248005016e0794407403f91e601c2002c01f00ca1a7c00f80490ef200144114035914215c200fc049006a00fc059801f0212154403e85ed04f6212c420884907b60afc248817b0b82160417280790fc1007e059803f0186))) (q (q (ReplayFast.packedGroup 6 0x93c01c406384ea016e138826b0f6d014e0a280a30eb900460088052801f003c0194059809e00ca026c04d001100e6009803880a300d4028807080a7016c13180628057017c039802b0075010619f8245001100de038803900c60ac401b803f1392016201fc053006500de0438033002b00fc01b83c10232005201fc033010e04640014039806602dc01c803e806f00dc01e403f809e1a7c1e080870232007a01cc2130072024c13f8237025500e61678213007208c4048403988aa0b3c01c810f00da04a201cc25f007d00ce0328069008215c401c847d006501a634f804080cb0834020c0950102019400b804104e20ac41e08039057a0b741e08039012a23540404033849a0202004c033001201a2019c531013a00ca02bc20902de082a004c09d001100de08c808680130024298800900670da41704009813a00cc00b8008806702740428037013a00cc029c52b001d00de46880368013015c08c8032800f299420a8413140e001c004805280ab09b44204035806a09d4139805e806b01141388048806301e400b402d81da004a011c3e9037e295408840038046000c02a802d033a0b4c0938187044e01dc12981290062078a015c43300f9008e0af800300aa004c16981350be201f402f802307d60fa401d80730866005c038402385a6000c02a88df00590046135827100fd000e001807d00260204054803b014a01c400f805f0866004406e80a6803f00ec03e82c10069000e0098081015200ec05281a9049200f401180030282007c276802a803f01c404088bd008a007c10588ce80570b3c143800b027200ac0fc853c8153004c2958002814b004c001852b0026020401d80a5121a029e124803c814b004c002801080a3018c1378050814705142d1878481430b9c03e409d867a004a04cc2e9002501a604a8068812f05f41144095812a080a006c00d0aa102560a480128123158c288400180021f3a009c0010025021e0008100810b00040e2404f8002013a040c0010e7d01fe000884480fb00044324075800221da039c001111101c6000879e80d3000443c406580021cb2031c0010f11017e000884c80bb000442f405b80021e5202cc0010f65015e00087a280ab00043fc405180021d82024c0010f79011600087ca808700043e9404180021c0a01ec001105100ee000888c807300043ab40378002223a019c0010e8500be119826d0e610096047801680430014052401f80021fe419c884c80370004478401780b2001605b8004801f000407d4005800a049c0424005876e001400780b70139003e05b8001000a003c1e0885f0e5a211415f800110ae01fc0cd400f801e000400285ed002e132405b884d05760004396885f07c6125423c86210a8205e442b401994a61472007c00f0049005e215803302e2293200ac001002d003e148818501aa00642154005876e000400283c1107e079441482bd00be207c215807d033620ca002c3b7001e006c1e082d9000a081c00087cf09420dac4c84005800203ec05880b905b20a743e784a106d6005402f801f000a0804437401f8412264200ac001112e22641b883d707c201fc00a834680370f0400081e5002f2234000820110fd003e000800f076e1c82007c3b700020f043ab81e50e7e1d2c00083e30bf6017c31087350a82005c2154005851203640a8838a8007000407d873e80030004001801b0259000e0018005001e047408f8021003e1bda010c003000a003c08e811f07821c141ef80bb078e0a8437e401f801e0014001811d023e0f04382801f0dfe025429e401f843e003c0028003023a047c00f82d307821c141ef837914aa043c03e88cb091a00da00fc00f000a0474001811f0dea003c0028003023e04741e0870507be0cec37e4003803e049c01080a9001e001408f83c102d2007c001810307b602e41e3848d00790086002800f023e02a41e080b90ea21d3402a83b90e890066051838a801f003c00c8020801f0084007802f0092001408d802f011e00ec186848d0f320f5401c403b870e001408d879907aa03a43bc82d3033a00b4504829d01c2057c0d98071006308b4308402f800a023c1e083ed003e02e40588003053a04b401884a106d600bc048848d11ca264402d8208805f023c1f6836b078212841e483df0a0e02ac1f780e90bbe208c24688b901a500860078001040600041e0802100ae1bea010c00107be007c05c8003078e1ce4150812c802b22ec1a088b900d1003e00780150033023c1014015800a046c1e087a1003e049c415888101e20aa2007c0010782080c3a040058782015c010800f000a00640b083d511a21e1a007c015011e006c09680050042003c01783c1008600ec3cc400f80420014007813f0f3207643b5400f802a023c00d812d000a0f7c01086e503121e62002c04100420f043d583d5002a023c00d800f07ea17ac2a180190f1604543cb800500c60b8c3b9826f04b61d8a020c02107820054047802f0f4100ee51281de802b000401d8021002a006400280410de605cc09d86f1025e14cc48c4041807600141f681f08077008437d801507821c1437e83d50089008601880058782015c010803b00821df40e58005004200ec020877905620f040504041803e02a40fd403b80020f041f684a100760dac457403b80020f6c01083c107da1e0405c88390226) (ReplayFast.packedGroup 5 0x2600d89b3134a0024470401b803601a403988dc803723a403689aa803313c416780db040900061708000802f1474000401587ce0002009c3b7000100461d78000801f0ea4000400d876a0002005c04109fa0212002c0290001000e481890500d2241a000c081012a00040478025006d00060068a8701ce002c027809500020044047800f0006069c01582e30b2e166c4e6855b0bba00040028074801b039c005804f012a00040088003017e2954006802b05c6166c2ad83b100e10036001800101ce074c006400b812a046400180010782007c015400591960282001c08f0072039c011806b074e05da000c00b000202d401f4001812a0014009800f00320164005800100060054280892500a2005c00d808b0371005600e828700290076005801900260004002800300b200540f7801b003a005e00980591392005c043401d87620db2000c0010942243a00cc00b0766002c16780b50066025401b853d02ca046423e83d90076000c0ae803c80170b3c0098005002a019452a810f02ee002c309401784e20172002c01301c6001200ac015002e00c404b8020802f005c00ac01d007202740fe8087008600b400a801901262314022802e803307f400c807b077a01bc1cb402d8052015200ec015010e00b400e8035008b0ed40264043812a015a01ac08f012602540fe8295118e018c029401d810e025401a802d002a007414a85f2803b021c04a8035005a023c00a8045124a0074463804b0085007600e81b300c10116167802d011e0054043805b008e010c04a808f0416140c03e4043812a023c0228049056201dc094804280ef025403b820a808702540228a871392010a02dc01d01fe043a023c02d011e005422d402d802a021c03f801300f204ec0168091012a02240fe8047052a016c492407f8066024c00a8087012a07f414a802f0032294c1de81bf14a900be0198095010605bc017807f037a2492044c079027600b404a81fd01120a54463805b80fe016c02940938946085428e4089803a03e428e4015812a0cf40098033002e005404340178026005a041c031010e01e40fe870900ee059c16b87110e160adc04981030112020c28e40938866161438380bb0e19021604289a88123027c04c4071809a03d202fc99f133601a44ce40118022017c038408d927624dc034893e810b239c03689b08103004c019407d809623140de81b70496139a02fc01100fa099c02f40558a020b82029c05300aa1f0413387b880ab168c02a4005800a04b2035c06b01ba023203fc16b013624c2004c329001101ce193800880db0c94004406986460022011c427004500be0b1802e80cb)) (q (ReplayFast.packedGroup 2 0x42808503001a031c004400780020034009801100ce0a340bb8a98800710fc00b4001801a003c0008011002a001a000c00309fa00140004003800a054c006808d001a054c002805f0016004c04380eb0005002e002800d00160784005800f002a0062005c00d02a6002a002c09d0009006e53284091529) (ReplayFast.packedGroup 1 0x60004006800f0022006c00440018002000e04e80068003000400285030082002c006800f0005002e00280010a06010400680268013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17190 : (runProg 6 (evenMask 217) (s17190,get4 s17190 0) p17190).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h40 h56 h64 h78 h79 h80 h102 h103 h108 h120 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u74 := (R (R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94) u110 110)
  have u70 := (R (R (R (R u78 (R Z721 u77 77) 78) u80 80) u94 94) u110 110)
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s17190 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5476 u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1244,(R u49 Z2492 49),Z3829⟩,⟨⟨(R u39 Z319 39),(R Z5724 u102 102),(R u39 Z319 39),(R u39 Z319 39)⟩,Z1444,(R u56 Z2746 56),Z4418⟩,⟨⟨(R u108 Z600 108),(R Z7341 u24 24),(R u108 Z600 108),(R u108 Z600 108)⟩,(R u113 (R u65 Z1704 65) 113),(R u124 (R u108 Z3097 108) 124),Z4745⟩,⟨⟨Z1022,Z7625,Z1022,Z1022⟩,(R u108 (R u74 Z2177 74) 108),Z3543,Z4978⟩⟩,⟨⟨⟨Z88,Z5531,Z88,Z88⟩,Z1309,(R u113 Z2521 113),Z3884⟩,⟨⟨Z398,(R (R Z6303 u24 24) u80 80),Z398,Z398⟩,(R u29 Z1475 29),(R (R Z2837 u103 103) u120 120),Z4510⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z7419 u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1818,Z3245,Z4821⟩,⟨⟨(R u93 Z1077 93),Z7725,(R u93 Z1077 93),(R u93 Z1077 93)⟩,Z2230,Z3619,Z5011⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5587,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1380,(R u113 Z2557 113),Z4046⟩,⟨⟨Z516,(R Z6779 u80 80),Z516,Z516⟩,(R u29 Z1566 29),(R u126 (R u124 Z2983 124) 126),Z4572⟩,⟨⟨(R Z934 u66 66),(R (R Z7464 u40 40) u80 80),(R Z934 u66 66),(R Z934 u66 66)⟩,(R u45 (R u39 Z1873 39) 45),Z3335,Z4858⟩,⟨⟨(R u70 Z1137 70),(R Z7848 u64 64),(R u70 Z1137 70),(R u70 Z1137 70)⟩,(R u45 Z2299 45),Z3688,Z5352⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z5654 u102 102),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1413,(R u113 Z2615 113),Z4310⟩,⟨⟨(R u79 Z556 79),(R Z6855 u64 64),(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1630 u24 24) u64 64),(R u124 Z3033 124),Z4672⟩,⟨⟨Z988,Z7518,Z988,Z988⟩,(R (R u39 Z2001 39) u40 40),Z3489,Z4947⟩,⟨Z1193,(R u45 (R u39 Z2393 39) 45),Z3759,Z5432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5494,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1252 u120 120),(R u113 Z2506 113),Z3843⟩,⟨⟨(R u79 Z340 79),Z5738,(R u79 Z340 79),(R u79 Z340 79)⟩,(R u124 Z1449 124),(R (R Z2783 u102 102) u120 120),Z4450⟩,⟨⟨(R u108 Z611 108),(R (R Z7376 u40 40) u64 64),(R u108 Z611 108),(R u108 Z611 108)⟩,Z1736,(R u126 (R (R Z3205 u110 110) u125 125) 126),Z4787⟩,⟨⟨Z1033,(R Z7639 u24 24),Z1033,Z1033⟩,Z2203,Z3578,Z4986⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5537,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1335,(R u49 Z2525 49),Z3976⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R (R Z6319 u40 40) u80 80),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u93 Z1489 93),(R (R u56 (R (R Z2865 u24 24) u40 40) 56) u64 64),(R Z4519 u102 102)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7429 u24 24) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1834,(R Z3263 u125 125),Z4831⟩,⟨⟨Z1095,(R (R Z7747 u40 40) u64 64),Z1095,Z1095⟩,(R u124 (R u108 Z2274 108) 124),Z3647,(R Z5024 u102 102)⟩⟩,⟨⟨⟨Z146,(R Z5599 u102 102),Z146,Z146⟩,Z1389,(R u49 Z2577 49),Z4080⟩,⟨⟨(R Z534 u15 15),(R (R Z6785 u40 40) u80 80),(R Z534 u15 15),(R Z534 u15 15)⟩,(R u93 (R u79 Z1582 79) 93),Z2999,(R Z4599 u102 102)⟩,⟨⟨Z960,(R Z7475 u80 80),Z960,Z960⟩,(R (R Z1920 u102 102) u103 103),Z3355,(R Z4870 u102 102)⟩,⟨Z1165,(R u45 Z2305 45),Z3712,Z5367⟩⟩,⟨⟨⟨(R Z218 u6 6),Z5671,(R Z218 u6 6),(R Z218 u6 6)⟩,Z1418,Z2628,Z4342⟩,⟨⟨Z570,(R Z6873 u64 64),Z570,Z570⟩,Z1641,(R u124 Z3079 124),Z4692⟩,⟨⟨Z993,(R Z7541 u40 40),Z993,Z993⟩,(R (R (R Z2079 u102 102) u103 103) u120 120),Z3506,Z4954⟩,⟨Z1198,(R u109 (R u79 Z2421 79) 109),Z3763,Z5442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5512 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u29 Z1273 29),(R u113 Z2510 113),Z3861⟩,⟨⟨Z358,(R Z5801 u102 102),Z358,Z358⟩,(R u124 Z1458 124),(R u56 (R u39 Z2797 39) 56),Z4468⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R Z7403 u40 40) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,(R (R Z1763 u66 66) u102 102),(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),Z4798⟩,⟨⟨Z1039,(R (R Z7663 u24 24) u40 40),Z1039,Z1039⟩,(R Z2211 u44 44),Z3591,(R Z4993 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5553 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u74 Z1349 74),(R u49 Z2531 49),Z4002⟩,⟨⟨(R u78 (R u74 Z486 74) 78),Z6533,(R u78 (R u74 Z486 74) 78),(R u78 (R u74 Z486 74) 78)⟩,(R u29 Z1501 29),(R u113 Z2921 113),Z4529⟩,⟨⟨Z906,(R Z7438 u80 80),Z906,Z906⟩,Z1850,(R u126 (R u124 Z3302 124) 126),Z4838⟩,⟨⟨(R (R Z1119 u6 6) u24 24),(R (R Z7775 u40 40) u64 64),(R (R Z1119 u6 6) u24 24),(R (R Z1119 u6 6) u24 24)⟩,(R u124 (R u108 Z2282 108) 124),Z3674,Z5046⟩⟩,⟨⟨⟨Z164,Z5612,Z164,Z164⟩,Z1396,(R u49 Z2590 49),Z4103⟩,⟨⟨(R u79 Z539 79),(R Z6798 u40 40),(R u79 Z539 79),(R u79 Z539 79)⟩,(R u93 Z1592 93),(R Z3022 u60 60),(R Z4618 u102 102)⟩,⟨⟨Z970,(R (R Z7488 u64 64) u80 80),Z970,Z970⟩,(R (R Z1948 u6 6) u40 40),Z3395,Z4888⟩,⟨Z1175,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),Z3721,(R Z5389 u102 102)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5679 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1425,(R Z2677 u120 120),Z4368⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z7087 u40 40),(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,(R (R Z1656 u80 80) u94 94),(R u124 (R u108 Z3088 108) 124),Z4735⟩,⟨⟨Z1003,(R (R Z7545 u40 40) u64 64),Z1003,Z1003⟩,(R u45 Z2084 45),Z3531,Z4961⟩,⟨Z1229,(R (R Z2457 u40 40) u44 44),Z3793,Z5453⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z5523 u102 102),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u93 Z1292 93),(R u113 Z2515 113),Z3880⟩,⟨⟨(R u70 Z383 70),Z5846,(R u70 Z383 70),(R u70 Z383 70)⟩,(R u29 Z1469 29),Z2831,Z4487⟩,⟨⟨Z794,(R (R Z7410 u64 64) u80 80),Z794,Z794⟩,(R Z1813 u103 103),(R Z3234 u64 64),Z4813⟩,⟨⟨(R u29 Z1044 29),(R Z7680 u24 24),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u108 Z2222 108),Z3615,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5571,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1368,(R u113 Z2553 113),Z4023⟩,⟨⟨(R u78 (R u74 Z498 74) 78),(R Z6613 u40 40),(R u78 (R u74 Z498 74) 78),(R u78 (R u74 Z498 74) 78)⟩,(R u29 Z1554 29),Z2946,Z4536⟩,⟨⟨Z927,(R Z7451 u80 80),Z927,Z927⟩,(R u108 Z1858 108),Z3318,(R Z4850 u102 102)⟩,⟨⟨Z1125,(R (R Z7814 u40 40) u64 64),Z1125,Z1125⟩,(R u124 (R u108 Z2288 108) 124),Z3680,Z5341⟩⟩,⟨⟨⟨Z172,(R Z5624 u102 102),Z172,Z172⟩,Z1408,(R u113 Z2605 113),Z4120⟩,⟨⟨Z546,Z6839,Z546,Z546⟩,Z1606,(R u124 Z3029 124),Z4655⟩,⟨⟨Z983,(R (R Z7504 u24 24) u40 40),Z983,Z983⟩,(R u39 Z1994 39),Z3430,Z4939⟩,⟨Z1181,Z2382,Z3737,Z5424⟩⟩,⟨⟨⟨(R u78 (R u70 Z287 70) 78),Z5712,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,(R Z1438 u60 60),(R u113 Z2719 113),Z4379⟩,⟨⟨(R u74 Z593 74),(R Z7320 u24 24),(R u74 Z593 74),(R u74 Z593 74)⟩,(R u49 (R u1 Z1678 1) 49),(R u124 (R u108 Z3092 108) 124),Z4739⟩,⟨⟨Z1016,(R Z7572 u24 24),Z1016,Z1016⟩,Z2136,Z3538,Z4968⟩,⟨Z1235,(R (R (R Z2461 u40 40) u44 44) u64 64),Z3800,Z5459⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5480 u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1249 u120 120),(R u49 Z2493 49),Z3830⟩,⟨⟨(R u79 Z328 79),Z5732,(R u79 Z328 79),(R u79 Z328 79)⟩,Z1445,(R u56 Z2750 56),Z4423⟩,⟨⟨(R u108 Z601 108),(R Z7354 u40 40),(R u108 Z601 108),(R u108 Z601 108)⟩,(R u113 (R u65 Z1705 65) 113),(R u124 (R u108 Z3098 108) 124),Z4746⟩,⟨⟨Z1026,(R Z7629 u64 64),Z1026,Z1026⟩,(R u108 (R u74 Z2178 74) 108),Z3564,Z4979⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5533 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1330 u10 10),Z2522,Z3885⟩,⟨⟨Z406,(R Z6309 u80 80),Z406,Z406⟩,(R u29 Z1476 29),(R (R Z2838 u103 103) u120 120),Z4512⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7421 u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1821,(R Z3259 u125 125),Z4825⟩,⟨⟨(R u93 Z1082 93),(R Z7733 u40 40),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2235,Z3620,Z5016⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5589 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1382,(R u113 Z2558 113),Z4062⟩,⟨⟨Z522,(R Z6780 u80 80),Z522,Z522⟩,(R u29 Z1568 29),(R u126 (R u124 Z2984 124) 126),Z4588⟩,⟨⟨Z936,(R (R Z7465 u40 40) u80 80),Z936,Z936⟩,(R u45 Z1879 45),Z3339,Z4863⟩,⟨(R u70 Z1140 70),(R u45 Z2302 45),Z3707,Z5353⟩⟩,⟨⟨⟨(R Z189 u66 66),Z5657,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1414,(R u113 Z2616 113),Z4312⟩,⟨⟨(R u79 Z557 79),(R Z6857 u40 40),(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1631 u24 24) u64 64),(R u124 Z3034 124),Z4675⟩,⟨⟨Z989,(R Z7523 u40 40),Z989,Z989⟩,(R (R u39 Z2002 39) u40 40),Z3498,Z4951⟩,⟨Z1195,(R u45 Z2394 45),Z3760,(R Z5434 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5498,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1253 u120 120),(R u113 Z2507 113),Z3855⟩,⟨⟨(R u79 Z343 79),Z5742,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u124 Z1452 124),Z2787,Z4451⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z7390,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R (R Z1760 u66 66) u102 102),(R u126 (R (R Z3206 u94 94) u125 125) 126),(R Z4790 u102 102)⟩,⟨⟨Z1034,(R Z7641 u24 24),Z1034,Z1034⟩,Z2207,Z3581,Z4990⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5541,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u74 Z1341 74),(R u49 Z2526 49),Z3994⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6477 u24 24),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u93 Z1490 93),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),Z4526⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7432 u24 24) u80 80),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1845,(R u126 (R u124 Z3291 124) 126),Z4832⟩,⟨⟨(R (R Z1116 u6 6) u24 24),(R Z7758 u64 64),(R (R Z1116 u6 6) u24 24),(R (R Z1116 u6 6) u24 24)⟩,(R u124 (R u108 Z2276 108) 124),Z3649,(R Z5028 u102 102)⟩⟩,⟨⟨⟨Z158,Z5602,Z158,Z158⟩,Z1391,(R u49 Z2578 49),(R Z4086 u102 102)⟩,⟨⟨Z536,(R Z6787 u80 80),Z536,Z536⟩,(R u93 Z1583 93),Z3018,(R Z4602 u102 102)⟩,⟨⟨Z967,(R Z7477 u80 80),Z967,Z967⟩,(R Z1945 u40 40),Z3357,(R Z4871 u102 102)⟩,⟨Z1167,(R u45 Z2306 45),Z3716,Z5368⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z5673 u102 102),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,Z1419,(R Z2652 u60 60),Z4350⟩,⟨⟨Z571,Z6876,Z571,Z571⟩,Z1650,(R u124 (R u108 Z3081 108) 124),Z4706⟩,⟨⟨Z997,(R Z7542 u40 40),Z997,Z997⟩,(R (R (R Z2080 u102 102) u103 103) u120 120),Z3527,Z4955⟩,⟨Z1199,(R u109 (R u79 Z2424 79) 109),Z3764,Z5447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5516,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u93 Z1281 93),(R u113 Z2511 113),Z3866⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z5802 u102 102),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,(R u124 Z1459 124),(R u39 Z2804 39),Z4471⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),(R Z7405 u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,(R u39 Z1770 39),Z3211,Z4806⟩,⟨⟨Z1040,(R (R (R Z7666 u24 24) u40 40) u64 64),Z1040,Z1040⟩,(R Z2212 u44 44),Z3594,Z4996⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5554 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u74 Z1353 74),(R u113 Z2549 113),Z4006⟩,⟨⟨(R u78 (R u74 Z491 74) 78),Z6535,(R u78 (R u74 Z491 74) 78),(R u78 (R u74 Z491 74) 78)⟩,(R u29 Z1502 29),(R u113 Z2928 113),Z4532⟩,⟨⟨Z907,(R Z7442 u80 80),Z907,Z907⟩,(R u108 Z1852 108),(R u126 (R u124 Z3303 124) 126),Z4843⟩,⟨⟨(R (R Z1121 u6 6) u24 24),(R Z7786 u64 64),(R (R Z1121 u6 6) u24 24),(R (R Z1121 u6 6) u24 24)⟩,(R u124 (R u108 Z2284 108) 124),Z3675,Z5050⟩⟩,⟨⟨⟨Z165,(R Z5618 u102 102),Z165,Z165⟩,Z1400,(R u49 Z2591 49),Z4104⟩,⟨⟨(R u79 Z543 79),(R (R Z6821 u24 24) u40 40),(R u79 Z543 79),(R u79 Z543 79)⟩,(R u93 (R u79 Z1593 79) 93),(R Z3023 u60 60),(R Z4619 u102 102)⟩,⟨⟨Z979,(R Z7489 u24 24),Z979,Z979⟩,(R Z1949 u6 6),Z3403,Z4889⟩,⟨Z1177,(R u45 Z2330 45),Z3722,Z5411⟩⟩,⟨⟨⟨(R u78 (R u70 Z275 70) 78),Z5692,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,Z1427,(R u113 Z2708 113),Z4370⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z7165,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,(R (R Z1658 u80 80) u94 94),(R u124 Z3089 124),Z4736⟩,⟨⟨Z1004,Z7559,Z1004,Z1004⟩,(R u109 Z2110 109),Z3533,Z4965⟩,⟨Z1230,(R (R Z2458 u44 44) u64 64),Z3794,(R Z5455 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5525,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1293 93),(R u113 Z2516 113),Z3881⟩,⟨⟨Z385,Z5856,Z385,Z385⟩,(R u29 Z1470 29),(R (R Z2834 u103 103) u120 120),Z4494⟩,⟨⟨Z795,(R Z7412 u80 80),Z795,Z795⟩,(R Z1814 u103 103),(R Z3235 u64 64),Z4815⟩,⟨⟨(R u29 Z1056 29),(R Z7689 u40 40),(R u29 Z1056 29),(R u29 Z1056 29)⟩,(R u108 Z2223 108),Z3616,Z5005⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5572,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1369,(R u113 Z2554 113),Z4030⟩,⟨⟨(R u78 (R u74 Z504 74) 78),(R Z6615 u40 40),(R u78 (R u74 Z504 74) 78),(R u78 (R u74 Z504 74) 78)⟩,(R u29 Z1555 29),(R (R Z2968 u60 60) u62 62),Z4549⟩,⟨⟨(R Z930 u66 66),(R (R Z7453 u40 40) u80 80),(R Z930 u66 66),(R Z930 u66 66)⟩,(R u108 Z1859 108),Z3319,Z4852⟩,⟨⟨(R u70 Z1131 70),Z7835,(R u70 Z1131 70),(R u70 Z1131 70)⟩,(R u108 Z2290 108),Z3682,(R Z5343 u102 102)⟩⟩,⟨⟨⟨Z175,Z5638,Z175,Z175⟩,Z1409,(R u113 Z2612 113),Z4254⟩,⟨⟨(R u79 Z550 79),(R Z6840 u40 40),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1627 u24 24),(R u124 Z3030 124),Z4656⟩,⟨⟨Z984,(R Z7506 u24 24),Z984,Z984⟩,(R u39 Z1996 39),Z3434,Z4940⟩,⟨Z1182,(R u45 Z2383 45),Z3738,Z5425⟩⟩,⟨⟨⟨(R (R u70 (R Z296 u66 66) 70) u102 102),(R Z5718 u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102),(R (R u70 (R Z296 u66 66) 70) u102 102)⟩,Z1440,(R u113 Z2720 113),(R Z4386 u102 102)⟩,⟨⟨(R u74 Z594 74),(R Z7332 u24 24),(R u74 Z594 74),(R u74 Z594 74)⟩,(R u49 (R u1 Z1679 1) 49),(R u124 (R u108 Z3094 108) 124),Z4740⟩,⟨⟨Z1017,(R Z7576 u24 24),Z1017,Z1017⟩,(R Z2157 u44 44),Z3539,(R Z4970 u102 102)⟩,⟨Z1238,(R u108 Z2478 108),Z3823,Z5463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5488,(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1250 u120 120),(R u49 Z2496 49),Z3831⟩,⟨⟨(R u79 Z331 79),Z5733,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u124 Z1446 124),(R u126 Z2769 126),(R Z4435 u102 102)⟩,⟨⟨(R u74 Z605 74),(R Z7362 u40 40),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1723,(R u124 Z3100 124),Z4750⟩,⟨⟨Z1030,(R (R Z7635 u24 24) u40 40),Z1030,Z1030⟩,(R u74 Z2182 74),Z3566,Z4980⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5535,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1332 u10 10),(R u49 Z2523 49),Z3886⟩,⟨⟨(R Z429 u10 10),(R Z6313 u80 80),(R Z429 u10 10),(R Z429 u10 10)⟩,(R u29 Z1477 29),(R u56 Z2841 56),Z4516⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7423 u24 24) u80 80),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1822,(R Z3260 u125 125),Z4827⟩,⟨⟨(R u93 Z1083 93),(R Z7740 u64 64),(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u108 Z2269 108),Z3633,(R Z5022 u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5593,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1383,Z2575,Z4066⟩,⟨⟨Z528,(R (R Z6781 u24 24) u80 80),Z528,Z528⟩,(R u93 Z1580 93),(R u126 (R u124 Z2985 124) 126),(R Z4595 u102 102)⟩,⟨⟨Z941,(R (R Z7466 u40 40) u80 80),Z941,Z941⟩,(R u45 Z1880 45),Z3351,Z4867⟩,⟨Z1148,(R u45 Z2303 45),Z3708,Z5358⟩⟩,⟨⟨⟨(R Z191 u66 66),Z5658,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1415,(R u113 Z2617 113),Z4318⟩,⟨⟨Z562,(R Z6859 u40 40),Z562,Z562⟩,(R (R Z1632 u24 24) u64 64),Z3038,Z4676⟩,⟨⟨Z991,(R Z7531 u40 40),Z991,Z991⟩,(R u39 Z2003 39),Z3503,Z4952⟩,⟨Z1196,(R u45 (R u39 Z2396 39) 45),Z3761,Z5437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5502,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1254,(R u113 Z2508 113),Z3856⟩,⟨⟨(R Z349 u103 103),Z5746,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u124 Z1454 124),(R u56 (R u39 Z2795 39) 56),Z4452⟩,⟨⟨(R u79 Z767 79),(R Z7398 u80 80),(R u79 Z767 79),(R u79 Z767 79)⟩,(R (R Z1761 u66 66) u102 102),(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126),Z4792⟩,⟨⟨Z1036,(R (R Z7652 u24 24) u40 40),Z1036,Z1036⟩,Z2209,Z3585,Z4991⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5550,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u74 Z1343 74),(R u49 Z2528 49),Z3995⟩,⟨⟨(R u65 Z446 65),(R (R Z6489 u24 24) u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u93 Z1493 93),(R u49 Z2895 49),Z4527⟩,⟨⟨Z883,(R (R (R Z7433 u24 24) u64 64) u80 80),Z883,Z883⟩,(R u108 Z1846 108),(R u126 Z3294 126),Z4833⟩,⟨⟨(R Z1117 u24 24),Z7761,(R Z1117 u24 24),(R Z1117 u24 24)⟩,(R u124 (R u108 Z2278 108) 124),Z3651,Z5041⟩⟩,⟨⟨⟨Z159,Z5603,Z159,Z159⟩,Z1394,(R u49 Z2579 49),(R Z4087 u102 102)⟩,⟨⟨(R Z537 u15 15),(R Z6791 u80 80),(R Z537 u15 15),(R Z537 u15 15)⟩,(R u93 Z1590 93),(R Z3020 u60 60),(R Z4603 u102 102)⟩,⟨⟨Z968,(R Z7481 u80 80),Z968,Z968⟩,(R (R Z1946 u6 6) u40 40),Z3359,(R Z4875 u102 102)⟩,⟨(R Z1170 u24 24),(R u45 Z2312 45),Z3718,Z5372⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z5674 u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,Z1421,(R u124 Z2663 124),Z4352⟩,⟨⟨Z573,(R Z6880 u64 64),Z573,Z573⟩,(R (R Z1653 u80 80) u94 94),(R u124 (R u108 Z3084 108) 124),Z4707⟩,⟨⟨Z998,(R Z7543 u40 40),Z998,Z998⟩,(R (R Z2081 u103 103) u120 120),Z3528,(R Z4957 u102 102)⟩,⟨Z1200,Z2435,Z3765,Z5448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5520,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u93 Z1286 93),(R u113 Z2512 113),Z3868⟩,⟨⟨(R u70 Z380 70),(R Z5806 u102 102),(R u70 Z380 70),(R u70 Z380 70)⟩,Z1460,(R u39 Z2807 39),Z4472⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),(R Z7407 u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,Z1789,(R Z3232 u64 64),Z4807⟩,⟨⟨Z1041,(R Z7674 u24 24),Z1041,Z1041⟩,Z2215,Z3613,Z4997⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5558 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1355 u94 94),(R u113 Z2551 113),Z4008⟩,⟨⟨(R u78 (R u74 Z492 74) 78),(R Z6537 u40 40),(R u78 (R u74 Z492 74) 78),(R u78 (R u74 Z492 74) 78)⟩,(R u29 Z1505 29),(R u113 Z2934 113),Z4534⟩,⟨⟨Z920,(R Z7444 u80 80),Z920,Z920⟩,(R u108 Z1853 108),(R u126 Z3306 126),Z4844⟩,⟨⟨Z1122,Z7789,Z1122,Z1122⟩,(R u124 (R u108 Z2285 108) 124),Z3677,Z5321⟩⟩,⟨⟨⟨Z166,(R Z5619 u102 102),Z166,Z166⟩,Z1406,(R u113 Z2602 113),Z4118⟩,⟨⟨(R u79 Z544 79),(R Z6825 u24 24),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u93 Z1594 93),(R Z3024 u60 60),(R Z4620 u102 102)⟩,⟨⟨Z980,(R Z7493 u40 40),Z980,Z980⟩,(R (R Z1950 u6 6) u40 40),Z3422,Z4893⟩,⟨Z1179,(R u45 Z2331 45),Z3733,Z5418⟩⟩,⟨⟨⟨(R u70 Z276 70),Z5697,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1430,(R u113 Z2713 113),Z4374⟩,⟨⟨(R Z590 u44 44),(R (R Z7299 u40 40) u80 80),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u49 (R u1 Z1669 1) 49),(R u124 (R u108 Z3090 108) 124),Z4737⟩,⟨⟨Z1005,(R Z7563 u64 64),Z1005,Z1005⟩,(R u109 Z2121 109),Z3534,Z4966⟩,⟨Z1232,(R (R Z2459 u40 40) u64 64),Z3797,Z5457⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5526,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1304,(R u113 Z2517 113),Z3882⟩,⟨⟨Z389,Z5989,Z389,Z389⟩,(R u29 Z1473 29),(R Z2835 u120 120),Z4495⟩,⟨⟨Z796,(R (R Z7415 u40 40) u80 80),Z796,Z796⟩,Z1815,Z3237,Z4819⟩,⟨⟨(R u93 Z1070 93),(R Z7697 u40 40),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u108 Z2224 108),Z3617,Z5006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5576,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1370,(R u113 Z2555 113),Z4031⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z6681,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,(R u29 Z1557 29),(R u126 (R u124 Z2973 124) 126),Z4550⟩,⟨⟨(R Z932 u66 66),(R Z7459 u80 80),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u108 Z1862 108),Z3320,Z4853⟩,⟨⟨(R u70 Z1133 70),Z7844,(R u70 Z1133 70),(R u70 Z1133 70)⟩,(R u45 Z2297 45),Z3684,Z5347⟩⟩,⟨⟨⟨Z184,Z5642,Z184,Z184⟩,Z1410,(R u113 Z2613 113),Z4258⟩,⟨⟨(R u79 Z551 79),(R Z6847 u64 64),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1628 u24 24) u64 64),(R u124 Z3031 124),Z4670⟩,⟨⟨Z985,(R (R Z7511 u24 24) u64 64),Z985,Z985⟩,(R (R u39 Z1998 39) u40 40),Z3437,Z4941⟩,⟨Z1184,(R u45 (R u39 Z2384 39) 45),Z3756,Z5426⟩⟩,⟨⟨⟨Z300,(R Z5719 u102 102),Z300,Z300⟩,Z1441,Z2734,Z4402⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z7338 u24 24),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,(R u113 (R u65 Z1695 65) 113),(R u124 (R u108 Z3095 108) 124),(R Z4742 u102 102)⟩,⟨⟨Z1020,Z7584,Z1020,Z1020⟩,(R (R Z2158 u10 10) u44 44),Z3540,Z4973⟩,⟨Z1239,(R (R Z2485 u80 80) u110 110),Z3826,(R Z5474 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5493,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1251 u120 120),(R u49 Z2505 49),Z3832⟩,⟨⟨(R u79 Z334 79),Z5737,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u124 Z1448 124),(R u126 Z2778 126),Z4442⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z7371 u40 40),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,Z1735,(R u45 (R u29 Z3121 29) 45),Z4786⟩,⟨⟨Z1032,(R Z7637 u24 24),Z1032,Z1032⟩,Z2189,Z3575,(R Z4982 u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5536,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1333 u10 10),(R u49 Z2524 49),Z3974⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z6317 u40 40) u80 80),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,(R u29 Z1483 29),(R (R u56 (R (R Z2864 u24 24) u40 40) 56) u64 64),(R Z4518 u102 102)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7426 u24 24) u40 40) u80 80),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1828,(R Z3261 u125 125),(R Z4829 u102 102)⟩,⟨⟨Z1091,(R Z7742 u40 40),Z1091,Z1091⟩,(R u124 (R u108 Z2271 108) 124),Z3642,(R Z5023 u102 102)⟩⟩,⟨⟨⟨Z141,Z5597,Z141,Z141⟩,Z1388,(R u49 Z2576 49),Z4079⟩,⟨⟨(R Z533 u15 15),(R Z6782 u80 80),(R Z533 u15 15),(R Z533 u15 15)⟩,(R u93 Z1581 93),(R u124 Z2987 124),(R Z4596 u102 102)⟩,⟨⟨Z959,(R (R (R Z7467 u40 40) u64 64) u80 80),Z959,Z959⟩,(R u45 (R u39 Z1886 39) 45),Z3352,(R Z4869 u102 102)⟩,⟨Z1160,(R u45 Z2304 45),Z3710,Z5362⟩⟩,⟨⟨⟨(R Z193 u66 66),Z5662,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1416,Z2626,Z4326⟩,⟨⟨Z565,(R (R Z6862 u40 40) u64 64),Z565,Z565⟩,Z1637,Z3043,Z4691⟩,⟨⟨Z992,(R Z7540 u40 40),Z992,Z992⟩,(R (R Z2078 u102 102) u103 103),Z3505,Z4953⟩,⟨Z1197,(R u109 (R u79 Z2412 79) 109),Z3762,Z5438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5510,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u29 Z1255 29),(R u113 Z2509 113),Z3857⟩,⟨⟨Z353,Z5782,Z353,Z353⟩,(R u124 Z1457 124),(R u56 Z2796 56),Z4466⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),(R Z7400 u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,(R Z1762 u66 66),(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126),Z4793⟩,⟨⟨Z1037,(R (R Z7661 u24 24) u40 40),Z1037,Z1037⟩,(R Z2210 u44 44),Z3589,Z4992⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5552 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u74 Z1347 74),(R u49 Z2530 49),Z3998⟩,⟨⟨(R u65 Z447 65),(R (R Z6491 u24 24) u64 64),(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R u49 Z2907 49),Z4528⟩,⟨⟨Z894,(R (R Z7436 u40 40) u80 80),Z894,Z894⟩,(R u108 Z1849 108),(R u124 Z3297 124),Z4837⟩,⟨⟨(R (R Z1118 u6 6) u24 24),(R Z7770 u40 40),(R (R Z1118 u6 6) u24 24),(R (R Z1118 u6 6) u24 24)⟩,(R u124 (R u108 Z2280 108) 124),Z3672,Z5042⟩⟩,⟨⟨⟨Z162,Z5607,Z162,Z162⟩,Z1395,(R u49 Z2589 49),Z4102⟩,⟨⟨(R Z538 u15 15),(R Z6794 u24 24),(R Z538 u15 15),(R Z538 u15 15)⟩,(R u93 (R u79 Z1591 79) 93),(R Z3021 u60 60),(R Z4604 u102 102)⟩,⟨⟨Z969,(R Z7484 u80 80),Z969,Z969⟩,(R (R Z1947 u6 6) u40 40),Z3363,Z4883⟩,⟨(R Z1172 u24 24),(R u109 Z2318 109),Z3719,Z5376⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z5675 u102 102),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,Z1424,(R u124 Z2674 124),Z4366⟩,⟨⟨Z582,(R Z7080 u80 80),Z582,Z582⟩,(R (R Z1655 u80 80) u94 94),(R u124 (R u108 Z3086 108) 124),Z4708⟩,⟨⟨Z999,(R Z7544 u40 40),Z999,Z999⟩,(R (R Z2082 u102 102) u120 120),Z3530,Z4960⟩,⟨Z1228,(R (R (R Z2456 u40 40) u44 44) u64 64),Z3771,Z5449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5521,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1287 93),(R u113 Z2514 113),Z3875⟩,⟨⟨(R u70 Z382 70),(R Z5810 u102 102),(R u70 Z382 70),(R u70 Z382 70)⟩,(R u29 Z1468 29),Z2828,(R Z4479 u102 102)⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z7409 u80 80),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,(R Z1812 u103 103),(R Z3233 u64 64),Z4812⟩,⟨⟨Z1042,(R Z7678 u24 24),Z1042,Z1042⟩,(R u108 Z2219 108),Z3614,Z5001⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5566,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1360,(R u113 Z2552 113),(R Z4015 u102 102)⟩,⟨⟨(R u78 (R u74 Z497 74) 78),(R Z6569 u40 40),(R u78 (R u74 Z497 74) 78),(R u78 (R u74 Z497 74) 78)⟩,Z1553,(R Z2942 u125 125),Z4535⟩,⟨⟨Z924,(R (R Z7445 u40 40) u80 80),Z924,Z924⟩,(R u108 Z1855 108),Z3317,Z4848⟩,⟨⟨(R u70 Z1124 70),(R Z7810 u40 40),(R u70 Z1124 70),(R u70 Z1124 70)⟩,(R u124 (R u108 Z2287 108) 124),Z3679,Z5340⟩⟩,⟨⟨⟨Z167,(R Z5620 u102 102),Z167,Z167⟩,Z1407,(R u113 Z2604 113),Z4119⟩,⟨⟨(R u79 Z545 79),Z6835,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u93 (R u79 Z1595 79) 93),(R u124 Z3028 124),Z4651⟩,⟨⟨Z982,(R Z7501 u24 24),Z982,Z982⟩,(R u39 Z1989 39),Z3427,Z4897⟩,⟨Z1180,(R u45 Z2334 45),Z3735,Z5419⟩⟩,⟨⟨⟨(R u78 (R u70 Z281 70) 78),Z5701,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,(R Z1437 u60 60),(R u113 Z2714 113),Z4378⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z7312 u40 40),(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,(R u49 (R u1 Z1675 1) 49),(R u124 Z3091 124),Z4738⟩,⟨⟨Z1009,(R Z7567 u24 24),Z1009,Z1009⟩,Z2133,Z3536,Z4967⟩,⟨Z1233,(R (R (R Z2460 u40 40) u44 44) u64 64),Z3799,Z5458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5527,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1307,(R u113 Z2519 113),Z3883⟩,⟨⟨(R u70 Z395 70),(R (R Z6301 u24 24) u80 80),(R u70 Z395 70),(R u70 Z395 70)⟩,(R u29 Z1474 29),(R (R Z2836 u103 103) u120 120),Z4496⟩,⟨⟨Z797,(R Z7417 u80 80),Z797,Z797⟩,(R Z1817 u103 103),Z3243,Z4820⟩,⟨⟨(R u93 Z1076 93),(R Z7706 u40 40),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u108 Z2225 108),Z3618,Z5007⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5580,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1375,(R u113 Z2556 113),Z4032⟩,⟨⟨Z512,Z6683,Z512,Z512⟩,(R u29 Z1564 29),(R u124 Z2976 124),Z4552⟩,⟨⟨(R Z933 u66 66),(R (R Z7462 u40 40) u80 80),(R Z933 u66 66),(R Z933 u66 66)⟩,Z1867,Z3333,Z4854⟩,⟨⟨Z1134,Z7846,Z1134,Z1134⟩,(R u45 Z2298 45),Z3686,Z5351⟩⟩,⟨⟨⟨Z186,Z5646,Z186,Z186⟩,Z1411,(R u113 Z2614 113),(R Z4278 u102 102)⟩,⟨⟨(R u79 Z555 79),(R Z6848 u40 40),(R u79 Z555 79),(R u79 Z555 79)⟩,(R Z1629 u64 64),(R u124 Z3032 124),Z4671⟩,⟨⟨Z986,(R Z7514 u40 40),Z986,Z986⟩,(R (R u39 Z1999 39) u40 40),Z3488,Z4946⟩,⟨Z1190,(R u45 Z2385 45),Z3758,Z5430⟩⟩,⟨⟨⟨(R u39 Z310 39),(R Z5720 u102 102),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u124 Z1443 124),(R u56 Z2737 56),Z4403⟩,⟨⟨Z599,(R Z7339 u24 24),Z599,Z599⟩,(R u113 (R u65 Z1701 65) 113),(R u124 Z3096 124),Z4744⟩,⟨⟨Z1021,(R Z7597 u40 40),Z1021,Z1021⟩,(R (R Z2159 u10 10) u44 44),Z3542,Z4974⟩,⟨Z1241,(R u49 Z2490 49),Z3827,(R Z5475 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17190 ok17190)
