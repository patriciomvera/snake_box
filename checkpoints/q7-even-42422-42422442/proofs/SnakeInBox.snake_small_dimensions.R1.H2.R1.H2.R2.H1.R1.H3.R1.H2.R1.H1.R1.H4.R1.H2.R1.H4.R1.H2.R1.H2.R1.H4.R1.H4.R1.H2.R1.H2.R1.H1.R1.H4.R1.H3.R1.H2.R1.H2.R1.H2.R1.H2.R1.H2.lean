import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s14668 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9932505108) (lf 286725) (lf 286725)) (lf 26390829498376) (lf 15906676933) (lf 7822194192156302082076)) (node (node (lf 42333143932939) (lf 8560262117887677497380) (lf 42333143932939) (lf 42333143932939)) (lf 2056381) (lf 3178765) (lf 123156980039752)) (node (lf 14161191059) (lf 3984911095072614285324) (lf 774706001822973982) (lf 1130512368188047382)) (node (lf 119307280490633) (lf 1008925627905638552) (lf 711647911062257680) (lf 76974940848136))) (node (node (node (lf 4630618117) (lf 114360215797796) (lf 4630618117) (lf 4630618117)) (lf 486415151055323148) (lf 7315693613) (lf 117658213777436)) (node (node (lf 702640716170477700) (lf 127555697705008) (lf 702640716170477700) (lf 702640716170477700)) (lf 1614019) (lf 3318163) (lf 117661971939400)) (node (lf 117108525670547) (lf 15034097808) (lf 1008913530458210348) (lf 16846094424)) (node (lf 50579481247756) (lf 6510321749) (lf 7822230214356251344912) (lf 17180983304))) (node (node (node (lf 9597689991) (lf 13154844740) (lf 9597689991) (lf 9597689991)) (lf 401425) (lf 7852564533) (lf 8264952079822667284510)) (node (node (lf 96217938911371) (lf 140750643200068) (lf 96217938911371) (lf 96217938911371)) (lf 117661100425350) (lf 3219847) (lf 1130517864806744072)) (node (lf 1237015) (lf 119311307415701) (lf 123156241842252) (lf 138003205521456)) (node (lf 999903581552459918) (lf 53332488683600) (lf 702645109854011416) (lf 140749837500424))) (node (node (node (lf 84122371432581) (lf 127557308317776) (lf 84122371432581) (lf 84122371432581)) (lf 6936804533563976614036) (lf 140753864687800) (lf 8264952087519248678956)) (node (lf 216182128902242312) (lf 57730333745221) (lf 774702703288090648) (lf 138001058480142)) (node (lf 963857191810515078) (lf 1777753) (lf 684626313297985552) (lf 140750642249755)) (node (lf 1368103) (lf 194620269543458) (lf 1008901984243941400) (lf 118756651761676)))) (node (node (node (node (lf 1204357) (lf 127553281785876) (lf 1204357) (lf 1204357)) (lf 11745468587) (lf 15369543845) (lf 95667981189148)) (node (node (lf 42333143965709) (lf 936849888703545382) (lf 42333143965709) (lf 42333143965709)) (lf 1466539) (lf 3350935) (lf 1008922876441264212)) (node (lf 46730922074131) (lf 614415) (lf 954849988058570782) (lf 16845668388)) (node (lf 972878684850667668) (lf 1827037) (lf 783720902826491920) (lf 8559928836122088685576))) (node (node (node (lf 11074084997) (lf 12349390886) (lf 11074084997) (lf 11074084997)) (lf 1062944631225090188) (lf 15906676909) (lf 1008923974744932380)) (node (node (lf 774704907479523460) (lf 1044942872669356080) (lf 774704907479523460) (lf 774704907479523460)) (lf 1613893) (lf 3309923) (lf 1008922871206674508)) (node (lf 99516071190661) (lf 14295916691) (lf 123156980039747) (lf 2097403)) (node (lf 990878240020267148) (lf 6241820749) (lf 954842291477479440) (lf 7969741112153366380552))) (node (node (node (lf 10134610055) (lf 15570763880) (lf 10134610055) (lf 10134610055)) (lf 16308936883) (lf 16443547829) (lf 954849988058906654)) (node (node (lf 783713206245908618) (lf 7969885260326791331908) (lf 783713206245908618) (lf 783713206245908618)) (lf 48933166964805) (lf 79169669586960) (lf 1130537656016338952)) (node (lf 2080563219) (lf 9002984002601856041108) (lf 117661972848724) (lf 138001864130628)) (node (lf 417827) (lf 123710025179345) (lf 711652308840333336) (lf 8560172030501967134728))) (node (node (node (lf 83572078723204) (lf 17181769832) (lf 83572078723204) (lf 83572078723204)) (lf 9002857885867424645268) (lf 2056427) (lf 1008900880974020652)) (node (lf 114908697059469) (lf 48933703852041) (lf 117657945268248) (lf 16845537300)) (node (lf 48929945346057) (lf 53332287234073) (lf 5829873768000938803216) (lf 1130533262130511942)) (node (lf 126455045701766) (lf 1925351) (lf 117657945341976) (lf 8707836057283482812428)))) (node (node (node (node (lf 1335431) (lf 1044936278552674324) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 127558852591782) (lf 1008901984512376860)) (node (node (lf 81000834017446539126980612) (lf 7969876236634862157862) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12685058221) (lf 3162439) (lf 954862082686812212)) (node (lf 46732801155093) (lf 5436448841) (lf 1008893184392585246) (lf 2056376)) (node (lf 237595) (lf 1827027) (lf 963864887921311760) (lf 91268592222216))) (node (node (node (lf 13221601413) (lf 1507376) (lf 13221601413) (lf 13221601413)) (lf 104465350082726) (lf 17248886993) (lf 8264916051025648255006)) (node (node (lf 2080514063) (lf 140751447654448) (lf 2080514063) (lf 2080514063)) (lf 125358554259650) (lf 3309929) (lf 1130481580922486792)) (node (lf 117108525670533) (lf 1744981) (lf 13086851144) (lf 1130512369261789222)) (node (lf 1302559) (lf 6241755165) (lf 1008885487811264528) (lf 936823494652854280))) (node (node (node (lf 13355901063) (lf 118760409858116) (lf 13355901063) (lf 13355901063)) (lf 64324987297813) (lf 16443580601) (lf 1008923974879150110)) (node (node (lf 26939175854093) (lf 8560262135479863541828) (lf 26939175854093) (lf 26939175854093)) (lf 57729796874311) (lf 954842291477438480) (lf 1130494775330652172)) (node (lf 87421443301511) (lf 122610110881991) (lf 123159664394307) (lf 138004280049768)) (node (lf 1466531) (lf 141302345474265) (lf 774702703623634968) (lf 8560181037701221892104))) (node (node (node (lf 2885804043) (lf 101166076002340) (lf 2885804043) (lf 2885804043)) (lf 12416622745) (lf 2105569) (lf 8265096202707324796972)) (node (lf 936828446616682632) (lf 630859) (lf 711654507528044572) (lf 1130517865612050452)) (node (lf 48380189507592) (lf 119311441764505) (lf 702640711539064848) (lf 1130522267685158992)) (node (lf 7046750245) (lf 7852597349) (lf 6346391615862070296604) (lf 108861181181966)))) (node (node (node (node (lf 1597587) (lf 738672805482364950) (lf 1597587) (lf 1597587)) (lf 59926672416805) (lf 1908965) (lf 954848888547246108)) (node (node (lf 86321394720901) (lf 107764488110128) (lf 86321394720901) (lf 86321394720901)) (lf 565315) (lf 3293523) (lf 1008923976355545140)) (node (lf 86321931657363) (lf 5436416017) (lf 117659287445548) (lf 16845946950)) (node (lf 1302683) (lf 2056403) (lf 117659422294032) (lf 108860778528776))) (node (node (node (lf 4764803079) (lf 14496235568) (lf 4764803079) (lf 4764803079)) (lf 855780147877691534) (lf 17181769936) (lf 954858789118050334)) (node (node (lf 96216999387275) (lf 140753058463792) (lf 96216999387275) (lf 96216999387275)) (lf 1630279) (lf 3277173) (lf 137997836484616)) (node (lf 7822230220957885309074) (lf 64327135043605) (lf 14362894408) (lf 16845832240)) (node (lf 105014031999119) (lf 14832803997) (lf 5829873772398985314328) (lf 882806691161735176))) (node (node (node (lf 40133852274697) (lf 118760544075846) (lf 40133852274697) (lf 40133852274697)) (lf 101716973625493) (lf 17248755897) (lf 117659422523436)) (node (node (lf 26939175837705) (lf 8560262136579375169606) (lf 26939175837705) (lf 26939175837705)) (lf 57729259986953) (lf 1008885487811190800) (lf 1130533258238197772)) (node (lf 118208171532423) (lf 999917878962176150) (lf 6346364587667236257808) (lf 1130522266879852612)) (node (lf 810742502000967812) (lf 1153045214564942040) (lf 810743600639279128) (lf 1153040260990173192))) (node (node (node (lf 7453250302387237781643) (lf 7305793448880598712356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1564861) (lf 3285391) (lf 117659825193012)) (node (lf 1204243) (lf 59928551661581) (lf 954848888547205148) (lf 16845553686)) (node (lf 101715094462601) (lf 15101272277) (lf 8264843985735028801552) (lf 1130531064315183192)) (node (lf 3288637449) (lf 7852564549) (lf 7822131141761518780444) (lf 129751902421006))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 12349243412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1400875) (lf 15906676901) (lf 963864888726618140)) (node (node (lf 24740152582149) (lf 101166210220070) (lf 24740152582149) (lf 24740152582149)) (lf 1564851) (lf 3277077) (lf 14362722380)) (node (lf 7748434236364146507923) (lf 663623) (lf 86866250981406) (lf 1130522263792844822)) (node (lf 119309428007049) (lf 761931) (lf 7822131135164449013776) (lf 78074452492296))) (node (node (node (lf 4630683653) (lf 127554355527716) (lf 4630683653) (lf 4630683653)) (lf 130303739076749) (lf 7315497005) (lf 1008892084881031196)) (node (node (lf 774698310208405636) (lf 17181376560) (lf 774698310208405636) (lf 774698310208405636)) (lf 1630403) (lf 3195235) (lf 1008922871206674504)) (node (lf 86321931657349) (lf 1728595) (lf 98967723868195) (lf 16846225512)) (node (lf 414347110381682700) (lf 6510321741) (lf 963869285967888400) (lf 738665108900970504))) (node (node (node (lf 10134560903) (lf 13289062470) (lf 10134560903) (lf 10134560903)) (lf 434227) (lf 7852433461) (lf 86866519457822)) (node (node (lf 96217938911367) (lf 972891881070067792) (lf 96217938911367) (lf 96217938911367)) (lf 126457193447558) (lf 684626312694005776) (lf 1130522262853320712)) (node (lf 17044108140563) (lf 9003002018649834406084) (lf 123151745384515) (lf 138004279394352)) (node (lf 8191210140077751713934) (lf 6510313560) (lf 963856092365029400) (lf 7305793433487435923464))) (node (node (node (lf 684626317392527492) (lf 17181573200) (lf 684626317392527492) (lf 684626317392527492)) (lf 9002857885867424759956) (lf 134155989614776) (lf 94563100852268)) (node (lf 360314359609671688) (lf 48933166948361) (lf 83567716098072) (lf 1130512367651176462)) (node (lf 1253401) (lf 53332287332425) (lf 7822104113566684741648) (lf 1130517868967493702)) (node (lf 319495) (lf 1892581) (lf 8264952076524132401176) (lf 17181016076)))) (node (node (node (node (lf 1597573) (lf 882806691967041556) (lf 1597573) (lf 1597573)) (lf 11611234443) (lf 15638257863) (lf 95667981221916)) (node (node (lf 42334217707533) (lf 972878685722574886) (lf 42334217707533) (lf 42334217707533)) (lf 2056371) (lf 3178821) (lf 123159665033312)) (node (lf 29139004465171) (lf 581647) (lf 954849988058832926) (lf 16845684774)) (node (lf 7969822186296669536392) (lf 1810643) (lf 6641602564839673528336) (lf 81372987424776))) (node (node (node (lf 13221568645) (lf 114360350015526) (lf 13221568645) (lf 13221568645)) (lf 1062952877763674252) (lf 17248919785) (lf 774706002158518302)) (node (node (lf 1171471) (lf 1044943972181000240) (lf 1171471) (lf 1171471)) (lf 46734412161093) (lf 3342691) (lf 123159664394316)) (node (lf 117108257235077) (lf 16309215443) (lf 1008905279020490804) (lf 137999849750566)) (node (lf 990895282651873428) (lf 761941) (lf 1008885487811231760) (lf 101164196954120))) (node (node (node (lf 11208351879) (lf 2097336) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 16443416757) (lf 117658347995166)) (node (node (lf 783713206245908614) (lf 8560181070686570725444) (lf 783713206245908614) (lf 783713206245908614)) (lf 57729259987013) (lf 107212047974416) (lf 140746615382024)) (node (lf 2080563207) (lf 9003002017000365523092) (lf 1008922871206674499) (lf 138001998348358)) (node (lf 1351843) (lf 141302345490649) (lf 7822131139562495524888) (lf 1153029265873731592))) (node (node (node (lf 83572548509830) (lf 747687701318516772) (lf 83572548509830) (lf 83572548509830)) (lf 417815) (lf 950380) (lf 954857684640301100)) (node (lf 114908697059465) (lf 57729796874249) (lf 1008889885857439768) (lf 138001058529300)) (node (lf 48929945329673) (lf 1549287205720621080) (lf 6346382602065745772560) (lf 1130537660177088582)) (node (lf 1035923583015338118) (lf 1990887) (lf 1008889885857775640) (lf 9529851918)))) (node (node (node (node (lf 1597575) (lf 10066722838) (lf 1597575) (lf 1597575)) (lf 24741897609229) (lf 1908841) (lf 810733699934355484)) (node (node (lf 86321394720907) (lf 8560172046994641551398) (lf 86321394720907) (lf 86321394720907)) (lf 12685058205) (lf 3211591) (lf 117659824390196)) (node (lf 29139004465157) (lf 6510223437) (lf 107213927022636) (lf 13154607172)) (node (lf 253979) (lf 1827019) (lf 8264916043329066860560) (lf 9127198728))) (node (node (node (lf 11074183301) (lf 13153894448) (lf 11074183301) (lf 11074183301)) (lf 96218677297294) (lf 17181802728) (lf 810743601041932318)) (node (node (lf 2080497675) (lf 1044953867785797680) (lf 2080497675) (lf 2080497675)) (lf 116561454579844) (lf 3244397) (lf 1130485978969063432)) (node (lf 117110136348821) (lf 64327403610181) (lf 116553870278723) (lf 1130522264866586662)) (node (lf 17044175241230) (lf 761885) (lf 963886878154194960) (lf 972852292208689160))) (node (node (node (lf 13356032135) (lf 127556503011396) (lf 13356032135) (lf 13356032135)) (lf 29140413874196) (lf 16443449529) (lf 810743601981456428)) (node (node (lf 26939175854089) (lf 1153040265016705092) (lf 26939175854089) (lf 26939175854089)) (lf 44535120453641) (lf 117657408135184) (lf 137998104920076)) (node (lf 118208171548823) (lf 119311441649815) (lf 123159665205344) (lf 138005085356148)) (node (lf 3557138469) (lf 141302345474257) (lf 774702703892070424) (lf 7969930263337716285448))) (node (node (node (lf 9597722763) (lf 972867685371478052) (lf 9597722763) (lf 9597722763)) (lf 12416614552) (lf 3162371) (lf 1008923975818674220)) (node (lf 114358941237388) (lf 128656485138570) (lf 85766739353628) (lf 1130522263658627092)) (node (lf 84122774184073) (lf 15101272279) (lf 702640711807500304) (lf 1130531063778312272)) (node (lf 3288653833) (lf 7047258181) (lf 783713207050289180) (lf 114358739402766)))) (node (node (node (node (lf 7158066364012550996100) (lf 91270471270436) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 59926672416781) (lf 1126029664986939562) (lf 117658213744668)) (node (node (lf 95117487743109) (lf 108863999754288) (lf 95117487743109) (lf 95117487743109)) (lf 581699) (lf 3342675) (lf 116553870311496)) (node (lf 99516071190675) (lf 6510223377) (lf 117660831809580) (lf 13959913552)) (node (lf 1269907) (lf 2056395) (lf 1008901983707070480) (lf 114358336749576))) (node (node (node (lf 1543626759) (lf 15570108464) (lf 1543626759) (lf 1543626759)) (lf 401453) (lf 140753327947984) (lf 117659422408734)) (node (node (lf 87420906365063) (lf 936856486981271620) (lf 87420906365063) (lf 87420906365063)) (lf 1468213065706651654) (lf 3309941) (lf 138001058430984)) (node (lf 7822230218758660702340) (lf 3394597273064513765396) (lf 123158389325896) (lf 138001863180336)) (node (lf 855771350710796430) (lf 15101321431) (lf 6346382606463792283672) (lf 936849886690279432))) (node (node (node (lf 4899086345) (lf 127556637229126) (lf 4899086345) (lf 4899086345)) (lf 134702591025317) (lf 15638143161) (lf 1008901985586118700)) (node (node (lf 44531361882121) (lf 1153040265150922822) (lf 44531361882121) (lf 44531361882121)) (lf 48933703852101) (lf 1008913528579162128) (lf 10403037198)) (node (lf 711652314142883974) (lf 972895731106496662) (lf 783709907710050320) (lf 1130531062973005892)) (node (lf 1026919682631049378) (lf 1153045214564942032) (lf 95667712753688) (lf 78074720927756))) (node (node (node (lf 1155085) (lf 7969876235535350530084) (lf 1155085) (lf 1155085)) (lf 1548467) (lf 3293443) (lf 1008905284255219764)) (node (lf 1543675923) (lf 3394561239868911419404) (lf 117658213703708) (lf 1130494776001740822)) (node (lf 119307280507017) (lf 123709622493337) (lf 6346391609265000529936) (lf 1130537661385048152)) (node (lf 7046832165) (lf 15638241477) (lf 8264852999531353325596) (lf 17181032462))))) (node (node (node (node (node (lf 1106053) (lf 114359142055956) (lf 1106053) (lf 1106053)) (lf 3020251147) (lf 16443547845) (lf 8264916049926136627228)) (node (node (lf 42332338626565) (lf 972868784883105830) (lf 42332338626565) (lf 42332338626565)) (lf 1564843) (lf 3244331) (lf 123156980039756)) (node (lf 1220629) (lf 5436399631) (lf 107212987498526) (lf 1130531059885998102)) (node (lf 828746454143238280) (lf 761883) (lf 963857191339802640) (lf 7231763262812585050120))) (node (node (node (lf 9463472261) (lf 17181212708) (lf 9463472261) (lf 9463472261)) (lf 846771849111306380) (lf 1639370194458083372) (lf 963886878959501340)) (node (node (lf 774704907479523466) (lf 936856480001851440) (lf 774704907479523466) (lf 774704907479523466)) (lf 1663171) (lf 3228003) (lf 123159664394312)) (node (lf 99516339658901) (lf 1522262859110170642) (lf 116559910174787) (lf 16846323828)) (node (lf 103914386137229) (lf 794717) (lf 8264952072126085890064) (lf 7969732104954111623176))) (node (node (node (lf 11208302727) (lf 13960151120) (lf 11208302727) (lf 11208302727)) (lf 3557187603) (lf 1675403389523623988) (lf 954849988058873886)) (node (node (lf 711647915559436422) (lf 1044949475108126800) (lf 711647915559436422) (lf 711647915559436422)) (lf 1035945575395639430) (lf 711647908310794256) (lf 1130531058946473992)) (node (lf 1677910035) (lf 8117540287063797563540) (lf 123158389325900) (lf 138005084799024)) (node (lf 319523) (lf 6510313552) (lf 8264843990133075312664) (lf 7674728314962298044424))) (node (node (node (lf 684626317392527492) (lf 127557845188696) (lf 684626317392527492) (lf 684626317392527492)) (lf 9002839869819446395028) (lf 140753059381432) (lf 954857684640268332)) (node (lf 360314359609655304) (lf 57729259970569) (lf 83567984533528) (lf 1130531059349127182)) (node (lf 13745439023113) (lf 53332287332377) (lf 963853892804870160) (lf 1130522267014070342)) (node (lf 95668720124038) (lf 1925349) (lf 83567984574488) (lf 972854491231944716)))) (node (node (node (node (lf 1138823) (lf 891813891221798932) (lf 1138823) (lf 1138823)) (lf 15772000427) (lf 15638257831) (lf 954858788983832604)) (node (node (lf 42333143932933) (lf 1044936279760633894) (lf 42333143932933) (lf 42333143932933)) (lf 2056363) (lf 3195205) (lf 98961147363380)) (node (lf 29139004497941) (lf 43985431740430) (lf 117658347921438) (lf 2056240)) (node (lf 972878684850667656) (lf 1810635) (lf 774698305577123856) (lf 82472499068936))) (node (node (node (lf 10000375941) (lf 127554489745446) (lf 10000375941) (lf 10000375941)) (lf 8707709974640019669132) (lf 15906709713) (lf 774706002426953758)) (node (node (lf 1140973579) (lf 140750776483888) (lf 1140973579) (lf 1140973579)) (lf 97926681079912863791333380) (lf 3178857) (lf 1008923978503028820)) (node (lf 117110136316053) (lf 14430134419) (lf 5100863523) (lf 138001058676774)) (node (lf 990895282651873420) (lf 6241820701) (lf 954842291477512208) (lf 882780298319101960))) (node (node (node (lf 13355835527) (lf 108864805060676) (lf 13355835527) (lf 13355835527)) (lf 64324987412517) (lf 1103514964915290292) (lf 1008893184392658974)) (node (node (lf 1187857) (lf 7969930296323065118788) (lf 1187857) (lf 1187857)) (lf 40136939708425) (lf 79169937760272) (lf 140754333794312)) (node (lf 87421443301523) (lf 9003002018649834291348) (lf 1008922877850550356) (lf 138002669437008)) (node (lf 1368227) (lf 141302345490641) (lf 963857191876673560) (lf 7674737322161552801800))) (node (node (node (lf 83572548509828) (lf 828753601907441700) (lf 83572548509828) (lf 83572548509828)) (lf 319511) (lf 950364) (lf 117659287519276)) (node (lf 114908697043081) (lf 57730333745161) (lf 1008889885857701912) (lf 1130511268542185492)) (node (lf 13745371906056) (lf 123709622509781) (lf 783712106733338640) (lf 140750776483867)) (node (lf 3288653861) (lf 1892547) (lf 8265096191712208519192) (lf 12349194254)))) (node (node (node (node (lf 1204363) (lf 12349259798) (lf 1204363) (lf 1204363)) (lf 59926403964941) (lf 197919140249672) (lf 8264952078723155656732)) (node (node (lf 95117487743115) (lf 7969930279830390702118) (lf 95117487743115) (lf 95117487743115)) (lf 12684992669) (lf 3260743) (lf 1008905279020564532)) (node (lf 46732801187861) (lf 5436448785) (lf 107213927055404) (lf 16845930564)) (node (lf 221203) (lf 2056415) (lf 95667175882768) (lf 12349145096))) (node (node (node (lf 13221666949) (lf 13288128560) (lf 13221666949) (lf 13221666949)) (lf 104465350082702) (lf 15839592656) (lf 95668115406878)) (node (node (lf 2080497671) (lf 1062968266563715120) (lf 2080497671) (lf 2080497671)) (lf 125357547602052) (lf 3309933) (lf 16845438984)) (node (lf 117110136283269) (lf 48933972254741) (lf 116561319460936) (lf 1130531060959739942)) (node (lf 2080587798) (lf 15101305045) (lf 8265096187314162008080) (lf 1044909887320358920))) (node (node (node (lf 1122313) (lf 17181474884) (lf 1122313) (lf 1122313)) (lf 63775231590420) (lf 17248887001) (lf 95669054930988)) (node (node (lf 44531361898505) (lf 7969930297422576746566) (lf 44531361898505) (lf 44531361898505)) (lf 57730333745223) (lf 117657408397328) (lf 1130512367516958732)) (node (lf 118207768879239) (lf 999917878962176198) (lf 5756068777307456864272) (lf 1130512371275055172)) (node (lf 99517413499013) (lf 141302345441489) (lf 963864888458182680) (lf 8560226073697495678984))) (node (node (node (lf 13624254603) (lf 1044925280483147812) (lf 13624254603) (lf 13624254603)) (lf 417835) (lf 3227907) (lf 98967724032052)) (node (lf 114358941237384) (lf 44535388872717) (lf 107212853280796) (lf 1130531059751780372)) (node (lf 101715094462613) (lf 123709622509721) (lf 7822122127965194256400) (lf 1130537660848177232)) (node (lf 7046832167) (lf 7852630117) (lf 711654507863588892) (lf 118756785979406)))) (node (node (node (node (lf 4630585349) (lf 11006246948) (lf 4630585349) (lf 4630585349)) (lf 59926403915789) (lf 1941613) (lf 1008892084880998428)) (node (node (lf 95118293082253) (lf 114361557975088) (lf 95118293082253) (lf 95118293082253)) (lf 614467) (lf 3211609) (lf 14361919560)) (node (lf 117108257235091) (lf 53331750395977) (lf 1008900880973791267) (lf 16846028880)) (node (lf 1269899) (lf 9224371956932425629850) (lf 810727102596153360) (lf 118756383326216))) (node (node (node (lf 2617368583) (lf 15838576688) (lf 2617368583) (lf 2617368583)) (lf 3288702993) (lf 1126034063570387122) (lf 1008901984646594590)) (node (node (lf 96216999387271) (lf 972885284000301124) (lf 96216999387271) (lf 96216999387271)) (lf 127008023044231) (lf 3252619) (lf 1130511267736879112)) (node (lf 7822230220957683957892) (lf 117112149942421) (lf 116553870311491) (lf 138001997414448)) (node (lf 999886538786652302) (lf 15101321375) (lf 783712107270209560) (lf 1044936277747367944))) (node (node (node (lf 4899151881) (lf 17181491270) (lf 4899151881) (lf 4899151881)) (lf 134702591025301) (lf 140753864818904) (lf 810742495758942252)) (node (node (lf 44533509398541) (lf 8560262142076933308496) (lf 44533509398541) (lf 44533509398541)) (lf 57729796874309) (lf 702645109250031640) (lf 16845488142)) (node (lf 7895918115861830975622) (lf 999917878962077846) (lf 6641512492847125954576) (lf 1130533261996294212)) (node (lf 1026915284114751620) (lf 1153045214564909264) (lf 95667712786456) (lf 9395634188))) (node (node (node (lf 15944059559947) (lf 8560172045895129923620) (lf 15944059559947) (lf 15944059559947)) (lf 1548459) (lf 3318163) (lf 11677565000)) (node (lf 5570224147) (lf 3984857050227617071116) (lf 1008892084880957468) (lf 137998776008726)) (node (lf 119309428007063) (lf 14564368537) (lf 783713206244982800) (lf 1130533264412213352)) (node (lf 7046733833) (lf 15638241445) (lf 783720903631798300) (lf 7969732108252646506510))))) (node (node (node (node (node (lf 1138821) (lf 118757188632596) (lf 1138821) (lf 1138821)) (lf 1342096881098178570) (lf 16443547813) (lf 810743600907714588)) (node (node (lf 24740957921293) (lf 1044926379994775590) (lf 24740957921293) (lf 24740957921293)) (lf 2056383) (lf 3326251) (lf 117661972676692)) (node (lf 29138736029715) (lf 663567) (lf 86866519416862) (lf 1130537656955863062)) (node (lf 972861642219094152) (lf 50583038410778) (lf 8264852992934283558928) (lf 7969633025762309292040))) (node (node (node (lf 10000343173) (lf 11140464678) (lf 10000343173) (lf 10000343173)) (lf 1062952877763674276) (lf 15906726061) (lf 8265096193911231774748)) (node (node (lf 774704907278172292) (lf 972885277557686320) (lf 774704907278172292) (lf 774704907278172292)) (lf 1728707) (lf 3260771) (lf 117661971939404)) (node (lf 117108525703317) (lf 14430150867) (lf 123156980039715) (lf 2097307)) (node (lf 846763051944411276) (lf 6510321693) (lf 79169938063376) (lf 747672308155727880))) (node (node (node (lf 13355786375) (lf 14497022040) (lf 13355786375) (lf 13355786375)) (lf 12148170899) (lf 16443662517) (lf 1008893184392626206)) (node (node (lf 783705509597364358) (lf 7674737355146901635140) (lf 783705509597364358) (lf 783705509597364358)) (lf 44535120453701) (lf 711647910458277904) (lf 1130533257969762312)) (node (lf 2080579607) (lf 9003002018649834406036) (lf 117661971939395) (lf 17181925424)) (node (lf 352291) (lf 6510280784) (lf 783713206781853720) (lf 7969876220142187741192))) (node (node (node (lf 79174032212100) (lf 17181638744) (lf 79174032212100) (lf 79174032212100)) (lf 9002857884217955877012) (lf 2056435) (lf 117659287486508)) (node (lf 79724190736521) (lf 57730333810761) (lf 954846689523949592) (lf 1130533258372415502)) (node (lf 48929945346069) (lf 48933972287513) (lf 8264825971336519286800) (lf 1130531063107223622)) (node (lf 126455515504802) (lf 1876163) (lf 1008889885857742872) (lf 8560262104693537964044)))) (node (node (node (node (lf 1204359) (lf 972878684514615316) (lf 1204359) (lf 1204359)) (lf 11745452171) (lf 15503777959) (lf 117659422392348)) (node (node (lf 42334217805837) (lf 140749837746214) (lf 42334217805837) (lf 42334217805837)) (lf 2056347) (lf 3293509) (lf 1008905279020531764)) (node (lf 46731190542357) (lf 1712209) (lf 1008893184392323102) (lf 1507483)) (node (lf 972878684850651272) (lf 2056413) (lf 7822194185559232315408) (lf 90169080578056))) (node (node (node (lf 11074117765) (lf 17181229094) (lf 11074117765) (lf 11074117765)) (lf 1062952877763625100) (lf 17248919761) (lf 7822194193255813709854)) (node (node (lf 1140973575) (lf 972891874627551280) (lf 1140973575) (lf 1140973575)) (lf 97926681115941660810297348) (lf 3211625) (lf 698136016694919176)) (node (lf 99516339626117) (lf 8929188018558074372242) (lf 5100863555) (lf 1130511269750145062)) (node (lf 8117414155484147122316) (lf 761933) (lf 117657408471056) (lf 891787497708060680))) (node (node (node (lf 11208417415) (lf 114362363281476) (lf 11208417415) (lf 11208417415)) (lf 64324987412501) (lf 16443580633) (lf 8265096195010743402526)) (node (node (lf 9346855575561) (lf 8560226106682844512324) (lf 9346855575561) (lf 9346855575561)) (lf 48933703852103) (lf 79169938022416) (lf 16845471756)) (node (lf 118207768879251) (lf 119311441748167) (lf 123159664394275) (lf 138003206307928)) (node (lf 1400995) (lf 123709890961617) (lf 8264852997332330070040) (lf 7969885227341442498568))) (node (node (node (lf 1006739467) (lf 7969741127546529169444) (lf 1006739467) (lf 1006739467)) (lf 3355754518) (lf 884828) (lf 1008900880974053420)) (node (lf 79724123619464) (lf 3837283095438648967176) (lf 1008913529116033048) (lf 1130512368053829652)) (node (lf 48380189523988) (lf 14564384981) (lf 6641530507245635469328) (lf 140754334302278)) (node (lf 2617548809) (lf 8929278100447367282850) (lf 1008923974476496920) (lf 107761669537806)))) (node (node (node (node (lf 1597579) (lf 118757322850326) (lf 1597579) (lf 1597579)) (lf 26941055082509) (lf 1908967) (lf 85767007830044)) (node (node (lf 95118293049483) (lf 8560262118987189125158) (lf 95118293049483) (lf 95118293049483)) (lf 12819226783) (lf 3293511) (lf 8265096207105371308084)) (node (lf 83418980840614172431630340) (lf 6510223433) (lf 954870334929666092) (lf 13288824902)) (node (lf 1286299) (lf 1728715) (lf 954858788178526224) (lf 107761266884616))) (node (node (node (lf 13221798021) (lf 13959299120) (lf 13221798021) (lf 13221798021)) (lf 104465350049934) (lf 17181802704) (lf 95668115439646)) (node (node (lf 87420906365067) (lf 140751984590896) (lf 87420906365067) (lf 87420906365067)) (lf 1026937276495052932) (lf 3285391) (lf 1130494775062216712)) (node (lf 7822122132367603810436) (lf 64327403610133) (lf 14361886787) (lf 1130537658029604902)) (node (lf 2080587790) (lf 15101304989) (lf 1008923973939626000) (lf 140746615554056))) (node (node (node (lf 1677860873) (lf 114362497499206) (lf 1677860873) (lf 1677860873)) (lf 101716973740181) (lf 17248886969) (lf 954858790057574444)) (node (node (lf 44533509398543) (lf 8560226107782356140102) (lf 44533509398543) (lf 44533509398543)) (lf 48933166964745) (lf 1008885487810928656) (lf 1130531059214909452)) (node (lf 118208171532435) (lf 8191327264458147414166) (lf 5829855753602429288464) (lf 1130517868833275972)) (node (lf 125906229502117) (lf 1013431976714764496) (lf 8264916047727113371672) (lf 8560262102494514708488))) (node (node (node (lf 13624270987) (lf 1044936279626416164) (lf 13624270987) (lf 13624270987)) (lf 3355787290) (lf 3260675) (lf 98967724064820)) (node (lf 114358941221000) (lf 59928820162573) (lf 85767007789084) (lf 1130537656821645332)) (node (lf 119307280507029) (lf 14564384921) (lf 963856091828158480) (lf 140754334384208)) (node (lf 7046750217) (lf 7315693637) (lf 711654508132024348) (lf 127552879132686)))) (node (node (node (node (lf 1409392645) (lf 12349374500) (lf 1409392645) (lf 1409392645)) (lf 486415151055323172) (lf 7315693645) (lf 954848888547278876)) (node (node (lf 95118293049477) (lf 118759604551728) (lf 95118293049477) (lf 95118293049477)) (lf 680003) (lf 3277145) (lf 123151745384520)) (node (lf 99516339626131) (lf 15101206673) (lf 1008900880973979692) (lf 14496784472)) (node (lf 50579481247764) (lf 1810525) (lf 810727102864588816) (lf 127552476479496))) (node (node (node (lf 4764917767) (lf 2097200) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 2007157) (lf 810734799445983262)) (node (node (lf 96217938927759) (lf 1044942878038360132) (lf 96217938927759) (lf 96217938927759)) (lf 126458200121538) (lf 3187075) (lf 1130512367248523272)) (node (lf 7822230220957885309060) (lf 134704738771141) (lf 14361919555) (lf 138002668585008)) (node (lf 999903581552459926) (lf 14967038111) (lf 702645109585575960) (lf 1098979473275912200))) (node (node (node (lf 84122371432583) (lf 118761215164496) (lf 84122371432583) (lf 84122371432583)) (lf 134702322458773) (lf 140753864818872) (lf 963869287846936620)) (node (node (lf 44533509398537) (lf 8707908156658962727000) (lf 44533509398537) (lf 44533509398537)) (lf 44535120437257) (lf 711652308504789016) (lf 1130494775464869902)) (node (lf 963853893275631750) (lf 999917328870719638) (lf 684626313029550096) (lf 1130537660042870852)) (node (lf 1026919682161262724) (lf 1153045214430691536) (lf 117659422359576) (lf 114358605185036))) (node (node (node (lf 24740152582155) (lf 7969885242734605287460) (lf 24740152582155) (lf 24740152582155)) (lf 1548443) (lf 3326211) (lf 14362722376)) (node (lf 10134659219) (lf 3984911093423145517068) (lf 1008913529384468508) (lf 1130511268676403222)) (node (lf 101715094446217) (lf 15101272217) (lf 711647910793822224) (lf 1130537662458789992)) (node (lf 7046832137) (lf 16443613413) (lf 774704902646890524) (lf 82473304375316))))))
set_option maxRecDepth 524288 in
private def p14668 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6f24ebc3bf02a606fa1cbc39707260d624e7c371139d275604381a093a701ec05580f2846f0dcc4cd4233846e0a1411949d1824e25024e2c2931389273e0938344939b0edc47949cb88e20f624e4c32d0205271e02581e4938b04940d3499d820a26724e1c3af08dd076e20181da931b0ed44c649c1875e24624dfc37f07b126f623d849a937710a421383ee9373110c23649b7852a02740d381190246017c25c89a49367026c4d949b586fe266a4d9c095003526c618f80f6933711c44cd49af825a0d1a4d6c405056926a614a89a893570ca4081488783de221a4d4c3b7130d269604e81a70456089409189a4934f08944d2c40303bd268e1d989a1883a11ba4cfc32706ad267621f826293370c7c1ee499987760dd41ec4991852e264212ac2430886045412a4997821a067a4cac13311c5264e1dd837307b126361dd898c834704540d1498f86f2263a4c8c0bf0951263e1da83d8931b0db41ec498b881a079a4c4c2f30739261e04e81ac930b00cc0ec498387fa076a4c0c1db03b20f8c00281ea92ff0edc0d6497d87fa25ee01481dc91df0124477494f8672253a4bcc02f03b9097e019840704be077a204c03105650d46204835092ef03fc12c813a86a300dc15b434f86a20d3c1ce4341868223924bac25903bd25ce028819c92e3102c134491d808a01a20bdc17b123925be014893492db101c0ef496b87120d624b4c3e31219259e14888fa92cb053c0814963808605e40344961866a0aba4afc44b0691257620481de92b70a141154495881207721b5c36b09292566021817900c5255e01481d892ab011c0334953802a057a01fc03f0575254613e81ac897f008425f494f87f20aba49bc02b12370fec15a4877848e040a436c87710da07d443848f9877a06f243fc047121d21e602384a4897f0bd448d44bd88020ad2255c093003512a61de88ec894f0edc0d44483890621fc163887a89070b6c16788788007120c00144a588160b1209fc3a7027d067e0c8819e836f064c0db41a1832206820d1c191034506ce0c981b289430a5c47c448985c224da23bc48908ed11fe244847e890b1284242447b894211ea103c4bd040d11ce25f847287c312ac1f0449b89520f8224cc4a707c1121e25283e0864b126c192448589320c92103c485040d11de2438206800711dc001447588ea000a239c473000511ee23d800288ff11fc0014941832e2502493c3b7124d0f5e1b683d6922f0b5c2604269854609a2054c19901512396150891685830144160449f8542127a0cdc19711c9040e0cd8102887b119c21e41e7839a079a179c2a505e5069e0cb81a68353065c0d441af832e06ba0efc1cb03bd076e0e581da83bb072c0ee41e5839a0792159c2a10565106e234841a865f0a9c19741d9839607620dec1990379070e0cc81c2837706640dd42b585420ad2158c2a105612416029890492270a84489448f829a006a117c3f3091e24da114c22904fa08ba49bc023126d24fe200893e89630e2c1aa448f8962123a4a6c063000e031a49bc29907e624da157c299055d252e03a839c9293102c161c2a3008e0b0a4a3c3f90672111210dc21b07ee0be421241818302009c034494587f60d0449e49438302009c032434d82e601a21a4c34907160d3215bc2a1056d25061dc81a8927f0a8401882b4898300e415d44a38982128c1f0447d88fa123a00ec299003a0aba49ec2a112790d7600e835c927b00d415b493b881a07a215dc29b0575125e24b84b1882a1284258435d85320fe419982ae86b70d6c1c8835c9217014c4854939864e0d6249bc335055d0cfe202833f1241032e15080ca926b05ec499c04300d10576002815c857f0a8c15f4269809a0b0a132c26904f609921ebc3b507760f5a498c153077e0d62497c12707720d1a13fc1cb005e07620e0c27f04f20ef40e0492d88e20f72495c08b0c4524a607f813a87bf01cc05143dd87be0e241ee41ad832e06b2493c3bd07ad249603980a0924701cc06244b9839e082c00d401180220fba25bc4b709712486150802b056d0ab614c82ac892312fc248491f923e248441681ed104524860fd81f51035247e40e883b03e2209a48ec04300c9246e14c83f305ba0ab2054c153077e070a052c0a5000e02a20dac193028e06d248cc42308dd0c061d283c4837f06640df42fd85fa0e0c18043c187420d8c1e0413f83220f0c19b819e827304e4004813e80db072c014840704b6077a035c06d000a01aa48bc035056524561968358893f0fec15841e9839a07a223cc03502750dae23c849f06d50b0615182c089770824112447d88fa12ea489c409006e0ad2488c4a1091d0b061a982c0833b102c4864079833a01e2487c2a30581243615182c292170a8c20782c283d707340f548e5876e2392484c295035504860988121003504ae08e812b0035241e104823483570ee40d542c585460b12482c1cd081e07aa241c4b7090512ce25e84b2891b1304246449d86d61234260849c92070824118490180f6107447d48ff80ae1e4a47ec289047123ee104822a91f3030c0e048f7854a0a9c1ce48f583220ecc0cf48f38526049447148f1876611b2065c405056d0326064800d019523be07f801a91db06640e048eb864e0d1a474c07b0455239e148822691cb0a540d641ab832e049c0d548e3832e06aa470c1930369) (q (ReplayFast.packedGroup 6 0x3400280a682370d8c2a440d78236035a06fc99d13d60a2447440d3881e0fba051c0a301a61e0c06f87f2858b1e943e387a90fad04de1f182c48203040409b4a178522089c50b822a8e5707dc395497b92f61ce20fcc1f9113d28563c9883b03ee209a466c2e5119925ee35d81ff0ea1232650a88e28f4b1e9446882cd11b11ea616587ce8f4b0b6417288c88d370d9434d457b82820d6a06bc32d01ad10164e0857a84cb244c15888e5080a099206dc3fb056d036606c80da83f307e43d481ed0f4907e60fc81f310dd25960a088e081ab0354053479b880625ea06bc24712c9034e05180d301ae1e6a529c2410b2928460168a1091ab235446e82d90fa5294620082b08fd7009c50880688fbf011c06ec02900cd028e3f580a3106d036606e87df01b21e6a06ec0dd01be1e0206dc83701b61e4a527c04701e91626120858883170124020818a949b09042be421d916a1f9410e887294970e2c0814589847616224a9c00d12a529261dc8986947f27ac08b807b147d25861dc8960948f0ee41a24a45813e048c0d34a23800e288a062c007000a03121d6c02900c5068e1d681a294870794502804f030928ee0c881930bf50ffe1ff844c93e70ee414a809f13e509360868a3a84430efc49c420583a6207203fc20500fe088210fc277049a087a520c1df0451094612888f4947f10741144a3d848609ba51bc8f511e2041451b4a3b8222189a51cc40b07dd28de21f89ce946b042c089847e92570894201892a9457082447d802f844e00bc50dc3fd03bd24ae01481de920310fc230425184a223c2409c115033d15161d989eb120211ba28ec03712b9080e1018276847b0024007806281ab00bc0168260814703543c94085810a204c05140cf800a04da042c00d000a028a02dc0851436016c4e080cf0a3a08f40668293146a09043c940858482286c02d823d0a3a0a5c4fe8a2b0c520efc47680ab01c60c6430e405b80b6286c120892b010a15140844a35852e282c0618043037528ce516802904c1147628e8a0114072704326451d80b62804318410981ca0c1c07040cf80ae17aa042c05b0bae19bc02d851d0a3e0a4c1d7831508de11b407280e307ea01ec042806f015e126c501847b019e04243384a31815608ca0e7c1cf039a08c2516c261145a0772510c26b11c108f602d8a1b047a2882517c79f0f2207c43c74a23800a031a510c0cd1442288a2a2c5450c0a02243374a2b80ae17124bcc0cd144524ae02b85d68a8b021c49545418a82151400d416d88960ee45154145945a25e413040cf815e033c23d814502d928b6130840704c528ae09989cf86de23aa443c399071e0d1243ac795105207dc424423d847a196a3d1c7a310ea221c3da47a38f4607dc0fe886a8f4f0eb4087819e8f471e8c0f887a688eb0a440ea89ce888f105c232443d8656111c21e4207840e11d2514c37706b5289e0df804911d92896148812f013e069a505c063004a009c0d3415b8086056a012c02500c92536020894c940f010c0af49cf804a0892409c00902bd200602281e880b709040668a1b144a281c104829100b6015c4ca8831107e1e4c4e7825908b2075440088131071273e113841d141611ba02dc05b0bd60ebc237841d12ce01ec4e74a038772280a503c241140d0bde1d782f708dd28961208a07019a286c50c85c500ae288e0358792940f20fc4188a1b08ae116406688390bc2015c503879303c2247c12c81d51002204e4ac81671025288602b805b80b6179a50fc44b025a0992116c2850459286e1388a1a943b016c3db4a0d80620d120e8c1d11419286e120883094330ecc4f5846f00f610744b3448f82a2123a224c04100cd075e0eb844904c926ae0a689aa925f0dc4193892e9427030c5094a1783aa249250ac11f025e006a509c0c10035284608d801a887b092421e447d88fa253a507c3af0766188a506c2470035282e1d783ab0d511f7611887dd046920ae430882103e220aa3eec04b03d10f7e0d688e3005a0f7a06dc0db0fb928260eb8228940f1e4c4138a05808a0792501c133035d27d61dc89f4940302c40db4995852626524ffc12d069127f61d989d493f70a4c47149cf862a03924dbc9f1136d257e0cb895e92c30c9c4e7402380462582242c29f09090c9614f832488ef071c23b4207838e081a4fcc04713c926e61d589b886bb0b8c1ae494f8046253a4c3c295130d26561dc8994894306642504495806e12524fbc8e102820d621bdc3bd06f60f624f0c3b113c124fe489893f044927d647181ad00e604824f9c131035d26761d9819f133a23c24a3c3b1128d27c604e89c493df0e9c1e149ed850a09e4113400380de007c00149af889626ba4f5c3b30341251e04481a08e3f010c07f817302bd15be389871f05921c5a008c013002115764a3855d021e15ba4a3c11502221552111c02f044511f623e894693d305cc03142238806088c0ee49e788b6098a4f2c0ed004a019a08bc3b308dd000e001811693c7100401582b4811f169c2b8808f0b190aee19a82ba89831244260491183aa0892331c58d0bfe022433144b5888e098a156c4b512220ab21b5c0ab036d07ae20681ea85770dac15d49e1811e06824efc3a508dd257e1dc807700e60e7414081ac826b04d44af415982ae056400d49dd83220e9c1c349db841e08d24ecc3bf02a6) (ReplayFast.packedGroup 6 0x401e80110eaa1da4201801d0d7e00a40ef824b0e9601b412c876b08fa1bba00ec42d0ece07fc39e401183960a8c25180110eb61df420180d30e861cd40f986c50052011c3ef86e503bd0046485870d03ea1c2a000c00100220c0c022877301f21dd40be803d0446100c39f81ff0d821d3401480330d660074378417d8002011421a40f98e7e07fc360806d0e99011618180010eee115c3a640398da607d43684023808200a41c780e7124a23cc1d6401d849611f2008c00106061d5a000c01d002200f401180010eb61b1401c804504be1bd40b582ba808b0044000875b00461b1400e877f06ba122c2488916807f1cd40f987428003008c00080450d790006008801d06c2008c233897b0002101c12f825b110e1132000c01d00460a6c01e80010d9207fc3a2400186660002011c02304be01b407c803f0dd503e6011806d0e9100fe01e8011003a08bc391402380221c8c00e836107320e3c1a18029007a0a3414383f103021d7c011803f0e0e03e40be873703ea1d1207cc1810ea5008e01e8493091a008c37b87530066096407c840300a626120c0c3f1007a0d3c0c082630e5a07d439c426384c61bec0fa86fc84c700a44b1423d8e5e07d439d4181803a0d841cc838f0686060419983370dda20043a483e3006506061ca82b906c20e641aa803d0d4105f64ac80eb046a281207cc02904b205fc11e813a80970024002815e808b07fc39d401d8096011438a8453002203e40be801d066225dc39283390dd1007600e829b007a00061f98415095e123400082ae803b004407c817d12de114c01e877f0d8a0074260848a803b0fe401e894f003a1bd4198897681f31c8c01e83f3082a12b4248803f0df1011600887790096011436181ff0e81012e02587208043008436b404b80960044391404b8e920fcc008803d082a12b4248803f12f625bc37c404580521d641f9803d071e0e6403683430ef6105425784ad091a124450f803f0de61c0c12c8496806700cc4ba4011802210c420b83fd007a11a423381cb07de132c120874680230114143801101d203e4206828d0462012c38640f987fa11a414684670502072c1f7842d001608ac0ee404b809607cc385404586161b72008c42d008a0ff42348467005225f40298067082e0042029c28d05020602022c0450d921af415c803d072a0e3c1cc86cd08aa0d0c361835506661a82022c4510d7500f602282630a3a0d4401e805301f2251438c86b505ae1c82131c03d00a61c6435a82cd0e2903e6140838f05160e6422589e7068d01163918053007a1c6416c86b4807b014c1468281005200f450d81d90a3a077c20180450ece24a440d80f900d60606076822a81f3060c3a54045807a14740148a1b00a6011435980ed00d61c5416582c90ef2060c3a84045925203e201ec03d0082014c02281810ec6071618386e2830300f40298045122624a4009846908ce072c07c83fd082e0fba022c053051a0a040e2806b01da1c6402282cb0e2a12544f1822a808b014c01e8041008a010c0e2806b01da1c64146828104c61c144be822b13c61bfc164818108b61c0a131c71904da0c2c36f41c5807a010c0228053038a1cc41368700838b00f4020827103030c2c370403d8052014c146828100d200f415083e703ba077c0c089e50456071440d842d0ef21d9c164875a838b01a4140828b04c6113c39189ab05421c520c0c28105161ccc4948263089e1d9c07cc75b058e1dca01ec02900ce01a4146839b05020a2c01e80f903021d9419f851c830300a4034805307360a34033803d01f21ccc0c1874d0e2a0b1c38c40f993ca03ac03c403d805201a40b1806700a60a34140828705160e640e5801b01f206043b289e501d61acc12587eb020605e451982350456290c4f1874f0ee21cc436a86e30eaa1bbc0e2803d05320cd4001477185921d223b2c02900d2014c1c783990e6614744d783508e671ccc49a8765058e1dc249ac2db05921d8a399c7550eae0b3c3ac46b3851a0a040ec81df080608aa0c0c9350302040a029c05312261c5219fc33f04c5014e0e58a0f05ca014c06986b300a22952359ca0f05ca072c02980d305c20b7439986b70d860b0413686b28e67072c15180d3051a0e6c145839900521f7c03481dd0e6624d40c081830206006c4d9807901d61d32399c74103ea1cca131c1810306098a029ca0f05ca25a4028805314ab011c359826d0d6d28e6151828d07360a040e589f900d201e4115801b01ae0762507c4a30e451b960e2824b00d2058c14c828d07360a2c1cc80eb01da1b9436b8079007a006c3f580f902061bd40018935066a1de2251c1cb07fa283a069c46908ce0a8c06940018002128a4bbc03312ed287e165894e941f11a423382a3147126ae1658718925324a416882dd0ea924a63b182cb0ead206e40d82cb05aa1d6240dc76505c21d5224bc17312510fc61f983f10ebd037602280dc869f125c01f41fd879e0d3a0fbca2f03fa07dc40d49a586360f1209fc13f11e126761a48327069a0d0c1c4899e869b010c013834c855b0b2442a421b80820192010c2f900420ab410d48eb820a0d22067c00f019d06be1db81ae91d30ed41b688ea83d7102c15f404b809607aa08ec11d13551fce1d28a0e86f70ed41bd47c7852a26923d4c7c705ba1f5a08dc11b0a7115261388a1e881f))) (q (ReplayFast.packedGroup 6 0xa8e0008a12854300044fa4263800226ea0acc00102b104ae000812a82430004090425f800226ca11ec001136d08e600084b8846300041f7401b8002006a117c90d07d20bca111c02b0565087610e871082bf009c02180ff02be0f5c09d421d8e1a087439181fb00221c2210ec4570e51037601380dc806f00dc24a896712b908660008099095507a640a879502ca200a0aec00902b9077650a81dd0f3e07cc41641dd83fe07d43c84171887e07a209bc3a50785046e05f8297120d00661df801c800300041d280190789011604e8224807321b401c81fb03da2232005c3a513490006000800a8073220c0f888a0803b02fc00e4013852a004a019c3130789006618983170a61005e225837d13fd004e04e88fa801700e400584db09de015c022817106c20772005c00b0a9a00e427780450a760d9c02e8170801700cc0058019002e004c2a083af07720f9c15082a708da11bc21f841d02360d2c04e8133148100ce01984fe808b00e42778013001614ec034805d0542011415187990f2e0b2c29d4045826e00e4022413783ba00e42778219026e116c22782a10f7e08743dc421984321e7a10ec3390a9a0dbc2a94219807213bc09bc05d0a7500e609b8038838b0b343cf413786ee154a08dc4230a4100e6000803905420a9c29d8033038a13d409b83a5023507a61d2846c8237046c1e141dd807214ea0e2c03905460a9c498835b02822384282418183f607b444b4137824e291a01cc03903d20b3c0ee81c5030204da0e2c03903d20b540ee81c5054210c442941e985420774151884c83bb00e416482e105b60a8c0c0885a838b00e4151885d05420ab20bec3bd076e0f6209bc2a3054204dc46582e7118d04de16a82cf119d03e614b89d680730f9c00580f903be004c01c806904e2211a07cc2a310b20a8407c813711660b2c453413781f20a840e2817d002600e415089e5085a08a43f288a7026e22d20e2c0f9002600e40e289e5085a08720e2c2a102fb22bc16388a681f303e40e2842d02f907161508865059621420bec01307da0a8c150817d058e120c0f6821882fb0fb4009882103da07a444a40f98072004c15080f902fa07744f282290389077621b8457117a0b1c46141c587da0a8407c817d0016004c01c806701d607740f681c5043307a444841dd86161ff20e2c1ed038a086410b87e8838b0fb4009803905460a8428a82ab0a36145c4ce81e908a2222a0bec01300720a8421a88d11102237c4f2821904521f9c09bc2f90a2903e616581fb10f501b63d282d705da0b8c465403f85920b543e44039854200e401f82d705921e5a029c2e10fa100fe01c803f05460a84171884c807f0a8c3cc403985460a844288859059a1e72011c3771261007614b88ec80030004238886305460c0c42e40018066007401c82a109ea14c44e08513052a066c011828d00021ca421782268047007418f84cb076e00fc00982a5054e03e41ce8023077a1fec05885048073065c27a401d85460a8401c806d003a15bc38b82c700a501b6151871905960b1c0c08722803b01b401c82a5054e03e400e83cb07a20e7200ec2a302fa060400e40f9854a0a9c1e683d3073901b601c82a310ba03e4164805310cd00e601c82a305421c5442a884d0e260b3c0368850808b004c00580688067011415082a3109a00cc09b818110a60b5442882d90f2e004c00580690542060c4204045806604dc0c081c5059a0b2416588650f3e2124009800b0089071601982a3026e060442d885d05c22164151845910850606151818110ae10c442e418183020b240e2886708b6212a0e2c18105921154218885e83030a8442a8431109d04de01982a3054203e409b845502fa2134167885082fb0b6c1638858826f0a8c1508137109a0b444294137858e0b7442d40f985460a8442a82c710b9014e029871b0e3a01b443140d3852e06fa01cc0d300720a841e683d30e2a1c4c47b40d38542213a036c3d1079623da031c2f713d500ce031803300da27bc29d406d80c6266c29889470995018e1b083b30a720dcc1e1853a80a70f54393803f87aa0f241e7872911ed00f619a88f480730a8442a4033854223c447a843f020a0cdc1a4853480470edc4918021877a0f6200ec01d10ca217c1688858803b007443082d510ad007617382cf10b500464898001803a242c000801d094601b401f40018022000414682810042128c35f802912fa286c019822b00460712019c001094610ac3b74021803a072c029806300421b1c20180d3006500860e580210eba100c069823c804300f400883f3082a12bc24684bf008e00a415181cb0042088c20180d300710086140838f0db2008418386e680c7014c008803d051a0a1c0e5877d0eb6088c20186d701a60bd4118867c80a7004420e830f086901160c1806880671adc0fa86b88043039c039892500c6006c08c88e28023000401e871d0022107401980f9008a1d9c3ad86c507ee1c344fc8020808b128c35f897d00a6011207cc033000203e43b3813708ae1dba09bc0010e9503e601984a30e8607cc485873481bb010c4f4406d83fe1caa019c0330e190116014803d051a0e5414380dd0892019c3718239008616540e180b10c6900ce38e8011083a00740198029008e1f7c0758053147204dc0ee4033803a07fc0fa890b0d6d007600087188023) (q (ReplayFast.packedGroup 6 0x150c0638191053e0a741d88386818f031c01081a50a2205bc2a5829d053e064c1d641a58042031c0b7854b09fa098c0d281a9034e0e242a182950a3e07d404584d9003a14a20d2c021018e13f4131816f0a96088413c8285035a0e241c689b90a56047c09781a50372154403c815884430084063816f0a9613f413189b90a560a4c08f812f035a0e24476822107ce13620d2c1a50379098e01080c70a86031c01084fd00f605bc2a581f50a3e027426c82218042031c0b7854b00b626e429541f587560bfa0b7c0c70042154401080c709fa0ee425f8021018e05bc28884fd024e06d4276416f8042031c27e822102de0d840168550834b00841508528805b069409884b9005a098c02681f48443008406382210a85070e1df81590385088601080c709fa0ee44e1842307de147a063c3a5018e0f1418b84f2818f05bc0638220823b06ac4e8827b04f20264049811c8443088427483470a8e0a6429f434786c614da110c3690a6d031e11083a5018e24bc21f846c818f08840b78361068e12840a989d713b20cec13c829706b601340638073035a0e2c49844a186c612840c9850289430e9425044a3824a035c4e2821902aa017c0c3433b86762764091811907cd0d1e1a3822089270c5c1e24347874a0d1c251850a868f275c14b8524844305bc1b0849306d208841b283690a6508861d2829f053a13bc19383b9074a11b421f83470262140c19383bf044212e44af815889730efc19383b9032e06f4476830302b20a1c4a5449389ca124c4e084e0892705bc00584c31492139c1b184e282df04dc0b7433b82a6275c4ec8493050609e405d88e31496086214cc3a51212274403d82ff0a3105be26380210aa200840b785110972150a0b7c4d1020a0efc01082990a96049c276816f02820dbc49c429985320a7c19d44d1804213442a583ab137214ac149805b034e1364237809d0a86108c28f44d1877212fe4e7843f097e11b2267c15306ee049419f44cb865a055c08f8876898f008427e83a500420f0c27e44bf80420e941d78542823b04741f3848f854606ea17bc3e705ed0bfe14c829d08460bfa1f3c0bb016e006a090c12112810cee1d5833a875311c41f34307860e06da17ec3b713950a6e1dd848e8043136c25f802105fa14fa010c2fd053600841d484ce80430eec23884e50042054c1c583588537131c17e847102fa14bc27b853f05360d9c1f6853c85370bf4267852f00b2058c14d44c785fa133c17e83a99402141a14dc29905360ea2260c21d073912be15f890f07c6001415a44ad80a224320d7c8e5081206ba1d4c7d911a612b446d42fd89960bf41d4831f075e128c28184af098d0ea625f892c85fb132c1d484c113a2242403d82990972140c280831105f9130626884db0981134625c84f0898312e426044af899612bc50084de895f016423880cd095e0a6414d876d0ec212b436544cb877a0ea41da84bf1395132614a819b012e238c04f82ae87530ea425f847105320a6c46988db07f30acc158800512d10ea61d483f909920d9c26d83bd097e11c40be83d90716132c4a384d51262130a265c4dd126213ea264c4db099211c425f817d128e13ca1fcc3a9097e0fe44cd84d087f312fc4a383f909f10ea61d4850b097e266c26543a989ea13fc1d484a289ff0edc23889930a1913d627a81910752128227ac3a9053e0a7427884ef83260e1a26dc4bf1335132e50084d08983251c26344bf86f20dcc23882990536217422788548973064c257c29f053a0ebc1c344ad805612ae0238064889f113c15943db877a0edc1ed4133826623a2251c19309430a7c14e838683eb0efc4cf4181830207d21a5c3b902420d2a24bc21912a201e2245c21503410f461e8868e87df0a540d643e786fe00821a4c0e70049072e0e5848a805b072c01642af83960d22000c1cb000108660e58218855b072c15742a783960ab2152c1cb054d0a8e0e582a48543072c151426383960a8212fc1cb04c505660e581588257072c095412183960482118c1cb04bd07360e582308037006c0e5c3e707de07340e58457123d124e0d381a904f20e240df4491863e03d2247c32706da0d62246c1dd08ae20fc3d081f3105d122e1dc8121139d120e238899288e703ec01d847288fb00d448d445380562552228c3af05e20e1a227c005121d0bf621182fc85ef06f40dd838905ed112e014891c889323840b3819e882b27c43e3403f85ae00fa1a1c3bf068502164a98084855f0a4c15744078a92125400b4045852a01121f0c3b103410cbe1978988840f11041f041e383c6081a130c26708a60982201ca31036d0ff618780f085770d9415d41f590de07d444043f988e205f21fbc24111fd0fce0df8297018d0fc618587ee83ef07dc517882d03de208a1f7c1cd0396209441781ed107d0fb61da8a3687cf07340e583d7903e20a40f6883087a3016c2d543cd807e1f0a0e7c235039e0a8a050c00d000a02821e5c017122615221d6c3ab070d0d7614b84a8869f0a5c05f81ba86930a5c0004343865a055c1ac433f84e2062219cc3bd09410cde1d9899680030ef42548001037d00b6039802d00010c0e47682f784f206b217ac04d121d0aee1d083c2800723d400189ea80eb01d41794001800223ba157c0011191074600081d0855b000450842a780021faa152c001091d) (ReplayFast.packedGroup 6 0x912188c2730482228a01bc555022e0f8451f841d00f60be401b896704e6230211fc557048201ac50e85c88437078c1d7807f07760dcc1788193064627da0f1c471063e26444d4821b03c616e210dc9a9063e11c40f185c306e610a20e5c5dd00e2086c238855b128e072c2de421b80e211c418f88630622176a0f1c437022d030e03881e3018611c42e98561047e20fa0f1c0c31382156423889470b76072e1db899300fd0316062821a8187030c11b85e88187270406140c794a2127c21d40c3863e11c443183110ba101c62f585e106d201c42e780c30bc6016c08d8566818701c42e78297075e08242368443087e17b408d82350ace030406185ef128e072c2e24071875e0844275846f08da107403885e300b6259c2b3807b013a0f842e24071818e06dc038847703c50da62eb89c10bd505c60ac817086cb233c46e82e30fa90d264868269149d0d16162806d079904464858232800703ec001410d821a184c088861e821b0434087869085430e94028829905420f0a057c0af022d0d0e107801a85430da434e4171852a02740b841c3938217f20b8ca25130e069c1c4811f07ce06f438f80ee826b02fc11a40ad9342004a028c05105320e9422e83c480a30a641508051074a0d0a028c1c3026a02b40b8805083870a640e180ac86870f0c1b289a50b590a8614c80ad0032070e1d283c306c210a4235813680a30efc14b83b906de273c1a180510262072c15089da826b10840568299068a0e9409a83c306d2185a09ac297017e265c1e183c506c20da4187868d034201ec4ed80f1038600ac09a8348868b0e9414c847b07860da41a2864288f706d42fb445d862e17921a9c35308b910a6470842908050116104804488e702e405e801a886f107421b446b86d2190a191c323070d11262e383690c6910a6485857a883f10a4504434986d21a6a1a2c3a708910cfe1db89be85ef01041a441cf838e073a0afc17302bd02b614c8301062e19f2040c9eb022e0234040841f0159037e14880de82b30efc26582f70132024c1f3815903790bde1df84cb068a0bdc0ac83e7067d0d16149812f034d0cfe4768285067e0c0a0f9c8a3111e07cc3e040df9346037a113c913127e089a0f8c289020608e2032c327068a07c403243458056009c1a241f18086011c4cf4181830221cc44281f1116511362268358805f00bc115444d92e60d52222c0a10049028e19080a284a7082c129442b85da0b843e242458412259c50b843301420912212c30f07890d2e215841706950146193835500a224e2210c00b06020c4c18b85a688370e2451b4411882e1f721e0c44d08b907161e0841105960712208c85b05ca1e621e0c84d10a60b643cb43ad8aba15d42b1810d0b410eae3dd888903e622721c6c43110e90e1618e83c4868f0d1c4b0437b871625aa1a5c41b03990d1e4d6892e80f308e403c409f812e027a195c32b06b1027e04f8158867f0e3403c43298822073218ac097055305541544215812e085217fc2b906b505ee032817b008206f217dc285144e08e20abc3bf052e23b40df815705410abe18e83c08553053c00d429d829e04640c44275944a049406b89c5012e006c0aa8377067d00b614a83b906de0fbc01688e284a7025c03c838d07dd01ce1bb822113b2054c5148343126201341c5801b00e60fba127c04d003504ee00780050275091649d8232842b027c00d407f80fe0904019407f842a01fa0ebc3ab075e1a9a03fc1d700fe00cc2a7805b0d3226e435682450c5206441d989d513d623d4478807d049e078c23b8276848b242433989c10d55088614a8a44815b02b4083421f816218ea10ac471107d02be1fa8445096e02ba03fc07f0066084e2388241107d081e1db84c88213109425981088043008423941e38042081a0e7c02103c5000e0108002832b008423f41098042121a083c021093502be0108498815b008423d40838826117203fc0330442075c2f7805b0d320bfc03f83370c5101fe0e78673055e016c34c854f032a0e1403f8421053a008411f80e3021202b40578083042a09dc12289bc80ff008402d8699047e153c235807f043e110424d829d004209d411f80e3021202bc041821308f6041c12941958042016c34c854f08de108424d8243053a008411f80e3021202b40578083042a11ec0ca8276839f016c34c89b90d5a0a5c14a820913e61aac1d7831505e211bc20e88fb039e01ec04b800f06520bec23682a9087e0d2a17fc1d70d150abe18c86a4843f11bc2358385043d0a7e1368200853b0164352422183ae17bc0da865083af002c019406f88e2263a01ec27103ad00ce0378585006616dc01e8577076e08842c882950336238c04f8097055e1662131c3b7075100f60378585006616dc23882630aca0dfc1bd88670b6600f412a88550b4609c4132426384c6164419b85a3052215142cc426393c216ba019c3a5006616ba037c06f0b31031e0c980c68373045c245827680df06e4131806e85330e8c019426384c607d423885b684c7098c14a85af075e11bc20e8a2b0865098e2c88221938216ba037c1b90b46134c2bb88e1036e00ec01083b308da27ac47a806f146a081a0dcc1b903ea16dc4e681b50ac907d61838300837315dc50c8591034b0ecc0b7c19308de122c063ca2104ed008601080c7053e0a744ee40218042)))) (q (q (ReplayFast.packedGroup 6 0x6ac1bb829d0036025c1f781a706f605cc05688fb01b210bc216846480370ddc154801b1452063415e82c281270eec17e407380fe01cc064807f04420ddc12982a906f6120c03f8073052a06ac04980ad801616944dc85b48133002c340404d82aa013451440939402016e005863c80a7002c02d404f91f206fc13c83de802f06dc06180b48017024c0058017009e04142af404f809e1082028c24b0a3a23ac0cf403d84fe26140d44017809e024c04c8177058a013c0288093002e02b42e14017826e005c01e8177003a0e244c3813e807b00f400bc04f002d00f6029811b009e00f2029c04f00a6024c09583c482ef013c04983cc827f013c04980510bd2013c049805103dd04ae18985dc824b06240c6805f0255013e0278125061e04fc1d381b713a60682092c13f074e0f12027c177027e013c08d812482ef04fc1d383c5062e0a6433e4125874e0f14189812482c30e340f940b5861202d40598387032a0c9209fc04f03aa0a641d284930c2d04b620c834a82530d84151412381360c42029c09300a502661d280368007000c33d409382c60a82027c299009e024c04c83a3070a199a04cc66d01272704091804f809e024c04c81f50252049e0938961128200c41a341298c7e26e4324412383ea024c4e0864a813307d40498099024604a414c862c82530f1418b89e10c85049618b86428247024c2fa8105862e0c0204cc3a7074617da049c093013202a403f4099812602a404c811d0c1e041432c40a986e202a2082c3a7020a06844f0807b0d060f1405f840f07f902660498297003a0d3c05f8099081e0e441c48151029a0df40778213000e0d0a054c3271261024e054807f0126008e4ec89d704f20f7c1c580228153024c054809906761a1a054c093013226e41914099803a0d3c05f8389072605440a68219092e048c00d40938152049404980a90132013c2c785a10322090c0dc4125874e2692054c0990126049430681530aea0a5c05480ab063626941e3838306c20bfc18641258c4a026604c809304aa0e844d2804f13de0d8c2ce409981320e8404989a50ad902661f08093812602640948687020b275c141815313b20e9c0cf89ef020a0d844e48125030d04a6049860d0133024c07c840f017e18941d3842501e9024e04c809304aa0c8a092c06107cd024e0498099813203e4027812504aa013c4e0865e824b0e844098692813303e414c86208127070c305404f8496000c1a283cb02520d140968293024a09c41d2809300760f0c1b0804f0311024e0948093074a2694202858081270d140968125052610844e28093013209c409f805f03a228ca09fc965030904de1d38307078904b609683a5026e18041e183630bfd04de09683a5027e19941e2831d0cd504b609b8129025a0584096812913c219244f083630c8504b609683a502ee124c30c4177825a0d8c4e0861682c317e41b185f4828b242c1ad404f854e28b41418247054e0584516818b009e23f2094c345080e103c138834f02a2053414b80bf028a063c0948342828b0d14203840f04e20d3c14b80bf02ee08d413e8144881f0d3c0a8814d017e0a5c0308342828b08d40a280ee880f0d141f0c29713ae01fa1a2c421068a092c00183e1002610744ef43e1868a092c001805105420a442a285c2802f014400b434585420b1602885e903df27042ea406d83de209a029c3a70746170201fc2c5068a01b401f8052807b0a84028803d0b850e7e16988d886d30a5c11a4343868608d20a2c28902890c461048291122100f601e82a113c2175215dc0d7024a2714049809904320aa402f8184855f0dbc3fa41c780c2071a01ec2a10bd1005e15085cc80070c8c00b86330a460aec0b18421007a181c1d388e1036e000c00b8677055e19d201ec03d057607564c3809d047a0e7c21280f6807b005c01e8652825b0e940b7403d802e270433b401785760c44210836904e2037c4f8860d025a152400b803d03aa0ad21b4c42113e20e9409f860906c60f0a188c2bb07960da415d83e1080e1a1c1888136880f0e941bb84a3080e195c0b7860c880f101c09f85fc880f0e9409b836302de18221f0c3e10016165a1f0c13706c6002c2ca436986460aec1b483e1080e18e21f0c323057618ec1bb84a3027e17ca1b4c00b0af900ee1bb84a2800700ec001819e85770da415d83cd80a2177a15dc323036a0aec2f9844913dd0aee0da863b02da0aec31c43b987ea0422191c3230cf20c8c33b83b902a62764055831305e20c3415c8a2887730c8c1b4c2a10bb10c8e210832306d202ec30783cb027e1a1a1b4c3230542177a191c10300a10c461b1867e82070ddc08140bb91e6271404c80930175040e08181290206054c0308186814f029c07741b9876606e20f1c1e310e2104c4ab898110e908fe151823e854f0024002816085470a8c215836485470b6c17382e90f9105a640387ff02d21e2a122c7d511aa0b543e6423f8f521f4a10dc63103a61902081c9d901ae0f9a05dc2a307160e240df81bd050602ec1f382a70205084e20780a7025628320f1c8a1130621c20e5c12b030d072610484148247048c0d44095812a08c4154805f0319071e02f801a8187071c0e4827680e30edc241402f882e097c017403780e2030c0e5803703c6084c2b0403788e2078c10d83af047e081c01b83111342) (q (ReplayFast.packedGroup 6 0xd1c198802d05e2064c18e88e10286041a016c033002e00b4045407780ee093a045c28313820c72043c44d08c901be04f806f010e18ac4e08642810f2804037809f011616342bf8087034a08d2043c08b013215fc043859d139a06d42af4087811602644dc819f0b5101be04f808b00de16344e085a680df027c06f865500de027c045809908e2029404387e280df027c04c83bd076e0ce41ae80c1055a19744dc806f0cc9037e4fe8235011601fc0388098813f02640848235045a037c045803700d6027c02b80e184e61e5204fc099021208d41168037052a037c04581b500fe027c32183af08da05b40d78132813f02641168037040e066c529807b013e23e4055805701c104ce21f8099011601fc099806b0c8a015c23883730fb20ccc3e541098766042406fc08b0132037c0bb855f066e26e411a85a9033e05bc2bf419f847e23820bbc0df0496022c04c801b046a09542d483ed00fd037e04580990b3a037c4e6823513d6045c03d841d12ce165206fc08b0abe037c0bb81b50afd05de0bb8235011602641f6821482ef022c04c816f840e165206fc07f011702644cd8099063e0264238808b109502660bb80df03de014c0b7802305320c341df820f01320dbc193829706aa242c48181d1138207ca0bbc0df03de2804180416f846a037c0f7894703e5037e13d8301033e05dc138830d057608d41d9816f01be07420bbc19f03aa0c3419d80a902ed07560ea8301061a067c1bb89b90636049c1938235083627da0cfc19f04f70c3400c8098849b0dcc1e0423f82820a6c03f410993aa251c08b88f107ea14b40844237857e0fac1f48165921e0034007832e822b059401b408b88b610e2005c00b05420a9c08a83148017002c0458220810f021c33142358c1208d411b85f50c360a5c1b983bb08e2185c4e085ff1206242c1334237846e08d411f85f51322182211fc235036a26d42df4237940215c2116c9a9139a006a10ac5a90f4e15c2107c31b041e26e41b1420f863609340ac87a70469067e18081b50531041e1d7845108da1214220810681f7269c0d440af866e023647887a7015d005e10a801704260cdc0ab82bc802f005c1f08344802f0bc418e820f042a2784141801704e2037a00bc3b103220af412a89eb11c2067c04680fb002d083e17881b50425075e0ab815902e226540ba831103ae24620abc0530426055c0da82f082af014c03f83bf068a0a5c0ab88ed063a0ebc4e0846f050610745128209142d035605d811b081e02fc1b480ef051209f410780d4831b063411b822d047e1f3a0b9c2c5138205ca0ecc1d904fe00a407b408f899e01fa043c21104f6023c043861684f70224047426789620f620dcc417083206e2126c1d513720c6a087c27b0625022e08782a28113022404580c4848b0cd4126412d872e118c0968460847f08dc16887d6846f063411682e7059e1f42116c2eb05d20e7a0e3c1b500b5063612288d505da0b5c46b416b908a1fb4182884282d309e4116416786a2099c200893c82cb05a40b3816502d6205a0b3c79d02ce1e3209ec19d12e6003c002818d030e09c409e41b187ce23e203cc05f00c203b40758079038d06ae1d981aa803b00741c48986818b08fc238823f018a17c41de898f0c02180c1b980c50be217fc2fe80f90b760d9c43340c5847e03142dd89b5140215aa062c163047e11c411f8603131a180411b856b036202c41b9856b0b7617fc02c83670f3a03143fa42378c0608dc11f427b9372000a0f8c3fb080210ea0bbc17703a904a6076832d00c2017c4e481f104f604a4115412586e20492124c24904e212d2126c2e1093a1222005c00b049900de005803686c7002c1e84361801628ea1a5c00b0bad0d1e00584d6868b002c2cd43438016196a192c00b0bc10c8e0058526863b002c2d8431b80161a8a18bc00b0c9d0c5600585ec8627002c3444311801619ca186c00b0d490c260058650860f002c28743018016191a17fc00b0bf50bf6005864085e3002c2c342c58016198215ec00b0b490a9e00585e28547002c34b42a18016171214cc00b0bcd0a0e005859284a7002c3184247801619ba11fc00b0c0908d6005861c8443002c30a421b8016189a10ac00b0af1084e0058566840b002c34241f5801618420f9c00b0d3d07be00585aa83ab002c34741d1801619a20e6c3b711e6008a0e1c3bd0952257c00041b988ce11a40e641ab920211b20d4c27912b50656142820b091d063e4a4884283170edc4fd418980161aa207ec9b501fa002c09b818504aa1ab20c2c00b0c5105de005861d04aa1a8a07ec9b501fa05d600586aa82e7002c34a413580161932095c00b0c4503f64da837d025603f409a813f80161a2a09ac297017e0074207811b026a03bc1c88389041e084a09bc00b0d3103f6005865105e20ec40c8833111c20684046838701fa005a095c00b136a18a2094c0ed1255046611d8204820b017c07a40d9846203da049c00b004616c40058023003627042c9402380fe0ddc049801b00fe008c00d80d88147002c05140d9940202d60058a030c61028e33089b90ce101ce11f812900e60d9416f88d080e70bac466404d8016086a00dc07f06ee024c03f829503560ddc00d8073023205d40bf80ad06f606b410a804d014501ce110829511c6069c18a837a803701fc0398221052a) (ReplayFast.packedGroup 6 0xc7c05f40a5828e016a04bc48d02c1023e04780eb0465023e0ee842d120608cc07481a8807b07240478793106209c4042803d1072046c41d408f863e072404a8209011e104413c8544811f1e840ff8868807b0824216803d082102161bb80fc805b01b4016884c80db01b40a183f080db0c2c3fb404f81da069a016c205005a0c4a024c271008211b421e8377087e04b2020c46f0622108c0ba403d84f228aa011c2a703a60d2a00dc7a30f56116c03687b28003000413180010036008c020803d002d01060008023002e006408e80bb008220f41a18423040901060ed8025811e2072000c02503ae0002012c0010316047c0978041004a20c41208184804b00040ef8025052625fc024804f00e20212024c18b04b2095c12e812f023e2654149897f077a025c17d88e7020e059c1db819700e210b4213809f02ca0fac15f404182b20f9c0d88a0709210006000824103d900060f6803700ba000201ec01901a90006000803d013a006406a83b70216038201ec017004a0382000c001014a066c1de83b7004a013c01e8303009202dc02085890182048407f87810f1e085c2c789b90b1503fe02e8036808302940cd8001009e00943c984a712fe09e407f8041106607340a68839058220d205bc0a5000200941fb8036814b000400b82410642029441b40018032000408780d503d900061de83b712fe129c1818279016e000401389b082170bdc07681c111f2057c4714107876e0a1c140800111c5013e1db83bd009d037644d87ab030e2282020c479067a041a012c0410086037401284a680830ef447c81bf008209e4505408f81460064085401b821e023c00d410f82e20064524810e830b01c40194133826607340bb884c82a30f4c26040c7907220dc0a88834801b0f8c063800d1219060e4028809022a1e2a094c1830252070c0d787bc830722ec3dd81c7118904a63dc8115117d031e1f282f28017031c0b184710015031e0638223093e04a43cf81630016060c1ea8140830704a415883e305660014111890d02df1e740b787988283294424f84328253058c0058059063e0eb2089c79f03a21e72082c183114e22bc0e187b2818b07bc06288530262216a062c1af02ae2132043c3890716021a04ac1f305fe06d41508185012a05040fa8a291216100a04ac1f503e60bfc04a80ab0365025604a8221048608cc0f0826e812b044c0f982ff036a0a840c2837703e2031406b8271087a02540828119085e04a20f9c1f30227005c029822103e203140fa8185022626e414b83bf0436240c1b781e11272050451e412d91c205041358203025907ce00c81f483e3270409541ef90ae213c0a18860822f23c408b89fd077107b613988308047014c01141df924e11641ed41d5908621140b6879483a307143cb41cf897609e448341338f3204cc3cb41818fe2061c3fb417f926201fa03bc3b5064e267c03b839c80db05fc485818100da20720c1c183031a037c3d641838f620734452417f82fe05dc0c0c4570f6d05fe22b88ac82f31edc0c688b0824721fc17a80f4820b048c04c84730209051600c8204826f0edc4cc807e8253111c12f40f3862e11c409b8583062e04a407985cb0482015c3db81370b060c5c09480f300d504de18b81370c5e26a4094c1290bf104de4e08648825304a42c189470c9104a618b81290a1202ba094c9b50b9504660d4890681f70a1449581a881f301340bc8183133603e203ec07d10b62194099885281f311c403c807e80fb01f40b781c5109901f642c814310a101e61bd899880ab0a1413c80fa809b015403e801702f2013411e827101fa28a4026807d002e017c118818302f208f413880fd028a01844a482c3072e0f8c03c81df030220ac114810901be12f444988a903da21f202ac18300fa005c0bc804d047a09c407e814500c205fc094805512920d241f181df123d015603e8017009a08f413880fd02f228a2026c27102e6060c0bc807d002e03e4138804d12ae04641888145080501364ab801900aa0134129823b053e206207cc17904e228144ab80d5068603e4085c1d3000503e640c826d10d501f6066807d002e014c049407d8216005c02981cf032201f409b80f90005073e03f80f903e9042e00b83610216044e50082fe8217005c029807d14020bf203ec01700aa090c12089fd11ea27ac12882770226042c03e81cf040101be177806e839b0b8c03741c785ca01ba0e2c2e100dd070e16f806e835f0b74037418d85d201ba0c3c2d900dd05de16b806e82df0b54037416d85a601ba0abc2d100dd0546167806e829b0b340374143859601ba099c2c900dd04c6163806e82370bb4037411585d601ba084c2e700dd041e09881c2811f02ec04740f3819a0732011c0cd004503be1fd8920812b026c04a40df85b601ba06ac23b068502fe0e38324815b0d9c03740a78776099a02cc05900dd029618c806e801f061c08a40098012003c0344099846211cc079407380e601ba02ec05d00dd022e0c6806e803b07c415b40198116046c00c80bf069e254c025801d0131027e0e2806e81330264053401d9322006400e8311138205d204cc34f0086103c034408b817e0a5c4eb840f069e03bc0a68151043203f413880d4807f00fc037402d855601ba00bc08b005a005c04c8275006502660ab802d815a0af400b80930426))) (q (q (ReplayFast.packedGroup 6 0x63c4244017809a005c0334081809a005c22980f9108500f600a8038800300f4000407780ee000203dc24d000101e6053800080e301c40004073867e0002036c35d000101a60be800080c707f400040619326000202fc98d0001016e4c7800080af23e40004055894e0002029c3bb000101461e48000809f0db4000404d86ea0002024c373000101161da800080770ef4000403987ba0002017c3d5000100961e7800080470edc000402186fe000200fc40b121609a4119401b86f2000200bc99b000100460008395071e00441ec839b051e0e640a84011802e006c010801100020dfc1bc813906e606e418f822310fe0eb437a86ed02861bba008c0010042006c00b837f06f204e4008828d019a00dc22282250dd2007c0864021800200841bf803700b21ad2010c0010036005c1bf837902720c7c1d686e8803f0224367401b8002005c008828b04c20c7c000837f06f2033c000894306e606e41a0801e802f00041c781ad002e265420481b9063e006a00fc90f013d006e00089cd00d61c5435a81c70e45005e000837900020e3c47183d5001204dc09d8373121e00041c781ad0812238c1ea8009026e04ec4a1809f08b61d2c35d814d0e9100562388000802704cc3ce8859029a2142000c001009e005c0048013002a01341b580f4802b000400d804f002e00240db80ab022205aa000c0010036013c00f801700260134184805f00c200240108015012a0ddc14e40218002013c00b809900750056000804f002e005406b814f05fa049412a80f2803f0004027801b002e0024009801f0392025407a80f7017a02e403d809b01b20c2400082a901ae0bf40d180f306ee072a00fc0010169006e000805b0326013c00b8009002600bc00d8211008a02541d988f511c2030c0db81a1015602cc03d801f004203c4240804d0122018c44e401b805e013c00b80090026006c0268a05004600e43cd84348047013c00b8013009a00244be802308aa228a011c04d0049006e017804f002e0024028802300a601240828457092a0eac0fc818d0035014e03984950f450146017804f002e0024009837700a2115422c889d009e005c02987b502ae048c3d74053809e005c0b68115024622aa028c8b10f6e04540b688b903d622b2017c0d5009e005c0098009008a00bc04a4045813a08f407b402f832623840a5814901860204102401380a200bc02980370002013c00b823b008a004c05f4053806e02540da8001060e02ba028c051006d0116000804480a310744e18001036a04d2017c04f002e0024017403b8076094a017c831009e005c41b802f107610e422c8109107100be20b834900a1009601c89371132227406f889e8047262c012401988aa212a001c0af006d0006011804f002e000c0818001012a013c00b8019064602bc1924025920a28140454023809e005c00c813e8007008c02780170032000c01b4023804600040278017003203f44ec89d7077e054c4e38279050a0ddc195802f03ba039c07d40238002013c00b80090032035401180fd015207640124023809e005c00c80d504e6078c011804f002e0064001c001012a0ecc4cb800280a3116c063404f80a6033402880950126013a028c191128e030c08b404f806e090402b8978809305e445b40418092167c0208573099a02bc01b8271002e0dfc23881aa808301242cf8017139a010401b40498092160400b89b9033e16b2024c017008200dc1d4837f071605fa020c017008206142b94041866e1334046403d86ea01e2014c06b001300f418f800900520d0a01ec029063e27041024029863e002400c8029016a00f412381b5034a00dc095812702e900f618f83af001200a400c80b5036a010401b8371085100a6004831f005200ec1298019068500ee4e08145026900a618f8009005200dc01e89c1031206944dc812b02ea00ec0b9403d863e002401480370326091c1d78049014500a618f80090052006401e8045836a094a01ec029003206d418f89c1026900a618f8009040a27041a14009805201140278009085e00f2004c04f0052002448580550862027c489805080ab013c022803d0051014611489ed01d2241a027c02901d603b408c8045063e10bc026884a808b00a4004804501d603b422581ce808b00dc004890b008a027c489802c808b011413c80290412002420687dc808b0c7c022809500520824004890b044e027c21688fb00f627aa022c029041200244858295002601140e48227085a112c04f402980520022016c05d0f1e1e7c0fd87928053242c4c581e503ce281400283e3056a027a004c31f009e025404b808f005a002402680610fe6000c042825507ae0c4c4b680508013025c016831f001200dc04782730052056c0528814805300b4139809701da03ac0348029126601540dd4069845210b401c402d812e03ac05b802d001201a423a828511da06ec1df8a0680d300b405b809701da107c07582b5126601a40dd8047035210b4217806d10b900b618f80b7012e03b420f829101d6023c03089d9032a0ad443f822b085a0f2c01640b7812e03b418f80b7009a017c030884b083e0a4421784310456082c1068239054a035c124887f0651013e04b808f063e0a54027823d1492261c013834d00d20e2c1c4804701820e0405d40c1930e0e241c5835e81770d5c09f40b7811e) (ReplayFast.packedGroup 5 0x1e0008913004600dc01680010862127c23e891b0036017c04040038012000c526800d0006001c31b8001006e01641878005002a0ebc23680e508de10fc17c830b010601ba006c007000200dc02c830f01c5001e004857d0007002400181b700e2022a001c003000206d401b4003800e00242b48001098a000a003c009000200dc003800d00b200143ce84450fc2034441c400d815a022c046801500bd001e00480c9000200dc010801700b21b7436d8783001a12ac43f80471292001c013822f00c5005e01080090192000436e86db001a1fbc01287db014211140ce8017038e1fda012c6db0dba00343f7800900820be43fc842d000a009a010c021004a0024064800100661fc40148783030205dc157849e8053088c0278042804b009400480c900021f6c3f887ef088a05343c1402580120324012802180460082012c00900821fbc17c8085085a1fe2011c00100510086000803700b200240648782802f1abc358800d121a243c0ce878507d21e2403a81c500c61e1a005c3eb095a0caa000c00b001201fc029801500b600540a0801500c200040268023002e00fc00a81550041005e011804d002e0ae403e4023802a0134011894900f1008e029801500e6013409e8078804324341f583e3010e09c403d4019800a00e2005c03d000b00ac002845b08b210e2002c0050092002c0118019004a008443f812880330064028821d0016012400d870f046d006600a80190092002c002807f011204a2011c2c100150086024800b094a21e401080370036008c06781e88017002c0178455000a2302005c02b0016210a017c02b000a0312015c009009201fa00ec00900fd002e0988844800b0124010801b068200140058037044607a2005c15d05650016005805100120124010801b000a007406d40058042002c00480510056006c2048a51008a0d440248031005e001c002804b07e500be005802f0036032c22f403191da01b40b4858901b900ae015817a803b012c0de81bf052e288a005c0150036002c00e8031006a0152005c0450036002c07781d48017008400d808f005600d4005408f802a006c00e406580ca1e7a046c0b10c71022e10f8032801700dc132800b0305022600488790871003600684ae808b0124044400d80a60fe40228327073a003415a8007000a08ba044c01b089d02163f881430fed019e0898067038e046c428406780ce044a040c15d001d019e43281cd10a501960b7811b030e2162021c053008a0192013c7ef0fea07143fb4017802e0134021804706b5005e04080f9009a058c00b802700ce2034405880f12920714408406780ce2104122884680cf)) (q (ReplayFast.packedGroup 2 0x34111807c801b0014003806500170054001803b00b6018400080091216002c006835308660ffc043825b00d607da006c00d000600ec0cc80010012015c0698915129a288c03b83590202003a006c2810021001e0028431003a01e4001897312e2015a001c005000e008c001800d003e004a006c00500cd) (ReplayFast.packedGroup 1 0x5400c8001006e01740038005000600540344007801201fc0038005000600ec00a805b0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14668 : (runProg 6 (evenMask 217) (s14668,get4 s14668 0) p14668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h16 h20 h27 h32 h39 h62 h63 h80 h88 h91 h100 h102 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u28 := (R u32 (R u27 (R u20 Z1418 20) 27) 32)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u32 (R u29 Z1504 29) 32) 62)
  have u31 := (R u32 (R u29 (R u27 Z1554 27) 29) 32)
  have u96 := (R u32 Z1606 32)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u160 := (R (R u32 (R (R (R (R Z1629 u16 16) u28 28) u30 30) u31 31) 32) u64 64)
  have u206 := (R u160 Z3614 160)
  have u208 := (R u160 Z3615 160)
  have u210 := (R u160 Z3616 160)
  have u212 := (R u160 Z3617 160)
  have u215 := (R u160 Z3619 160)
  have u216 := (R u215 Z3620 215)
  have u164 := (R Z3660 u216 216)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u211 := (R u212 Z3830 212)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3879 u216 216)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3886 u216 216)
  have u59 := (R (R (R u63 (R (R (R Z3234 u31 31) u47 47) u61 61) 63) u64 64) u191 191)
  have u55 := (R (R (R u63 (R (R (R Z3235 u31 31) u47 47) u61 61) 63) u64 64) u191 191)
  have u136 := (R Z3395 u211 211)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3510 u209 209)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u51 := (R u59 (R u55 (R u49 Z2586 49) 55) 59)
  have u119 := (R u55 Z2787 55)
  have u53 := (R u63 (R u55 (R u39 Z2801 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2807 39) 55) 63)
  have u123 := (R u59 Z2999 59)
  have u57 := (R u63 (R u59 (R u27 Z3012 27) 59) 63)
  have u43 := (R u63 (R u59 (R u27 Z3018 27) 59) 63)
  have good : Claims4 f s14668 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R u20 Z1010 20) u28 28) u148 148),(R u113 Z2554 113),Z5095⟩,⟨⟨Z256,Z7546,Z256,Z256⟩,(R u93 Z1488 93),Z3372,(R (R Z5546 u23 23) u100 100)⟩,⟨(R u65 Z441 65),(R Z1950 u166 166),Z4195,Z6260⟩,⟨Z606,(R Z2290 u100 100),(R Z4775 u102 102),(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z7403 u16 16) u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1119 u30 30) u150 150),(R u62 Z2752 62),(R (R Z5159 u43 43) u102 102)⟩,⟨⟨(R Z295 u102 102),(R (R Z7637 u28 28) u88 88),(R Z295 u102 102),(R Z295 u102 102)⟩,(R u113 (R u65 Z1695 65) 113),Z3756,(R (R Z5768 u43 43) u100 100)⟩,⟨Z492,(R (R (R Z2078 u100 100) u102 102) u103 103),Z4352,(R (R Z6324 u16 16) u80 80)⟩,⟨(R (R (R Z695 u16 16) u30 30) u142 142),(R u45 Z2330 45),Z4831,(R (R (R Z6792 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 (R u20 Z1218 20) 32),(R u62 Z2964 62),Z5242⟩,⟨⟨Z340,(R (R Z7696 u28 28) u64 64),Z340,Z340⟩,(R (R Z1813 u100 100) u103 103),Z3868,Z6000⟩,⟨Z512,Z2177,(R Z4602 u102 102),(R Z6468 u88 88)⟩,⟨(R Z774 u80 80),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z4912 u102 102),(R (R Z6838 u28 28) u64 64)⟩⟩,⟨⟨⟨Z178,(R (R Z7462 u16 16) u80 80),Z178,Z178⟩,Z1354,(R u124 (R Z3101 u123 123) 124),Z5438⟩,⟨(R (R Z374 u16 16) u136 136),Z1832,Z4063,(R Z6128 u28 28)⟩,⟨(R Z564 u91 91),Z2242,(R Z4742 u102 102),(R Z6565 u64 64)⟩,⟨Z936,(R (R (R (R u49 Z2505 49) u51 51) u53 53) u57 57),(R Z4974 u23 23),(R (R Z6939 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7196 u16 16) u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u93 Z1070 93),(R u113 Z2558 113),(R (R Z5105 u23 23) u100 100)⟩,⟨⟨Z262,(R Z7580 u28 28),Z262,Z262⟩,(R u93 Z1493 93),Z3613,(R Z5567 u23 23)⟩,⟨Z463,(R u55 (R u39 Z1993 39) 55),Z4225,(R (R Z6296 u16 16) u80 80)⟩,⟨(R Z614 u80 80),(R u109 Z2313 109),(R Z4799 u23 23),Z6742⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7412 u16 16) u28 28) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1144 u88 88),(R u120 Z2773 120),(R Z5178 u43 43)⟩,⟨⟨(R Z299 u102 102),(R Z7646 u88 88),(R Z299 u102 102),(R Z299 u102 102)⟩,Z1712,Z3773,(R Z5797 u102 102)⟩,⟨Z499,(R u109 Z2116 109),(R Z4403 u23 23),(R (R (R Z6348 u16 16) u64 64) u80 80)⟩,⟨(R Z719 u80 80),(R u45 Z2334 45),(R Z4861 u100 100),Z6811⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z7438 u16 16) u28 28) u80 80),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u93 Z1287 93),(R u124 Z2987 124),(R Z5278 u102 102)⟩,⟨⟨(R Z350 u103 103),Z7734,(R Z350 u103 103),(R Z350 u103 103)⟩,Z1820,(R Z4011 u100 100),Z6020⟩,⟨(R u27 Z524 27),Z2186,(R Z4652 u43 43),(R Z6496 u28 28)⟩,⟨(R u49 (R u1 Z850 1) 49),Z2466,(R Z4927 u100 100),Z6842⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z7478 u16 16) u64 64) u80 80),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z1359,(R u109 (R u93 Z3151 93) 109),(R Z5468 u100 100)⟩,⟨Z383,Z1836,(R Z4099 u43 43),(R (R Z6176 u16 16) u80 80)⟩,⟨Z574,Z2260,Z4751,Z6584⟩,⟨(R (R Z986 u84 84) u91 91),(R u113 Z2511 113),(R (R Z5023 u43 43) u102 102),Z7017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7242 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1095,(R (R Z2626 u119 119) u123 123),(R Z5110 u23 23)⟩,⟨⟨Z270,Z7590,Z270,Z270⟩,(R u93 Z1531 93),Z3642,(R Z5618 u102 102)⟩,⟨Z475,(R u39 Z2031 39),Z4235,(R (R (R Z6308 u16 16) u28 28) u80 80)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2318 109),(R Z4807 u43 43),(R (R Z6780 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z7423 u16 16) u28 28) u80 80) u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1196 u88 88) u119 119),(R u120 Z2883 120),Z5217⟩,⟨⟨(R u39 Z309 39),(R (R Z7666 u64 64) u88 88),(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1759 u100 100) u102 102),Z3799,Z5960⟩,⟨Z503,Z2136,(R (R Z4556 u100 100) u102 102),Z6416⟩,⟨Z724,(R u45 Z2338 45),(R Z4871 u102 102),(R Z6821 u88 88)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7446 u16 16) u80 80),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1327,(R u124 Z3093 124),(R Z5298 u43 43)⟩,⟨⟨Z356,Z7748,Z356,Z356⟩,Z1824,Z4023,Z6052⟩,⟨Z543,Z2220,(R Z4675 u43 43),(R Z6512 u28 28)⟩,⟨(R u113 (R u65 Z876 65) 113),Z2473,(R Z4956 u100 100),Z6850⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7501 u28 28) u88 88),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u124 Z1455 124),(R u124 (R u120 Z3307 120) 124),Z5489⟩,⟨(R Z402 u88 88),(R u45 (R u39 Z1873 39) 45),Z4123,Z6204⟩,⟨(R (R (R Z591 u16 16) u28 28) u140 140),Z2272,(R Z4758 u100 100),Z6604⟩,⟨(R u20 Z993 20),(R u49 Z2524 49),Z5058,(R (R Z7073 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z7308 u88 88),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1108,(R u124 (R u120 Z2665 120) 124),(R Z5150 u100 100)⟩,⟨⟨Z284,(R (R Z7633 u28 28) u88 88),Z284,Z284⟩,(R u49 (R u1 Z1669 1) 49),Z3704,(R Z5638 u43 43)⟩,⟨Z486,(R u39 Z2037 39),(R Z4347 u43 43),(R (R Z6316 u16 16) u80 80)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2323 109),(R (R Z4820 u23 23) u43 43),(R (R Z6784 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1200 u119 119),(R u120 (R (R Z2891 u88 88) u119 119) 120),(R Z5228 u23 23)⟩,⟨⟨Z329,(R (R Z7677 u64 64) u88 88),Z329,Z329⟩,Z1765,Z3847,(R Z5984 u88 88)⟩,⟨Z508,Z2156,(R (R Z4568 u43 43) u100 100),(R (R Z6452 u28 28) u88 88)⟩,⟨Z767,(R u109 Z2362 109),Z4904,(R Z6829 u28 28)⟩⟩,⟨⟨⟨Z159,(R (R Z7454 u16 16) u80 80),Z159,Z159⟩,Z1347,(R u124 Z3097 124),(R (R Z5425 u23 23) u43 43)⟩,⟨⟨Z365,Z7776,Z365,Z365⟩,Z1828,Z4031,Z6084⟩,⟨Z556,(R Z2238 u123 123),Z4736,Z6544⟩,⟨(R Z930 u84 84),(R Z2484 u80 80),(R Z4966 u23 23),(R Z6868 u64 64)⟩⟩,⟨⟨⟨Z244,Z7522,Z244,Z244⟩,(R u93 Z1484 93),Z3324,(R (R Z5515 u23 23) u43 43)⟩,⟨Z406,Z1943,Z4163,(R (R Z6236 u16 16) u80 80)⟩,⟨Z599,(R u124 Z2280 124),Z4763,Z6632⟩,⟨(R u20 Z1001 20),(R u49 Z2530 49),Z5066,(R (R Z7077 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z7191 u16 16) u28 28) u80 80),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1042,(R u113 Z2555 113),(R Z5096 u43 43)⟩,⟨⟨Z259,(R (R Z7567 u28 28) u88 88),Z259,Z259⟩,(R u93 Z1489 93),Z3417,(R (R (R Z5553 u23 23) u43 43) u102 102)⟩,⟨Z455,(R u55 (R u39 Z1983 39) 55),(R Z4215 u100 100),Z6268⟩,⟨Z611,(R u45 Z2299 45),Z4777,(R (R Z6733 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7405 u16 16) u80 80),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1140,(R u62 Z2754 62),(R Z5160 u102 102)⟩,⟨⟨(R Z296 u102 102),(R (R (R Z7642 u28 28) u64 64) u88 88),(R Z296 u102 102),(R Z296 u102 102)⟩,(R u113 (R u65 Z1701 65) 113),Z3767,(R Z5769 u100 100)⟩,⟨Z496,Z2083,(R Z4369 u23 23),(R (R Z6328 u16 16) u80 80)⟩,⟨(R (R Z696 u30 30) u142 142),(R u45 Z2331 45),(R Z4832 u43 43),(R Z6794 u88 88)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7435 u16 16) u28 28) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u29 (R u27 Z1255 27) 29),(R u62 Z2965 62),(R (R Z5268 u100 100) u102 102)⟩,⟨⟨Z343,(R Z7705 u28 28),Z343,Z343⟩,(R (R Z1814 u100 100) u103 103),Z3975,Z6004⟩,⟨Z513,Z2183,(R Z4603 u102 102),(R Z6472 u88 88)⟩,⟨Z776,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R Z4915 u43 43),Z6839⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,Z1356,(R u124 (R Z3102 u123 123) 124),(R (R Z5464 u100 100) u102 102)⟩,⟨(R (R Z378 u16 16) u136 136),Z1833,(R Z4083 u100 100),Z6136⟩,⟨Z565,Z2253,Z4744,Z6572⟩,⟨(R u27 (R u20 Z944 20) 27),(R u113 Z2506 113),Z4986,(R (R (R Z6945 u16 16) u64 64) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7238 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u93 Z1076 93),(R u113 Z2604 113),(R (R Z5106 u23 23) u102 102)⟩,⟨⟨Z263,(R Z7581 u28 28),Z263,Z263⟩,(R u93 Z1495 93),Z3632,(R (R Z5572 u23 23) u43 43)⟩,⟨Z465,(R u55 (R u39 Z1996 39) 55),Z4227,(R (R Z6300 u16 16) u80 80)⟩,⟨Z615,(R u109 Z2314 109),Z4800,(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7415 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1145 u88 88),(R u120 Z2877 120),(R Z5212 u100 100)⟩,⟨⟨Z300,(R Z7654 u88 88),Z300,Z300⟩,Z1723,Z3774,(R (R Z5802 u43 43) u102 102)⟩,⟨Z500,(R u109 Z2121 109),Z4451,(R Z6404 u88 88)⟩,⟨(R Z720 u80 80),(R u62 (R u45 Z2335 45) 62),(R Z4863 u100 100),(R (R Z6818 u28 28) u88 88)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z7443 u16 16) u28 28) u64 64) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1307,(R u124 Z2988 124),(R (R Z5279 u43 43) u102 102)⟩,⟨⟨(R Z351 u103 103),Z7735,(R Z351 u103 103),(R Z351 u103 103)⟩,Z1821,(R Z4012 u100 100),(R Z6025 u64 64)⟩,⟨(R u27 Z529 27),Z2187,Z4655,(R Z6500 u28 28)⟩,⟨(R u113 (R u65 Z866 65) 113),Z2467,Z4930,(R Z6847 u64 64)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z7489 u88 88),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u59 (R u27 Z1376 27) 59),(R (R (R u62 (R (R Z3180 u30 30) u61 61) 62) u64 64) u190 190),(R Z5474 u102 102)⟩,⟨Z386,Z1837,Z4101,(R Z6192 u28 28)⟩,⟨Z580,(R (R Z2266 u43 43) u60 60),Z4753,Z6592⟩,⟨(R Z988 u91 91),(R u113 Z2512 113),(R Z5024 u102 102),(R (R (R Z7070 u16 16) u80 80) u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1101,Z2628,(R Z5118 u102 102)⟩,⟨⟨Z275,Z7591,Z275,Z275⟩,(R u93 Z1532 93),Z3644,(R (R Z5619 u43 43) u102 102)⟩,⟨Z476,(R u39 Z2032 39),(R Z4332 u100 100),(R (R Z6310 u16 16) u80 80)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2319 109),Z4808,(R (R (R Z6781 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1197 u88 88) u119 119),(R u120 (R (R Z2888 u88 88) u119 119) 120),(R Z5222 u23 23)⟩,⟨⟨(R u39 Z315 39),(R Z7667 u88 88),(R u39 Z315 39),(R u39 Z315 39)⟩,(R (R Z1760 u100 100) u102 102),Z3813,Z5968⟩,⟨Z504,Z2150,(R Z4563 u100 100),Z6424⟩,⟨(R (R (R Z746 u16 16) u47 47) u143 143),(R u62 (R u45 Z2339 45) 62),(R Z4883 u43 43),(R Z6822 u88 88)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7447 u16 16) u80 80),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1328 u28 28) u30 30) u154 154),(R u124 Z3094 124),(R Z5418 u23 23)⟩,⟨⟨Z359,(R Z7753 u64 64),Z359,Z359⟩,Z1825,(R Z4025 u43 43),(R Z6056 u88 88)⟩,⟨Z545,Z2224,(R Z4676 u43 43),(R Z6524 u28 28)⟩,⟨(R u20 Z894 20),Z2475,(R Z4957 u102 102),Z6856⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7505 u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R (R Z1460 u84 84) u91 91) u96 96),Z3317,(R Z5494 u43 43)⟩,⟨(R (R Z403 u80 80) u88 88),(R (R Z1920 u102 102) u103 103),(R Z4151 u100 100),Z6208⟩,⟨Z593,(R u124 Z2274 124),(R Z4759 u102 102),Z6608⟩,⟨(R u20 Z995 20),(R u49 Z2525 49),(R Z5059 u23 23),(R (R Z7074 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7398 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1111,(R Z2731 u119 119),(R (R Z5151 u43 43) u100 100)⟩,⟨⟨Z285,(R (R Z7634 u28 28) u88 88),Z285,Z285⟩,(R u49 (R u1 Z1675 1) 49),Z3706,(R (R Z5754 u100 100) u102 102)⟩,⟨Z488,(R u39 Z2039 39),(R Z4348 u43 43),(R (R Z6318 u16 16) u80 80)⟩,⟨(R u109 (R u93 Z663 93) 109),(R u109 Z2325 109),(R Z4821 u23 23),(R (R Z6785 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u32 (R u20 Z1212 20) 32),(R u120 (R Z2892 u88 88) 120),(R (R Z5229 u23 23) u43 43)⟩,⟨⟨Z331,(R Z7689 u28 28),Z331,Z331⟩,(R (R Z1789 u43 43) u51 51),Z3848,(R Z5988 u28 28)⟩,⟨Z509,(R Z2158 u170 170),(R Z4572 u100 100),(R Z6456 u88 88)⟩,⟨(R Z771 u80 80),(R u109 Z2409 109),Z4906,(R Z6831 u28 28)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z7455 u16 16) u80 80),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1348,(R u124 Z3098 124),(R Z5426 u23 23)⟩,⟨⟨Z366,(R Z7781 u64 64),Z366,Z366⟩,Z1829,Z4032,(R (R Z6110 u16 16) u80 80)⟩,⟨(R Z559 u91 91),(R Z2239 u123 123),(R Z4737 u23 23),Z6548⟩,⟨(R Z931 u84 84),(R Z2485 u80 80),(R (R Z4969 u23 23) u100 100),(R (R Z6886 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,Z7524,Z247,Z247⟩,(R u93 Z1485 93),Z3325,(R Z5516 u23 23)⟩,⟨(R u1 Z408 1),(R Z1946 u166 166),(R Z4167 u43 43),Z6244⟩,⟨Z600,Z2281,Z4769,Z6644⟩,⟨(R u20 Z1002 20),(R u113 Z2551 113),Z5068,(R (R (R Z7081 u16 16) u64 64) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7194 u16 16) u80 80),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u29 Z1050 29),(R u113 Z2556 113),Z5097⟩,⟨⟨Z260,(R Z7571 u88 88),Z260,Z260⟩,(R u93 Z1490 93),Z3521,(R (R Z5554 u23 23) u102 102)⟩,⟨Z459,(R u39 Z1984 39),(R Z4216 u100 100),Z6272⟩,⟨(R Z612 u80 80),(R u45 Z2301 45),(R Z4778 u43 43),Z6738⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1142 u88 88),(R (R Z2757 u53 53) u56 56),(R Z5172 u43 43)⟩,⟨⟨(R Z297 u102 102),(R Z7644 u88 88),(R Z297 u102 102),(R Z297 u102 102)⟩,(R u113 (R u65 Z1704 65) 113),Z3769,(R (R Z5774 u43 43) u100 100)⟩,⟨Z497,(R (R Z2107 u43 43) u57 57),(R Z4395 u23 23),(R (R Z6340 u16 16) u80 80)⟩,⟨Z714,(R u62 (R u45 Z2332 45) 62),Z4833,Z6799⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z7436 u16 16) u28 28) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u29 Z1260 29),(R (R Z2970 u57 57) u60 60),(R Z5270 u100 100)⟩,⟨⟨(R Z348 u103 103),(R Z7706 u28 28),(R Z348 u103 103),(R Z348 u103 103)⟩,(R Z1817 u103 103),Z3981,Z6008⟩,⟨(R u27 Z515 27),Z2184,(R Z4604 u102 102),(R Z6484 u88 88)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4916,Z6840⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z7468 u16 16) u80 80),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1357,(R u124 (R Z3103 u123 123) 124),(R Z5466 u100 100)⟩,⟨(R (R Z379 u16 16) u136 136),Z1834,(R Z4087 u102 102),Z6148⟩,⟨Z567,Z2255,(R Z4745 u43 43),Z6576⟩,⟨(R (R Z983 u84 84) u91 91),(R u113 Z2507 113),(R (R Z5012 u100 100) u102 102),(R Z6975 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z7239 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u93 Z1077 93),(R u113 Z2605 113),(R Z5108 u23 23)⟩,⟨⟨Z265,(R Z7582 u28 28),Z265,Z265⟩,(R u93 Z1497 93),Z3633,(R (R Z5608 u100 100) u102 102)⟩,⟨Z471,(R (R (R u39 Z1999 39) u47 47) u167 167),(R Z4231 u43 43),(R (R (R Z6304 u16 16) u80 80) u88 88)⟩,⟨(R Z616 u80 80),(R u109 Z2315 109),(R Z4803 u100 100),(R (R Z6764 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7417 u16 16) u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1146,(R u120 Z2878 120),(R Z5213 u102 102)⟩,⟨⟨(R u39 Z304 39),(R (R Z7659 u64 64) u88 88),(R u39 Z304 39),(R u39 Z304 39)⟩,Z1735,Z3793,(R Z5838 u43 43)⟩,⟨Z501,(R u109 Z2122 109),(R (R Z4553 u100 100) u102 102),(R Z6408 u28 28)⟩,⟨(R Z721 u80 80),(R u45 Z2336 45),(R Z4869 u102 102),(R Z6819 u88 88)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7444 u16 16) u80 80),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1316,(R Z2997 u126 126),(R Z5280 u102 102)⟩,⟨⟨Z353,Z7741,Z353,Z353⟩,Z1822,(R Z4013 u102 102),(R Z6028 u64 64)⟩,⟨Z539,Z2188,Z4656,(R Z6504 u28 28)⟩,⟨(R u113 (R u65 Z872 65) 113),Z2469,(R Z4931 u43 43),Z6848⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),(R Z7490 u28 28),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,(R u59 (R u27 Z1380 27) 59),(R (R (R u62 (R (R Z3181 u30 30) u61 61) 62) u64 64) u190 190),(R (R Z5475 u43 43) u102 102)⟩,⟨Z392,Z1838,Z4103,Z6196⟩,⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z2269,(R Z4754 u23 23),(R Z6597 u64 64)⟩,⟨(R u20 Z990 20),(R u113 Z2513 113),Z5037,(R (R (R Z7071 u16 16) u28 28) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z7296 u16 16) u28 28) u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1105,(R (R (R Z2649 u51 51) u56 56) u60 60),Z5122⟩,⟨⟨Z276,Z7605,Z276,Z276⟩,(R u93 Z1534 93),Z3647,(R Z5620 u102 102)⟩,⟨Z478,(R u39 Z2034 39),(R Z4336 u102 102),(R (R Z6312 u16 16) u80 80)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u109 Z2320 109),(R (R Z4816 u23 23) u100 100),(R (R (R Z6782 u16 16) u28 28) u80 80)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1198 u88 88) u119 119),(R u120 (R (R Z2889 u88 88) u119 119) 120),(R (R Z5225 u23 23) u100 100)⟩,⟨⟨(R u39 Z318 39),(R Z7668 u88 88),(R u39 Z318 39),(R u39 Z318 39)⟩,(R (R Z1761 u100 100) u102 102),Z3816,(R (R Z5972 u16 16) u80 80)⟩,⟨Z505,Z2151,(R Z4564 u100 100),Z6428⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R u109 Z2356 109),Z4884,(R Z6823 u88 88)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7452 u16 16) u64 64) u80 80),Z141,Z141⟩,(R (R (R Z1330 u28 28) u30 30) u154 154),(R u124 Z3095 124),(R (R Z5421 u23 23) u100 100)⟩,⟨⟨Z360,Z7769,Z360,Z360⟩,Z1826,(R Z4027 u43 43),Z6068⟩,⟨Z547,(R Z2236 u123 123),Z4733,Z6536⟩,⟨Z926,Z2478,(R Z4960 u43 43),Z6857⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7506 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u29 Z1477 29),Z3321,(R (R Z5511 u23 23) u100 100)⟩,⟨(R (R Z404 u80 80) u88 88),Z1937,(R Z4152 u100 100),Z6212⟩,⟨Z594,Z2275,Z4761,Z6620⟩,⟨(R u20 Z996 20),(R u49 Z2527 49),(R Z5063 u100 100),(R (R Z7075 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1114,Z2734,(R Z5152 u100 100)⟩,⟨⟨Z287,(R (R Z7635 u28 28) u88 88),Z287,Z287⟩,(R u49 (R u1 Z1678 1) 49),Z3726,(R (R (R Z5755 u43 43) u100 100) u102 102)⟩,⟨Z489,Z2041,Z4349,(R (R Z6320 u16 16) u80 80)⟩,⟨(R u109 (R u93 Z664 93) 109),(R u109 Z2328 109),(R Z4828 u100 100),(R (R Z6786 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u20 Z1213 20),(R Z2942 u123 123),(R Z5230 u23 23)⟩,⟨⟨Z332,(R Z7690 u28 28),Z332,Z332⟩,Z1811,Z3854,Z5992⟩,⟨Z510,Z2171,(R Z4595 u102 102),(R Z6460 u88 88)⟩,⟨(R Z772 u80 80),(R u109 Z2412 109),(R Z4907 u23 23),(R Z6833 u28 28)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u20 Z161 20),(R u20 Z161 20)⟩,Z1349,(R u124 (R Z3099 u123 123) 124),(R Z5433 u100 100)⟩,⟨⟨Z369,Z7797,Z369,Z369⟩,Z1830,Z4051,(R (R Z6112 u16 16) u80 80)⟩,⟨Z560,(R Z2240 u123 123),Z4738,Z6552⟩,⟨(R Z932 u84 84),(R Z2486 u80 80),(R (R Z4970 u23 23) u102 102),(R (R (R Z6934 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨Z249,Z7525,Z249,Z249⟩,(R u93 Z1486 93),Z3326,(R (R (R Z5542 u23 23) u100 100) u102 102)⟩,⟨(R u1 Z421 1),(R Z1947 u166 166),Z4171,(R Z6248 u88 88)⟩,⟨Z601,(R u124 Z2284 124),(R Z4770 u23 23),Z6656⟩,⟨(R u20 Z1005 20),(R u113 Z2552 113),(R Z5088 u23 23),Z7088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7195 u16 16) u80 80),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1065 u23 23) u53 53),(R u113 Z2557 113),(R Z5102 u23 23)⟩,⟨⟨Z261,(R Z7572 u88 88),Z261,Z261⟩,(R u93 Z1492 93),Z3525,(R (R Z5566 u23 23) u43 43)⟩,⟨Z462,(R u55 (R u39 Z1987 39) 55),(R Z4219 u102 102),Z6284⟩,⟨(R Z613 u80 80),(R (R (R (R u45 Z2312 45) u47 47) u61 61) u173 173),Z4779,Z6741⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1143 u88 88),(R u120 Z2764 120),Z5173⟩,⟨⟨(R Z298 u102 102),(R Z7645 u88 88),(R Z298 u102 102),(R Z298 u102 102)⟩,(R u113 (R u65 Z1705 65) 113),Z3771,(R (R Z5796 u43 43) u102 102)⟩,⟨Z498,(R u109 Z2110 109),(R Z4401 u23 23),(R (R (R Z6346 u16 16) u64 64) u80 80)⟩,⟨(R Z718 u80 80),(R u45 Z2333 45),(R (R Z4859 u100 100) u102 102),(R Z6806 u88 88)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z7437 u16 16) u28 28) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1286 93),(R u124 Z2976 124),(R Z5272 u100 100)⟩,⟨⟨(R Z349 u103 103),Z7733,(R Z349 u103 103),(R Z349 u103 103)⟩,Z1819,Z3983,Z6012⟩,⟨(R u27 Z518 27),Z2185,(R Z4651 u43 43),(R (R Z6492 u64 64) u88 88)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),(R Z4923 u23 23),Z6841⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z7473 u16 16) u64 64) u80 80),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,Z1358,(R u109 (R u93 Z3150 93) 109),(R (R Z5467 u43 43) u100 100)⟩,⟨Z380,Z1835,Z4095,Z6152⟩,⟨Z569,Z2257,Z4746,Z6580⟩,⟨(R (R Z984 u84 84) u91 91),(R u113 Z2509 113),(R Z5016 u100 100),Z7016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7241 u28 28),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u93 Z1082 93),(R u113 Z2617 113),(R (R Z5109 u23 23) u43 43)⟩,⟨⟨Z267,(R (R Z7587 u28 28) u64 64),Z267,Z267⟩,(R u93 Z1498 93),Z3639,(R Z5612 u100 100)⟩,⟨Z472,Z2030,Z4233,(R (R (R Z6306 u16 16) u28 28) u80 80)⟩,⟨(R Z617 u80 80),(R u109 Z2316 109),Z4806,(R (R Z6779 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1147 u88 88),(R u120 Z2880 120),Z5215⟩,⟨⟨(R u39 Z307 39),(R Z7660 u88 88),(R u39 Z307 39),(R u39 Z307 39)⟩,Z1736,Z3794,Z5958⟩,⟨Z502,Z2133,(R (R Z4555 u100 100) u102 102),Z6412⟩,⟨Z722,(R u62 (R u45 Z2337 45) 62),(R (R Z4870 u43 43) u102 102),(R Z6820 u88 88)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7445 u16 16) u80 80),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1317,(R u124 Z3092 124),Z5293⟩,⟨⟨Z354,Z7742,Z354,Z354⟩,Z1823,(R Z4015 u102 102),(R (R Z6044 u16 16) u80 80)⟩,⟨Z542,Z2217,(R Z4673 u43 43),(R Z6508 u28 28)⟩,⟨(R u113 (R u65 Z875 65) 113),Z2472,Z4932,Z6849⟩⟩,⟨⟨⟨(R u1 Z195 1),Z7494,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R (R u27 Z1381 27) u28 28) u31 31) u155 155),(R (R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64) u190 190),(R Z5476 u102 102)⟩,⟨(R (R Z400 u80 80) u88 88),(R Z1841 u164 164),Z4104,Z6200⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R u124 Z2271 124),Z4755,(R Z6600 u64 64)⟩,⟨(R u20 Z992 20),(R u113 Z2521 113),(R Z5042 u43 43),(R (R Z7072 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7300 u16 16) u80 80),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1107,(R u124 (R u120 Z2659 120) 124),(R (R Z5148 u100 100) u102 102)⟩,⟨⟨Z281,Z7612,Z281,Z281⟩,(R u93 Z1593 93),Z3649,Z5633⟩,⟨Z483,(R u39 Z2035 39),Z4344,(R (R Z6314 u16 16) u80 80)⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2322 109),(R Z4819 u23 23),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1199 u88 88) u119 119),(R u120 (R (R Z2890 u88 88) u119 119) 120),(R (R Z5226 u23 23) u102 102)⟩,⟨⟨Z328,(R (R Z7672 u64 64) u88 88),Z328,Z328⟩,(R Z1762 u100 100),Z3823,Z5980⟩,⟨Z507,Z2152,(R (R Z4567 u43 43) u100 100),Z6440⟩,⟨(R (R (R (R Z748 u16 16) u31 31) u47 47) u143 143),(R u109 Z2359 109),(R Z4889 u43 43),(R (R Z6828 u64 64) u88 88)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z7453 u16 16) u80 80),(R u20 Z158 20),(R u20 Z158 20)⟩,Z1336,(R u124 Z3096 124),(R Z5424 u23 23)⟩,⟨⟨Z363,Z7770,Z363,Z363⟩,Z1827,Z4029,Z6080⟩,⟨Z551,Z2237,Z4734,Z6540⟩,⟨Z927,(R Z2483 u80 80),Z4961,Z6863⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z7516 u28 28),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R (R (R u29 Z1483 29) u30 30) u31 31) u61 61) u157 157),Z3323,(R (R Z5512 u23 23) u102 102)⟩,⟨(R (R Z405 u80 80) u88 88),Z1940,(R Z4155 u102 102),Z6224⟩,⟨Z595,(R u124 Z2278 124),(R Z4762 u43 43),(R Z6628 u64 64)⟩,⟨(R u20 Z999 20),(R u49 Z2528 49),(R Z5064 u102 102),(R (R Z7076 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z7400 u16 16) u28 28) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1117 u30 30) u150 150),(R u62 Z2751 62),(R Z5158 u102 102)⟩,⟨⟨Z290,(R (R Z7636 u28 28) u88 88),Z290,Z290⟩,(R u49 (R u1 Z1679 1) 49),Z3729,(R (R Z5756 u100 100) u102 102)⟩,⟨Z491,(R u120 Z2076 120),Z4351,(R (R Z6322 u16 16) u80 80)⟩,⟨(R (R (R Z694 u16 16) u30 30) u142 142),Z2329,(R Z4829 u102 102),(R (R Z6787 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1215 32),Z2946,(R Z5238 u102 102)⟩,⟨⟨Z334,(R Z7691 u28 28),Z334,Z334⟩,(R (R Z1812 u100 100) u103 103),Z3866,Z5996⟩,⟨Z511,Z2176,(R (R Z4599 u43 43) u102 102),(R Z6464 u88 88)⟩,⟨(R Z773 u80 80),(R u109 Z2421 109),(R Z4911 u100 100),(R Z6836 u28 28)⟩⟩,⟨⟨⟨Z172,(R (R Z7461 u16 16) u80 80),Z172,Z172⟩,Z1353,(R u124 (R Z3100 u123 123) 124),(R Z5437 u43 43)⟩,⟨⟨Z372,Z7818,Z372,Z372⟩,Z1831,Z4055,Z6120⟩,⟨(R Z562 u91 91),(R Z2241 u123 123),(R Z4741 u100 100),Z6560⟩,⟨(R Z933 u84 84),(R Z2487 u80 80),(R (R Z4973 u23 23) u43 43),(R (R Z6938 u16 16) u80 80)⟩⟩,⟨⟨⟨Z250,Z7532,Z250,Z250⟩,(R u93 Z1487 93),Z3327,(R (R (R Z5545 u23 23) u43 43) u100 100)⟩,⟨(R u65 Z434 65),(R Z1949 u166 166),Z4172,Z6256⟩,⟨Z605,(R u124 Z2287 124),(R Z4774 u100 100),Z6664⟩,⟨(R u20 Z1008 20),(R u113 Z2553 113),(R Z5092 u100 100),(R (R Z7173 u16 16) u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14668 ok14668)
