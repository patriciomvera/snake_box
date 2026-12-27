import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s37257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 8781587010278994346006) (lf 57349)) (node (lf 7046766601) (lf 810734797835190288) (lf 7046766601) (lf 7046766601)) (node (lf 1712209) (lf 9371756733043346669614) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541540398) (lf 140747891392526) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 40134926016521) (lf 3342691) (lf 8707908152260916215888) (lf 40134926016521)) (node (lf 11745468585) (lf 16107044880) (lf 11745468585) (lf 11745468585)) (node (lf 1549304248285167688) (lf 9371846808334429126708) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528305913909) (lf 140750642962500) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 131952334995472) (lf 10134659219) (lf 10134659219)) (node (lf 8120705079) (lf 9298275992726942973982) (lf 8120705079) (lf 8120705079)) (node (lf 942183) (lf 16643981376) (lf 942183) (lf 942183)) (node (lf 9372063017957162926262) (lf 8560172030501967134728) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 12819095703) (lf 954862087988478004) (lf 12819095703) (lf 12819095703)) (node (lf 565315) (lf 95669054717996) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 9372026969911710318676) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 141303956250849) (lf 9002686725987477143566) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1204363) (lf 3178809) (lf 8560172045895129923620) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1008900880973791248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151123) (lf 1144009971319963694) (lf 5839151123) (lf 5839151123)) (node (lf 17114718383) (lf 140754333892628) (lf 17114718383) (lf 17114718383))) (node (node (lf 2885787659) (lf 3244399) (lf 1153052362060709992) (lf 2885787659)) (node (lf 16308953267) (lf 1144052852273938448) (lf 16308953267) (lf 16308953267)) (node (lf 1826971) (lf 9298167918430513791028) (lf 1826971) (lf 1826971)) (node (lf 136905641205973) (lf 1130538761970434152) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14295670933) (lf 1116979577059827742) (lf 14295670933) (lf 14295670933)) (node (lf 1548467) (lf 7822230227550390878248) (lf 1548467) (lf 1548467)) (node (lf 1089999768121016482) (lf 1117024657037197376) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 1153058410315284712) (lf 1153051256106614792) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 55528894341157) (lf 1080963973643788342) (lf 55528894341157) (lf 55528894341157)) (node (lf 125357748953220) (lf 100067101294636) (lf 125357748953220) (lf 125357748953220)) (node (lf 9150666052579048063176) (lf 1130481580922486792) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3350935) (lf 7674728318260832927758) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 9076861023945032040484) (lf 10000343173)) (node (lf 11611234469) (lf 900818886352863248) (lf 11611234469) (lf 11611234469)) (node (lf 134705007206597) (lf 9371909855430677545006) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419363561) (lf 1130511269615927332) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 11543879818) (lf 3277175) (lf 11543879818) (lf 11543879818)) (node (lf 134702322458773) (lf 810734798640676894) (lf 134702322458773) (lf 134702322458773)) (node (lf 16980353237) (lf 9150485880549023481910) (lf 16980353237) (lf 16980353237)) (node (lf 69827109511255) (lf 6124949611188743929864) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14429642899) (lf 1116985077504344104) (lf 14429642899) (lf 14429642899)) (node (lf 4362575925) (lf 1008898681950699560) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 9372026963314640552008) (lf 15638241445) (lf 15638241445)) (node (lf 141304224719085) (lf 9076536751577721241612) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113757855906) (lf 13422362659) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047028805) (lf 9371846803936382615596) (lf 7047028805) (lf 7047028805)) (node (lf 9224444023324234301610) (lf 1130534357481406472) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211535) (lf 1153003977911222292) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2617434119) (lf 3359067) (lf 9076861025044543668262) (lf 2617434119)) (node (lf 11142112669538808283150) (lf 109955995140112) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 135804116164759) (lf 9297978767246163886132) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986913395) (lf 1044926383417786406) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222795) (lf 1335363) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 9150485867354883948574) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826975) (lf 8855446061760190873654) (lf 1826975) (lf 1826975)) (node (lf 140204444672215) (lf 8707538817509052563464) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10067542152) (lf 819750794189783086) (lf 10067542152) (lf 10067542152)) (node (lf 4362592303) (lf 139649252048936) (lf 4362592303) (lf 4362592303)) (node (lf 16577798375) (lf 136354475212896) (lf 16577798375) (lf 16577798375)) (node (lf 141304358887615) (lf 9076861010750892507148) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127005875364007) (lf 16912449603) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 9371909854331165917228) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507057823917) (lf 1130538755796418572) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326231) (lf 8707908119275567382548) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 1153049058022850582) (lf 155655)) (node (lf 11342766217) (lf 810740295393411088) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192721) (lf 7822239238048180518958) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735783) (lf 1130493676355878932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9740205152082650513412) (lf 3228009) (lf 1153049061915164752) (lf 9740205152082650513412)) (node (lf 11678351528) (lf 963886874261880848) (lf 11678351528) (lf 11678351528)) (node (lf 1007709) (lf 131953475846196) (lf 1007709) (lf 1007709)) (node (lf 112434676557187077582258228) (lf 1130531063778312272) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161436819) (lf 756694358199435294) (lf 14161436819) (lf 14161436819)) (node (lf 8120606761) (lf 94569274638376) (lf 8120606761) (lf 8120606761)) (node (lf 942147) (lf 1008922871206674496) (lf 942147) (lf 942147)) (node (lf 8121147509) (lf 8560226073697495678984) (lf 8121147509) (lf 8121147509))) (node (node (lf 1843359) (lf 1116991674574110772) (lf 1843359) (lf 1843359)) (node (lf 55531042021381) (lf 8855220876281263800364) (lf 55531042021381) (lf 55531042021381)) (node (lf 132506789404841) (lf 9150666042126304673878) (lf 132506789404841) (lf 132506789404841)) (node (lf 1157564758855909600) (lf 7674584203072756809742) (lf 1157564758855909600) (lf 1157564758855909600)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1153029267752779812) (lf 1089541)) (node (lf 11745452171) (lf 810743593928343568) (lf 11745452171) (lf 11745452171)) (node (lf 16309215443) (lf 123156980039726) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 1130517865746268182) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11476787339) (lf 3375473) (lf 9076870070726705397868) (lf 11476787339)) (node (lf 3557187621) (lf 8855193846986918133790) (lf 3557187621) (lf 3557187621)) (node (lf 2056395) (lf 900819985864589366) (lf 2056395) (lf 2056395)) (node (lf 139104664461493) (lf 1130534364192292972) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650327059) (lf 774711505823563816) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 819747495453573160) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 123158724870216) (lf 7047258181) (lf 7047258181)) (node (lf 140754200477928) (lf 9076437672385918910476) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 88255274414891845003001860) (lf 1144014371850010678) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1892553) (lf 11543248940) (lf 1892553) (lf 1892553)) (node (lf 9150666052579047833768) (lf 738675560167014408) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3358983) (lf 8560226076996030562318) (lf 3358983) (lf 3358983)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 7674728331454972461094) (lf 11074117765)) (node (lf 11611185293) (lf 1080962874132037648) (lf 11611185293) (lf 11611185293)) (node (lf 990909030104334484) (lf 9150666020136072118318) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141303419347177) (lf 1044925283906158628) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 17043571204107) (lf 3219847) (lf 17043571204107) (lf 17043571204107)) (node (lf 1098977826827436180) (lf 9150395795362336374814) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8523620447) (lf 117659958689846) (lf 8523620447) (lf 8523620447)) (node (lf 69826975260727) (lf 9076428662987640897544) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12282159239) (lf 810742501865848876) (lf 12282159239) (lf 12282159239)) (node (lf 4094074925) (lf 109962437656616) (lf 4094074925) (lf 4094074925)) (node (lf 16443547845) (lf 117661971955796) (lf 16443547845) (lf 16443547845)) (node (lf 9445872513900345131196) (lf 7674728317161321299980) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1368103) (lf 14228414548) (lf 1368103) (lf 1368103)) (node (lf 5436416009) (lf 131952938975276) (lf 5436416009) (lf 5436416009)) (node (lf 68727060930661) (lf 140754333794312) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408145) (lf 8560027921910960783380) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1122439) (lf 3318163) (lf 8707800059272789360708) (lf 1122439)) (node (lf 11142328850567594819598) (lf 136347495432208) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 954862082686713908) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443662547) (lf 1130534359494672422) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745353871) (lf 95668450738192) (lf 11745353871) (lf 11745353871)) (node (lf 135802505322647) (lf 117658348077086) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490641) (lf 9150666024534118629430) (lf 141302345490641) (lf 141302345490641)) (node (lf 136905775308983) (lf 7674584199774221926408) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 6241296397) (lf 11678277678) (lf 6241296397) (lf 6241296397)) (node (lf 4228309023) (lf 9298113868637915480104) (lf 4228309023) (lf 4228309023)) (node (lf 1958119) (lf 138554572243056) (lf 1958119) (lf 1958119)) (node (lf 9445881521099733975230) (lf 6124985643284297842702) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322021408760414342) (lf 1117009266760155220) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772246155) (lf 9371954890327439704108) (lf 15772246155) (lf 15772246155)) (node (lf 1080994218402152620) (lf 1130485979371716622) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3490077) (lf 7231862349700968775702) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 7231871364596804927524) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 11274616848) (lf 15637749925) (lf 15637749925)) (node (lf 15101206729) (lf 9150404811357684154414) (lf 15101206729) (lf 15101206729)) (node (lf 140203907735727) (lf 1044920335634071572) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13490004103) (lf 3178861) (lf 9076870055333542608976) (lf 13490004103)) (node (lf 16107536552) (lf 1135023662652096528) (lf 16107536552) (lf 16107536552)) (node (lf 1827037) (lf 8855392017465150701620) (lf 1827037) (lf 1827037)) (node (lf 136905641320661) (lf 1130537660848177232) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5704425491) (lf 819744752982736926) (lf 5704425491) (lf 5704425491)) (node (lf 1405189058732654632) (lf 783718698434543656) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1990885) (lf 1144030862041055296) (lf 1990885) (lf 1990885)) (node (lf 8121131113) (lf 9076734907762302648328) (lf 8121131113) (lf 8121131113))) (node (node (lf 319523) (lf 100066497396790) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 810742495222071340) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789388457) (lf 9298276029010826690656) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195139) (lf 1153011674090078222) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 9002947946860493013028) (lf 4630585349)) (node (lf 1417261) (lf 954858784151683088) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 139649654702126) (lf 1744981) (lf 1744981)) (node (lf 13577312605488510992464) (lf 1130534358420930582) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140957195) (lf 3195253) (lf 1153056760375722092) (lf 1140957195)) (node (lf 7852171301) (lf 94568603549726) (lf 7852171301) (lf 7852171301)) (node (lf 6510321749) (lf 1080963973643763766) (lf 6510321749) (lf 6510321749)) (node (lf 9298276040563618513076) (lf 1130538762238869612) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47832447049751) (lf 92369916002344) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466539) (lf 7896026211044618059816) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 139651399532616) (lf 7315693605) (lf 7315693605)) (node (lf 2072827) (lf 8559955859918876213260) (lf 2072827) (lf 2072827))) (node (node (lf 125905692598437) (lf 548928) (lf 125905692598437) (lf 125905692598437)) (node (lf 1892567) (lf 1116987273641459756) (lf 1892567) (lf 1892567)) (node (lf 7315742763) (lf 882790748243132424) (lf 7315742763) (lf 7315742763)) (node (lf 3227913) (lf 8707908115977032499214) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 8560226090190170095654) (lf 13221798021)) (node (lf 15906218125) (lf 100059853537296) (lf 15906218125) (lf 15906218125)) (node (lf 1098999269653250196) (lf 9372080992216517935150) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248952557) (lf 1130534359360454692) (lf 17248952557) (lf 17248952557))) (node (node (lf 25840603750411) (lf 3506557) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691405351) (lf 8264961087021922041886) (lf 3691405351) (lf 3691405351)) (node (lf 8523603999) (lf 138550679928886) (lf 8523603999) (lf 8523603999)) (node (lf 113039213253971786519593014) (lf 8559928836122088685576) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 118209782145171) (lf 11544059948) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107757) (lf 9150485872852442087464) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 138552693194836) (lf 1892455) (lf 1892455)) (node (lf 2089087) (lf 8707800028486463782924) (lf 2089087) (lf 2089087))) (node (node (lf 88858040197222780681601030) (lf 14362001475) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15638012101) (lf 7896161321232462676012) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314408036) (lf 936833944040112140) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195157) (lf 7674593213570546450452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 9003056050843736145988) (lf 11208417415)) (node (lf 11745419407) (lf 1008916274136809488) (lf 11745419407) (lf 11745419407)) (node (lf 6510272585) (lf 1135006070465888308) (lf 6510272585) (lf 6510272585)) (node (lf 16309182643) (lf 1130517868833275972) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898505) (lf 10939269136) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161174) (lf 138549069316126) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248821469) (lf 954873077803057216) (lf 17248821469) (lf 17248821469)) (node (lf 140204310323415) (lf 1153011673687425032) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1279072875734794252) (lf 1080959579020197934) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 8523341855) (lf 9298167911833444024360) (lf 8523341855) (lf 8523341855)) (node (lf 1892519) (lf 139654889193596) (lf 1892519) (lf 1892519)) (node (lf 141304359002353) (lf 9076464695083194810382) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 22542605918217) (lf 1135024764781297750) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712271) (lf 9372062976718496792620) (lf 1712271) (lf 1712271)) (node (lf 1957999) (lf 882790748645785614) (lf 1957999) (lf 1957999)) (node (lf 3473695) (lf 9076536757075279380502) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 9002758795676143108132) (lf 1335429)) (node (lf 1400875) (lf 1144006672784883728) (lf 1400875) (lf 1400875)) (node (lf 131956429430984) (lf 11677466670) (lf 131956429430984) (lf 131956429430984)) (node (lf 16040943791) (lf 1130534358286712852) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490266249) (lf 3309933) (lf 8781713156148537688168) (lf 13490266249)) (node (lf 12282405043) (lf 1135030259721961488) (lf 12282405043) (lf 12282405043)) (node (lf 1810587) (lf 8265105214304626065460) (lf 1810587) (lf 1810587)) (node (lf 134706483601589) (lf 1062977065811017832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12147925139) (lf 10603749406) (lf 12147925139) (lf 12147925139)) (node (lf 516139) (lf 6715425583125804515368) (lf 516139) (lf 516139)) (node (lf 1892515) (lf 1080987063388209216) (lf 1892515) (lf 1892515)) (node (lf 141303956300021) (lf 9003056017858387312648) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368227) (lf 954863187500105782) (lf 1368227) (lf 1368227)) (node (lf 125907571875973) (lf 9297969755648862617644) (lf 125907571875973) (lf 125907571875973)) (node (lf 136905372803273) (lf 129752774959212) (lf 136905372803273) (lf 136905372803273)) (node (lf 3285391) (lf 8707610878401625505806) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 8781695104366632828964) (lf 2483200005)) (node (lf 11068532865973856059428) (lf 1135002771930857488) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7852433429) (lf 9298113871936450363438) (lf 7852433429) (lf 7852433429)) (node (lf 132507192107241) (lf 140754333909014) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887652990688889487364) (lf 3162487) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 134702322573477) (lf 95668115193886) (lf 134702322573477) (lf 134702322573477)) (node (lf 761941) (lf 109963377180726) (lf 761941) (lf 761941)) (node (lf 9298276040562678857908) (lf 140754334629998) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10256777044238822162438) (lf 954855490918711336) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056363) (lf 9297978760649094119464) (lf 2056363) (lf 2056363)) (node (lf 107598678076773038304034852) (lf 9150548940839411433544) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 2072701) (lf 7231862344203410636812) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 131952334995520) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 7896107278036934131756) (lf 1646665) (lf 1646665)) (node (lf 15906726091) (lf 1044920334828765192) (lf 15906726091) (lf 15906726091)) (node (lf 3178765) (lf 9076870019049658892302) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3211609) (lf 9076734924254977064998) (lf 1543577607)) (node (lf 25841409253391) (lf 1008906378532012048) (lf 25841409253391) (lf 25841409253391)) (node (lf 7986667543) (lf 7822239241346715402292) (lf 7986667543) (lf 7986667543)) (node (lf 16175145169) (lf 140754334023716) (lf 16175145169) (lf 16175145169))) (node (node (lf 9961448981879765196806) (lf 3408255) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 65424633258023) (lf 963857187447767070) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 9298113876334496874550) (lf 1827031) (lf 1827031)) (node (lf 140204444672243) (lf 6124985639985762959368) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1237141) (lf 1135001675037114412) (lf 1237141) (lf 1237141)) (node (lf 16980091053) (lf 123156577386536) (lf 16980091053) (lf 16980091053)) (node (lf 7986864231) (lf 136353804124246) (lf 7986864231) (lf 7986864231)) (node (lf 115457101795695841518534718) (lf 1153035863212032012) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 100617059377319) (lf 16107044931) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012041) (lf 9371900847131911159852) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 1062934733606715404) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162391) (lf 8560226080294565445652) (lf 3162391) (lf 3162391)))) (node (node (node (lf 22541129293831) (lf 3195235) (lf 1153051260133146692) (lf 22541129293831)) (node (lf 16040452239) (lf 1144024264971190288) (lf 16040452239) (lf 16040452239)) (node (lf 8120967253) (lf 8265042163909842763828) (lf 8120967253) (lf 8120967253)) (node (lf 68727329415253) (lf 1130533261996294212) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1225023080250851336) (lf 1335312) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 4362526773) (lf 8855401012569777553438) (lf 4362526773) (lf 4362526773)) (node (lf 876645) (lf 14227767360) (lf 876645) (lf 876645)) (node (lf 9372063017957968363734) (lf 8707610875103090622472) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1288063580368977934) (lf 98966985769012) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819226783) (lf 9372026945722454507560) (lf 12819226783) (lf 12819226783)) (node (lf 62129453998121) (lf 9298167936022699835476) (lf 62129453998121) (lf 62129453998121)) (node (lf 141304358904033) (lf 7674521152677973508110) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 57727112241161) (lf 1144046257687216240) (lf 57727112241161) (lf 57727112241161)) (node (lf 1958111) (lf 7896017207143898185774) (lf 1958111) (lf 1958111)) (node (lf 69826438324271) (lf 1130531059349127182) (lf 69826438324271) (lf 69826438324271)) (node (lf 3260709) (lf 1153012774138593302) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 9002947939163911618582) (lf 90117)) (node (lf 11342766245) (lf 900806791724777488) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192777) (lf 819750793988456494) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735787) (lf 140754333843470) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9740061023700435124228) (lf 3539301) (lf 8781695128555888640080) (lf 9740061023700435124228)) (node (lf 16174669997) (lf 16643981328) (lf 16174669997) (lf 16174669997)) (node (lf 1549304248956272712) (lf 116560312827956) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 68727329300533) (lf 140750642700356) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161191059) (lf 136350381572112) (lf 14161191059) (lf 14161191059)) (node (lf 8120623145) (lf 6641602578033813061672) (lf 8120623145) (lf 8120623145)) (node (lf 843843) (lf 16912449600) (lf 843843) (lf 843843)) (node (lf 9372058511608756486326) (lf 8707745983091911983112) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14966579351) (lf 963869287243235380) (lf 14966579351) (lf 14966579351)) (node (lf 614467) (lf 7822203208151649861676) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 9372062998708729348180) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 1157564759124410608) (lf 1153003977508569102) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1335435) (lf 3211577) (lf 8781532974780047196196) (lf 1335435)) (node (lf 11745468587) (lf 1116987273641295888) (lf 11745468587) (lf 11745468587)) (node (lf 14430150867) (lf 109962840309806) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 1130493676490096662) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2885804043) (lf 3285391) (lf 9076897090125446414440) (lf 2885804043)) (node (lf 16308920467) (lf 6715371534432717832222) (lf 16308920467) (lf 16308920467)) (node (lf 1728715) (lf 9371954894725486215220) (lf 1728715) (lf 1728715)) (node (lf 136905641205941) (lf 140753058881640) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136283269) (lf 1116982328389730334) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548459) (lf 8264952085320225423400) (lf 1548459) (lf 1548459)) (node (lf 1876069) (lf 1135043453861691456) (lf 1876069) (lf 1876069)) (node (lf 1153058410315284712) (lf 1153052355618258952) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88253503491431971867082756) (lf 1116992774085738550) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1026937276696404100) (lf 7822239236948668891180) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 9150666052579048063144) (lf 698139315229851656) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3482023) (lf 8560172033800502018062) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1153051257985663012) (lf 11074084997)) (node (lf 11611234445) (lf 12080021520) (lf 11611234445) (lf 11611234445)) (node (lf 121510330671253) (lf 9150593962542034059310) (lf 121510330671253) (lf 121510330671253)) (node (lf 16175194345) (lf 936838892849070116) (lf 16175194345) (lf 16175194345))) (node (node (lf 94567463469188) (lf 3309943) (lf 94567463469188) (lf 94567463469188)) (node (lf 846776247694688404) (lf 98966650126366) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 138553499295956) (lf 9298059833138968330294) (lf 138553499295956) (lf 138553499295956)) (node (lf 69827109511223) (lf 7674476113383164837896) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10671546503) (lf 1134999476013858856) (lf 10671546503) (lf 10671546503)) (node (lf 4362575917) (lf 1080956277062369320) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 9298276015816687157320) (lf 16443613413) (lf 16443613413)) (node (lf 141304224522429) (lf 1153011673955860492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8412490009117514285188) (lf 13423108168) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899512329) (lf 116559775957036) (lf 4899512329) (lf 4899512329)) (node (lf 1941613) (lf 1130537656016338952) (lf 1941613) (lf 1941613)) (node (lf 3244303) (lf 6125057704176870785044) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9666265043505212620807) (lf 3391835) (lf 1153051258119880742) (lf 9666265043505212620807)) (node (lf 11142328850567594852390) (lf 524304) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577716439) (lf 9371765743541136310324) (lf 16577716439) (lf 16577716439)) (node (lf 7986896947) (lf 1130531060959739942) (lf 7986896947) (lf 7986896947))) (node (node (lf 96217938911367) (lf 89620801110032) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968418967) (lf 9298059819944828796958) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114587295) (lf 9150593966940080570422) (lf 17114587295) (lf 17114587295)) (node (lf 140204444672183) (lf 1153003977105915912) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302683) (lf 95668450885678) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 7896161319033439420456) (lf 4362592287) (lf 4362592287)) (node (lf 1908967) (lf 138553498501216) (lf 1908967) (lf 1908967)) (node (lf 140204310388927) (lf 1153055654421626892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6715398561535624495238) (lf 17046683683) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1486246156182241290) (lf 8855446056262632734764) (lf 1486246156182241290) (lf 1486246156182241290)) (node (lf 139104396091565) (lf 140747891376140) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375389) (lf 1153049057888632852) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286727) (lf 3195179) (lf 9076861016248450646038) (lf 286727)) (node (lf 15637749927) (lf 819747494782369808) (lf 15637749927) (lf 15637749927)) (node (lf 1513262256791027728) (lf 7896026214343152943150) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 16175194343) (lf 1130494775867523092) (lf 16175194343) (lf 16175194343))) (node (node (lf 9740205152083120300038) (lf 3260777) (lf 9003074071839315427408) (lf 9740205152083120300038)) (node (lf 131953073684648) (lf 1008922871206674448) (lf 131953073684648) (lf 131953073684648)) (node (lf 1007711) (lf 136351522422836) (lf 1007711) (lf 1007711)) (node (lf 112434528969722038816768052) (lf 1062963871671484496) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705065) (lf 8264916056523206393896) (lf 8120705065) (lf 8120705065)) (node (lf 106994141370981130044981282) (lf 1080980466318344256) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8121147497) (lf 8707800026287440527368) (lf 8121147497) (lf 8121147497))) (node (node (lf 1835166) (lf 1116991671687995444) (lf 1835166) (lf 1835166)) (node (lf 11953940565910847266882) (lf 9150368781461153497132) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 136904835915977) (lf 9372026971011221946454) (lf 136904835915977) (lf 136904835915977)) (node (lf 1157563659344281824) (lf 8560027918612425900046) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8560226089090658467876) (lf 872488965)) (node (lf 15772016811) (lf 819750793317302288) (lf 15772016811) (lf 15772016811)) (node (lf 14430134419) (lf 131953073193006) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 1044920335768289302) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 13624270987) (lf 3457393) (lf 1153052362329145452) (lf 13624270987)) (node (lf 29140480991253) (lf 9150341752166807830558) (lf 29140480991253) (lf 29140480991253)) (node (lf 1663131) (lf 12214337590) (lf 1663131) (lf 1663131)) (node (lf 139104664330421) (lf 1099008061853302892) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836371475) (lf 783718705078321192) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 7379517376979811090472) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 131954818023496) (lf 7047258149) (lf 7047258149)) (node (lf 140754200461544) (lf 1152999579327774732) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 88255274414894044026257412) (lf 109962102112320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1646727) (lf 954857684640202796) (lf 1646727) (lf 1646727)) (node (lf 9150666052578913616040) (lf 1130493675550572552) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490055) (lf 8781587005880947834894) (lf 3490055) (lf 3490055)))) (node (node (node (lf 13221601413) (lf 3162443) (lf 8560172046994641551398) (lf 13221601413)) (node (lf 15906218149) (lf 1116991671687872528) (lf 15906218149) (lf 15906218149)) (node (lf 1098999269653364884) (lf 9298239972726016966702) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507057856721) (lf 1130531060825522212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 25839664226315) (lf 3375485) (lf 25839664226315) (lf 25839664226315)) (node (lf 9002857884217955877012) (lf 9297969747952281223198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338079) (lf 123157516910646) (lf 6510338079) (lf 6510338079)) (node (lf 69826975162455) (lf 1152998479547695112) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14429642887) (lf 819749701120606252) (lf 14429642887) (lf 14429642887)) (node (lf 499765) (lf 7822320299542938452008) (lf 499765) (lf 499765)) (node (lf 16443547813) (lf 123159530176596) (lf 16443547813) (lf 16443547813)) (node (lf 9445872513900345000124) (lf 8560172032700990390284) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 30239724216359) (lf 14227767363) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 136350985551916) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722662957) (lf 698136016963354636) (lf 62129722662957) (lf 62129722662957)) (node (lf 3457297) (lf 8781388850795878055956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 9002947964452679057476) (lf 10134610055)) (node (lf 11745452199) (lf 138546787123216) (lf 11745452199) (lf 11745452199)) (node (lf 6510272597) (lf 1008905279020466228) (lf 6510272597) (lf 6510272597)) (node (lf 16443662515) (lf 1130537658029604902) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 98959536447504) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968320663) (lf 123155906297886) (lf 135801968320663) (lf 135801968320663)) (node (lf 17248821471) (lf 9372026953419035902006) (lf 17248821471) (lf 17248821471)) (node (lf 140204310421719) (lf 8560027915313891016712) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 156134677839884) (lf 11677491246) (lf 156134677839884) (lf 156134677839884)) (node (lf 8523341879) (lf 8265105207707556298792) (lf 8523341879) (lf 8523341879)) (node (lf 16040911015) (lf 139654083887216) (lf 16040911015) (lf 16040911015)) (node (lf 9445881521099197104318) (lf 7231790287708884205582) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 8486322024707295297670) (lf 1135023665269669972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712331) (lf 9150666019036560490540) (lf 1712331) (lf 1712331)) (node (lf 1135039063399415980) (lf 1130493675953225742) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3522845) (lf 7674584207470803320854) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 7674593222366639472676) (lf 1106053)) (node (lf 128104447385737) (lf 954855485616750608) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948553) (lf 9297978763947629002798) (lf 16174948553) (lf 16174948553)) (node (lf 16175194287) (lf 1130531059751780372) (lf 16175194287) (lf 16175194287))) (node (node (lf 11342520453) (lf 3195245) (lf 1153052360450097232) (lf 11342520453)) (node (lf 1466419) (lf 1144030862041055248) (lf 1466419) (lf 1466419)) (node (lf 1810643) (lf 9150539922645040398388) (lf 1810643) (lf 1810643)) (node (lf 136905641320629) (lf 1130538760359821392) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3556941829) (lf 89620801388574) (lf 3556941829) (lf 3556941829)) (node (lf 499763) (lf 7379481348182792060968) (lf 499763) (lf 499763)) (node (lf 1876131) (lf 1080981565829988416) (lf 1876131) (lf 1876131)) (node (lf 8121131113) (lf 1153035862943596552) (lf 8121131113) (lf 8121131113))) (node (node (lf 352291) (lf 900819991971561526) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 98967589650476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 136904835899593) (lf 9372081019704308629600) (lf 136904835899593) (lf 136904835899593)) (node (lf 3219847) (lf 7231871352502177021966) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 9076734923155465437220) (lf 1409392645)) (node (lf 59926403964941) (lf 1008901980485435408) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241820693) (lf 8265096203806836424750) (lf 6241820693) (lf 6241820693)) (node (lf 1657386792662171728) (lf 1130537656955863062) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1140957189) (lf 3228021) (lf 1153056760509939822) (lf 1140957189)) (node (lf 7852171285) (lf 8264916051025648255006) (lf 7852171285) (lf 7852171285)) (node (lf 8389402717) (lf 1116992771199598646) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040563618382004) (lf 140754334613612) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10256632915856606773254) (lf 900812295390167080) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466523) (lf 8264961092519480180776) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 9298113886230101524552) (lf 7852564549) (lf 7852564549)) (node (lf 2089211) (lf 7674521151578461880332) (lf 2089211) (lf 2089211))) (node (node (lf 99517145063557) (lf 116559171977280) (lf 99517145063557) (lf 99517145063557)) (node (lf 1761415) (lf 1135001672419377196) (lf 1761415) (lf 1761415)) (node (lf 7449960523) (lf 1130511267736879112) (lf 7449960523) (lf 7449960523)) (node (lf 3260681) (lf 9076842997451894620174) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 8707800042780114944038) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 900819985864507408) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761367) (lf 819754092523339828) (lf 1761367) (lf 1761367)) (node (lf 16175177937) (lf 1130537657895387172) (lf 16175177937) (lf 16175177937))) (node (node (lf 81604190059559036492267526) (lf 3539325) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3691307031) (lf 9150404802561591132190) (lf 3691307031) (lf 3691307031)) (node (lf 15101321431) (lf 139650191573046) (lf 15101321431) (lf 15101321431)) (node (lf 113039213253971786519461942) (lf 9076437670186895654920) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 100615985488007) (lf 963864889196724268) (lf 100615985488007) (lf 100615985488007)) (node (lf 1024061) (lf 9298059825442386935848) (lf 1024061) (lf 1024061)) (node (lf 7449944167) (lf 139652204838996) (lf 7449944167) (lf 7449944167)) (node (lf 14093884496544902529086) (lf 8781587004781436207116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88859811084653856798556166) (lf 15033720928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495625) (lf 8265096202707324796972) (lf 13490495625) (lf 13490495625)) (node (lf 13429734148749317144620) (lf 1130517865075179532) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277077) (lf 8560036929110215540756) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3514795) (lf 1153049061109858372) (lf 1237127)) (node (lf 16040452263) (lf 1080973869248479248) (lf 16040452263) (lf 16040452263)) (node (lf 8120967255) (lf 109963242962996) (lf 8120967255) (lf 8120967255)) (node (lf 9224480056519836713138) (lf 1044942876092203076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 109955994902544) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986125593821334) (lf 139648580960286) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17248821457) (lf 1080973869248479296) (lf 17248821457) (lf 17248821457)) (node (lf 140204310323383) (lf 7231871349203642138632) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 1135002774548742190) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9371954888128416448552) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 9298122900026426048596) (lf 1908841) (lf 1908841)) (node (lf 141304359002337) (lf 6051207674188580175886) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 57727112241189) (lf 1135030262339436640) (lf 57727112241189) (lf 57727112241189)) (node (lf 1958091) (lf 9372080991117006307372) (lf 1958091) (lf 1958091)) (node (lf 69826572574827) (lf 936833944174329870) (lf 69826572574827) (lf 69826572574827)) (node (lf 3490079) (lf 1153011674626949142) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 9076545771971115532324) (lf 1138823)) (node (lf 3154485291) (lf 810742494416699408) (lf 3154485291) (lf 3154485291)) (node (lf 1728595) (lf 963865983540789294) (lf 1728595) (lf 1728595)) (node (lf 17114718439) (lf 1130537656821645332) (lf 17114718439) (lf 17114718439))) (node (node (lf 900812293645844612) (lf 3342701) (lf 9003074085033454960744) (lf 900812293645844612)) (node (lf 12148170899) (lf 1144037459110920208) (lf 12148170899) (lf 12148170899)) (node (lf 1827027) (lf 9298122882434240004148) (lf 1827027) (lf 1827027)) (node (lf 139104933028069) (lf 1130533264412213352) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14295408787) (lf 954852741804097566) (lf 14295408787) (lf 14295408787)) (node (lf 417835) (lf 810740296198815784) (lf 417835) (lf 417835)) (node (lf 1990891) (lf 1117015860944044096) (lf 1990891) (lf 1990891)) (node (lf 136905775554793) (lf 1153049057083326472) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1400995) (lf 963870386754863158) (lf 1400995) (lf 1400995)) (node (lf 125908377182341) (lf 9371756731943835041836) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803241) (lf 698134917183275016) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293443) (lf 8781397854696597929998) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 9003056033251550101540) (lf 4630683653)) (node (lf 11068532857727317475340) (lf 1144009971319816208) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 64327135043605) (lf 9371900848231422787630) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363565) (lf 747687708499165220) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 94567463469188) (lf 3211639) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702322573461) (lf 7895990176750040891422) (lf 134702322573461) (lf 134702322573461)) (node (lf 1024093) (lf 7822320307239519846454) (lf 1024093) (lf 1024093)) (node (lf 2023543) (lf 1130538762775740532) (lf 2023543) (lf 2023543))) (node (node (lf 10256777044239291965446) (lf 1080956277062172707) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056347) (lf 9371765736944066543656) (lf 2056347) (lf 2056347)) (node (lf 15906709733) (lf 9298122893429356281928) (lf 15906709733) (lf 15906709733)) (node (lf 14020088513050675216444) (lf 7674584201973245181964) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125905692565637) (lf 136350381572160) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416069) (lf 8855337969871575646252) (lf 5436416069) (lf 5436416069)) (node (lf 15906726059) (lf 1130531058946473992) (lf 15906726059) (lf 15906726059)) (node (lf 3195149) (lf 6051207677487115059220) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3277145) (lf 1153035864956862502) (lf 2617319431)) (node (lf 61026049810471) (lf 1080963973643681808) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003799) (lf 8264961099116549947444) (lf 65426781003799) (lf 65426781003799)) (node (lf 17248952529) (lf 1130511269750145062) (lf 17248952529) (lf 17248952529))) (node (node (lf 9961448981879698046982) (lf 3473791) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633258007) (lf 1116979577060065310) (lf 65424633258007) (lf 65424633258007)) (node (lf 17114587351) (lf 9371900852629469298742) (lf 17114587351) (lf 17114587351)) (node (lf 136905775538391) (lf 8707529810309797806088) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10134659209) (lf 1144008874291871788) (lf 10134659209) (lf 10134659209)) (node (lf 138551150149804) (lf 131952670539816) (lf 138551150149804) (lf 138551150149804)) (node (lf 7449927719) (lf 138552827412566) (lf 7449927719) (lf 7449927719)) (node (lf 141304358953199) (lf 8707908114877520871436) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 127005338443943) (lf 16644333688) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107132035269) (lf 8265105209906579554348) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057873069) (lf 1130533258238197772) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211543) (lf 8707800032884510294036) (lf 3211543) (lf 3211543)))) (node (node (node (lf 40133315338247) (lf 3228003) (lf 1153052359644790852) (lf 40133315338247)) (node (lf 96218744414351) (lf 14227767312) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120868937) (lf 8855337974269622157364) (lf 8120868937) (lf 8120868937)) (node (lf 68727329415221) (lf 1130534361507938372) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1225023080250834952) (lf 548880) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 3691421737) (lf 9371909846634584522782) (lf 3691421737) (lf 3691421737)) (node (lf 942181) (lf 14362001472) (lf 942181) (lf 942181)) (node (lf 9372063017957968363702) (lf 9002758780282980319240) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1288081174635470870) (lf 900818892459933748) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17114325167) (lf 9298275998224501112872) (lf 17114325167) (lf 17114325167)) (node (lf 108807751488355205487820872) (lf 9371954912317672259668) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 141304224751857) (lf 8559964868217642598414) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 2751766537) (lf 1135043456478969976) (lf 2751766537) (lf 2751766537)) (node (lf 1826959) (lf 8264952088618760306734) (lf 1826959) (lf 1826959)) (node (lf 69826438291503) (lf 1062934733740933134) (lf 69826438291503) (lf 69826438291503)) (node (lf 3309861) (lf 7674728322658879438870) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 1153035863883120662) (lf 155653)) (node (lf 92919941079177) (lf 10603446288) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 7379517380278345973806) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194347) (lf 1130485979774369812) (lf 16175194347) (lf 16175194347))) (node (node (lf 9740205138888510980100) (lf 3178857) (lf 9003056057440805912656) (lf 9740205138888510980100)) (node (lf 16174669993) (lf 16912449552) (lf 16174669993) (lf 16174669993)) (node (lf 1549304248956256328) (lf 117659824472116) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 68727329169461) (lf 140754334285892) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 138549404860432) (lf 12013723795) (lf 12013723795)) (node (lf 4362510377) (lf 6715389554328785485864) (lf 4362510377) (lf 4362510377)) (node (lf 942187) (lf 17046683712) (lf 942187) (lf 942187)) (node (lf 2039929) (lf 9002893888271801679880) (lf 2039929) (lf 2039929))) (node (node (lf 12819095695) (lf 1008905283517022260) (lf 12819095695) (lf 12819095695)) (node (lf 680003) (lf 7895990184446622285868) (lf 680003) (lf 680003)) (node (lf 108807751488355205353373736) (lf 9372081013107238862932) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 1157564759124410592) (lf 6125057700878335901710) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1335443) (lf 3277113) (lf 9002893903664964468772) (lf 1335443)) (node (lf 11611234443) (lf 1135001672419213328) (lf 11611234443) (lf 11611234443)) (node (lf 16309199059) (lf 116559910174766) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 1130494776001740822) (lf 1974385) (lf 1974385))) (node (node (lf 9597722763) (lf 3309935) (lf 1153055660595642472) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 756691603112132638) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 9298239976024551850036) (lf 2056403) (lf 2056403)) (node (lf 136905641074869) (lf 140754334580840) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087049461892) (lf 1134996726899245086) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548443) (lf 9150395800859894513704) (lf 1548443) (lf 1548443)) (node (lf 7315726437) (lf 116561655005256) (lf 7315726437) (lf 7315726437)) (node (lf 140754200477940) (lf 1153055654153191432) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 88255274414894044227608610) (lf 1116992771199623222) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 125358554259588) (lf 8264961094718503436332) (lf 125358554259588) (lf 125358554259588)) (node (lf 8855486620552901755048) (lf 1130484879457419272) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3514795) (lf 8781532962685419290638) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 1153052357497307172) (lf 13221568645)) (node (lf 15906218155) (lf 954862082686615568) (lf 15906218155) (lf 15906218155)) (node (lf 134704470204565) (lf 9298167915131978907694) (lf 134704470204565) (lf 134704470204565)) (node (lf 17248952559) (lf 936838890701586468) (lf 17248952559) (lf 17248952559))) (node (node (lf 11543879812) (lf 3342711) (lf 11543879812) (lf 11543879812)) (node (lf 1098981675319574692) (lf 7822230222052832739358) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1826911) (lf 9371846809433940754486) (lf 1826911) (lf 1826911)) (node (lf 66528440148023) (lf 8559919828922833928200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12282224791) (lf 1144006675268616232) (lf 12282224791) (lf 12282224791)) (node (lf 532541) (lf 1134999473396121640) (lf 532541) (lf 532541)) (node (lf 15906676933) (lf 9372062992111659581512) (lf 15906676933) (lf 15906676933)) (node (lf 139104664527069) (lf 7231871351402665394188) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8412526037914533249156) (lf 13422362691) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 117659287601196) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930667) (lf 1130538755527983112) (lf 68727060930667) (lf 68727060930667)) (node (lf 3260687) (lf 7231862348601457147924) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9597689991) (lf 3490139) (lf 1153055656166457382) (lf 9597689991)) (node (lf 11142328842320922066958) (lf 116553870213136) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14967038103) (lf 900818886352961588) (lf 14967038103) (lf 14967038103)) (node (lf 7718199347) (lf 1062940781927301158) (lf 7718199347) (lf 7718199347))) (node (node (lf 10671480967) (lf 92369915805712) (lf 10671480967) (lf 10671480967)) (node (lf 105015642742935) (lf 9371846796239801221150) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 9298167919530025418806) (lf 1843297) (lf 1843297)) (node (lf 136905775440087) (lf 6125057697579801018376) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269907) (lf 900815587817930787) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 8855392010868080934952) (lf 8523358271) (lf 8523358271)) (node (lf 15638257831) (lf 139653010145376) (lf 15638257831) (lf 15638257831)) (node (lf 9445881521099734106334) (lf 5534689832924518449166) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8486322024707362447522) (lf 17046986878) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1925323) (lf 9150593961442522431532) (lf 1925323) (lf 1925323)) (node (lf 139104127590573) (lf 140754333827084) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391773) (lf 9076861015148939018260) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548871) (lf 3309867) (lf 1153051257046138902) (lf 548871)) (node (lf 128104447402121) (lf 92363272028176) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271052884049936) (lf 8264961095818015064110) (lf 1513271052884049936) (lf 1513271052884049936)) (node (lf 132507192058031) (lf 1130511268542185492) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9740205152083120300036) (lf 3309929) (lf 9076861048134287851600) (lf 9740205152083120300036)) (node (lf 16107552940) (lf 1080980466318344208) (lf 16107552940) (lf 16107552940)) (node (lf 1007691) (lf 138550545711156) (lf 1007691) (lf 1007691)) (node (lf 112434676557187076642734132) (lf 1130533262801600592) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1220629) (lf 783715955963707422) (lf 1220629) (lf 1220629)) (node (lf 1405189058061565992) (lf 9150359772062875484200) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1892581) (lf 1117009263874179136) (lf 1892581) (lf 1892581)) (node (lf 8121147497) (lf 8781587002582412951560) (lf 8121147497) (lf 8121147497))) (node (node (lf 1335331) (lf 1135006073083625524) (lf 1335331) (lf 1335331)) (node (lf 11953868501719538221060) (lf 9297942734051098345516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 136904835915945) (lf 9372062999808240975958) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162371) (lf 9002749776382260445198) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3473723) (lf 8707800041680603316260) (lf 1409359877)) (node (lf 15771984011) (lf 900815587817930768) (lf 15771984011) (lf 15771984011)) (node (lf 16309182611) (lf 136351119769646) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 1130531059885998102) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 9076897092324469669996) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 9371702681051725103134) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956932425629850) (lf 954863182198341686) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 134705544077493) (lf 1130537662727225452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 30238650327047) (lf 810740302842593320) (lf 30238650327047) (lf 30238650327047)) (node (lf 1564827) (lf 100066832859176) (lf 1564827) (lf 1564827)) (node (lf 7852630117) (lf 136352864600136) (lf 7852630117) (lf 7852630117)) (node (lf 1024123) (lf 6051198665889813790732) (lf 1024123) (lf 1024123))) (node (node (lf 99517413531813) (lf 524323) (lf 99517413531813) (lf 99517413531813)) (node (lf 15503909065) (lf 1008900880973955116) (lf 15503909065) (lf 15503909065)) (node (lf 7449976939) (lf 747682759421771784) (lf 7449976939) (lf 7449976939)) (node (lf 3178761) (lf 9076734911060837531662) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3244363) (lf 9002893904764476096550) (lf 11074183301)) (node (lf 12684992653) (lf 1135006070465789968) (lf 12684992653) (lf 12684992653)) (node (lf 1098995421161226388) (lf 9372026949020989390894) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16175177961) (lf 1062939682415673380) (lf 16175177961) (lf 16175177961))) (node (node (lf 17043571204103) (lf 3391869) (lf 17043571204103) (lf 17043571204103)) (node (lf 1098981675319459988) (lf 819741997895434270) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8523604055) (lf 131953610063926) (lf 8523604055) (lf 8523604055)) (node (lf 69826975162423) (lf 6124958618387998687240) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 14429905047) (lf 94568939257900) (lf 14429905047) (lf 14429905047)) (node (lf 8389107765) (lf 7896107275837910876200) (lf 8389107765) (lf 8389107765)) (node (lf 15369543845) (lf 131955623329876) (lf 15369543845) (lf 15369543845)) (node (lf 9445872513899808129212) (lf 1153029266142167052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 25841275035655) (lf 14362001443) (lf 25841275035655) (lf 25841275035655)) (node (lf 7047028745) (lf 138550008840236) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930605) (lf 1130484879725854732) (lf 68727060930605) (lf 68727060930605)) (node (lf 3490065) (lf 9076536755975767752724) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 9076734940747651481668) (lf 11208351879)) (node (lf 11745452175) (lf 13422362640) (lf 11745452175) (lf 11745452175)) (node (lf 5839167561) (lf 1080962874132135988) (lf 5839167561) (lf 5839167561)) (node (lf 16577880275) (lf 1130538757541249062) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 98966985670672) (lf 9346855575561) (lf 9346855575561)) (node (lf 855784546461073558) (lf 131951999451166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 141302345474257) (lf 9298276005921082507318) (lf 141302345474257) (lf 141302345474257)) (node (lf 140204310421687) (lf 8707601867903835865096) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 156136825651220) (lf 954858789453594670) (lf 156136825651220) (lf 156136825651220)) (node (lf 4228243487) (lf 8855401018067335692328) (lf 4228243487) (lf 4228243487)) (node (lf 2023655) (lf 138555109113976) (lf 2023655) (lf 2023655)) (node (lf 9408965512754617893054) (lf 7674512145478718750734) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1384489) (lf 1144030864524427348) (lf 1384489) (lf 1384489)) (node (lf 1827025) (lf 9298239971626505338924) (lf 1827025) (lf 1827025)) (node (lf 1135037413930598572) (lf 747682759824424974) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3359007) (lf 8560027923010472411158) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 8560036937906308562980) (lf 1138821)) (node (lf 15637749897) (lf 1080956277062172688) (lf 15637749897) (lf 15637749897)) (node (lf 16175079633) (lf 9371765740242601426990) (lf 16175079633) (lf 16175079633)) (node (lf 17114718443) (lf 1062934734143586324) (lf 17114718443) (lf 17114718443))) (node (node (lf 13490004101) (lf 3244397) (lf 1153055658985029712) (lf 13490004101)) (node (lf 3691421747) (lf 1117010363385823248) (lf 3691421747) (lf 3691421747)) (node (lf 1810635) (lf 9298113875234985246772) (lf 1810635) (lf 1810635)) (node (lf 139104664576213) (lf 140751448268880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 900809546275553310) (lf 5704687637) (lf 5704687637)) (node (lf 499755) (lf 8264925063722461151272) (lf 499755) (lf 499755)) (node (lf 1925351) (lf 1117010363385823296) (lf 1925351) (lf 1925351)) (node (lf 991349) (lf 8707908112678497615880) (lf 991349) (lf 991349))) (node (node (lf 417827) (lf 12215148598) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 7822230229749414133804) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835899561) (lf 9298276037806919712880) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227907) (lf 7674593210272011567118) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 1153035864822644772) (lf 2483134469)) (node (lf 59926403915789) (lf 1080959575597105168) (lf 59926403915789) (lf 59926403915789)) (node (lf 7852433477) (lf 8855392014166615818286) (lf 7852433477) (lf 7852433477)) (node (lf 1657386792662138960) (lf 1130538756467507222) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 24740152582149) (lf 3277173) (lf 1153056760912593012) (lf 24740152582149)) (node (lf 64324987297813) (lf 9150359766565317345310) (lf 64324987297813) (lf 64324987297813)) (node (lf 794717) (lf 1135007169977516086) (lf 794717) (lf 794717)) (node (lf 9150688575524852891828) (lf 1130537662861443182) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10256777031044682629126) (lf 11274616867) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2056371) (lf 8855256902879259574312) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 9371900862525073948744) (lf 7852564517) (lf 7852564517)) (node (lf 2056435) (lf 1153003977374351372) (lf 2056435) (lf 2056435))) (node (node (lf 125906229469349) (lf 117658683621440) (lf 125906229469349) (lf 125906229469349)) (node (lf 1892487) (lf 109962706092076) (lf 1892487) (lf 1892487)) (node (lf 7449960491) (lf 936833943771676680) (lf 7449960491) (lf 7449960491)) (node (lf 3293449) (lf 1153049057485979662) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3244369) (lf 8781587019075087368230) (lf 1105927)) (node (lf 8707709974640019669132) (lf 12214255632) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7986667603) (lf 7379517383576880857140) (lf 7986667603) (lf 7986667603)) (node (lf 141303419314385) (lf 1130538757407031332) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9961376916589078724614) (lf 3359103) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 7986405415) (lf 9371765731446508404766) (lf 7986405415) (lf 7986405415)) (node (lf 1843423) (lf 8855392018564662329398) (lf 1843423) (lf 1843423)) (node (lf 113038991888536552793096246) (lf 1152999579059339272) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 118209782210711) (lf 1008900885470511148) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058221) (lf 9371846801737359360040) (lf 12685058221) (lf 12685058221)) (node (lf 7986815079) (lf 123159664394326) (lf 7986815079) (lf 7986815079)) (node (lf 14093884496544902398014) (lf 9002947933666353479692) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811120682653817520134) (lf 15033172035) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 8855392013067104190508) (lf 15638077641) (lf 15638077641)) (node (lf 13429788193594314407980) (lf 1044920335097200652) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3293461) (lf 1153012774004375572) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3539297) (lf 9003074065242245660740) (lf 1368199)) (node (lf 12819226767) (lf 1117002666804314128) (lf 12819226767) (lf 12819226767)) (node (lf 8120885321) (lf 7822320306140008218676) (lf 8120885321) (lf 8120885321)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 109962102112272) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1107989974220062870) (lf 9150539910550412492830) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1153045214564942032) (lf 1117002666804314176) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 140204310192311) (lf 7674593206973476683784) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 34636696838159) (lf 1144009973803499566) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819292319) (lf 9150666016837537234984) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642313) (lf 9371909876321398472788) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304358969585) (lf 6124994650483552600078) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2751782921) (lf 1117024659922944112) (lf 2751782921) (lf 2751782921)) (node (lf 1663119) (lf 6715425586424339398702) (lf 1663119) (lf 1663119)) (node (lf 69826572574823) (lf 1130517865209397262) (lf 69826572574823) (lf 69826572574823)) (node (lf 3178789) (lf 7674593214670058078230) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 1153012775078117412) (lf 1204359)) (node (lf 7181017131) (lf 11543085072) (lf 7181017131) (lf 7181017131)) (node (lf 5839167571) (lf 1008901980485582894) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 1130538756333289492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1138699) (lf 3162479) (lf 9076861061328427384936) (lf 1138699)) (node (lf 16308936883) (lf 1135039055815114768) (lf 16308936883) (lf 16308936883)) (node (lf 1827019) (lf 8855446060660679245876) (lf 1827019) (lf 1827019)) (node (lf 139104933028053) (lf 1130534363923857512) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12147925125) (lf 963859941058854942) (lf 12147925125) (lf 12147925125)) (node (lf 11585104751533025017898) (lf 7379508369780556333096) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1925283) (lf 1135030259721961536) (lf 1925283) (lf 1925283)) (node (lf 141303956300009) (lf 9003074032256896827400) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1466531) (lf 1008906383028650038) (lf 1466531) (lf 1466531)) (node (lf 125358554284229) (lf 819749694476828716) (lf 125358554284229) (lf 125358554284229)) (node (lf 132506789159081) (lf 1130480481410842632) (lf 132506789159081) (lf 132506789159081)) (node (lf 3318163) (lf 9076545759876487626766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 9076843009546522525732) (lf 4630814725)) (node (lf 11068532865973856059404) (lf 819754091852234768) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134704470319301) (lf 8855401021365870575662) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107217) (lf 1130494776941264932) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9463480452) (lf 3228023) (lf 9463480452) (lf 9463480452)) (node (lf 103915996881045) (lf 8264925058224903012382) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101305045) (lf 7896107283534492270646) (lf 15101305045) (lf 15101305045)) (node (lf 69827109511283) (lf 140754334679156) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 10671546515) (lf 1080956280485314600) (lf 10671546515) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 11274813480) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443580645) (lf 9371909869724328706120) (lf 16443580645) (lf 16443580645)) (node (lf 14020088513050138345532) (lf 8560027917512914272268) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229436549) (lf 138549404860480) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874309) (lf 9150485875051465343020) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 1062934733338279944) (lf 16040943819) (lf 16040943819)) (node (lf 3244301) (lf 7231799298206673846292) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3293529) (lf 8707908129171172032550) (lf 1543626759)) (node (lf 34637770711055) (lf 1116992771199516688) (lf 34637770711055) (lf 34637770711055)) (node (lf 16577650899) (lf 8855256909476329340980) (lf 16577650899) (lf 16577650899)) (node (lf 9445818464107210014928) (lf 936839992360697894) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 96217938911371) (lf 3506559) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424633159703) (lf 109961766567966) (lf 65424633159703) (lf 65424633159703)) (node (lf 14967038111) (lf 8855401025763917086774) (lf 14967038111) (lf 14967038111)) (node (lf 136905775538359) (lf 1153002877594271752) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1237129) (lf 810743601377476654) (lf 1237129) (lf 1237129)) (node (lf 1564735) (lf 136350717116456) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 139652339056726) (lf 7986798631) (lf 7986798631)) (node (lf 141304358953183) (lf 9003056020057410568204) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 100616656707719) (lf 16643981379) (lf 100616656707719) (lf 100616656707719)) (node (lf 114912455598217) (lf 8855401020266358947884) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 1071941932861472780) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277079) (lf 8781587009179482718228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 22541129293829) (lf 3260771) (lf 1153055658179723332) (lf 22541129293829)) (node (lf 131403384938639) (lf 14362001424) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120967241) (lf 9150485879449511854132) (lf 8120967241) (lf 8120967241)) (node (lf 68727597867093) (lf 1130537660042870852) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1204243) (lf 116559171977232) (lf 1204243) (lf 1204243)) (node (lf 8120623157) (lf 9298167906335885885470) (lf 8120623157) (lf 8120623157)) (node (lf 827459) (lf 15033172032) (lf 827459) (lf 827459)) (node (lf 9372063017957968232630) (lf 1153012773199069192) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1288081174635470862) (lf 12080930868) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 17114325151) (lf 9372080988917983051816) (lf 17114325151) (lf 17114325151)) (node (lf 108807751488355205487820840) (lf 9150666041026793046100) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 141304224751841) (lf 8707538820807587446798) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 7046766629) (lf 1144050655733727352) (lf 7046766629) (lf 7046766629)) (node (lf 1958031) (lf 8855247898978539700270) (lf 1958031) (lf 1958031)) (node (lf 110621361578709332567834670) (lf 1130533258372415502) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3326245) (lf 1153029266813255702) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 8707908120375079010326) (lf 286725)) (node (lf 128104447402149) (lf 783718697226534928) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843385361) (lf 100067235512366) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192090799) (lf 738675560972320788) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 79791760605864921497911300) (lf 3211625) (lf 9076843033735778336848) (lf 79791760605864921497911300)) (node (lf 16174653609) (lf 17046683664) (lf 16174653609) (lf 16174653609)) (node (lf 778333) (lf 123157382692916) (lf 778333) (lf 778333)) (node (lf 112434676557187077582389300) (lf 1044949473161969744) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161207443) (lf 139648916504592) (lf 14161207443) (lf 14161207443)) (node (lf 8120705077) (lf 774711499179786280) (lf 8120705077) (lf 8120705077)) (node (lf 876611) (lf 963886874261880896) (lf 876611) (lf 876611)) (node (lf 8121147509) (lf 1153029265873731592) (lf 8121147509) (lf 8121147509))) (node (node (lf 8191210140077751713934) (lf 1080962877555081268) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1613893) (lf 8264925065921484406828) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 9298167937122211463254) (lf 136905372803303) (lf 136905372803303)) (node (lf 1157564759124345056) (lf 7231862345302922264590) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 729663413244969092) (lf 3309881) (lf 9076680879959936892964) (lf 729663413244969092)) (node (lf 15772000427) (lf 1144008871808172048) (lf 15772000427) (lf 15772000427)) (node (lf 14295916691) (lf 117659421818926) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 1130511268676403222) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624254603) (lf 3342703) (lf 1153056760107286632) (lf 13624254603)) (node (lf 1482805) (lf 92369580261406) (lf 1482805) (lf 1482805)) (node (lf 1728667) (lf 9372062981116543303732) (lf 1728667) (lf 1728667)) (node (lf 139104664461525) (lf 1071986464089030764) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 9297969753449839362088) (lf 2056381) (lf 2056381)) (node (lf 7852597349) (lf 117661166649416) (lf 7852597349) (lf 7852597349)) (node (lf 136905708437736) (lf 1153056753664835592) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274378863047984037892) (lf 1135007172595253302) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1761481) (lf 9150404810258172526636) (lf 1761481) (lf 1761481)) (node (lf 9150634525732254580904) (lf 1130485978969063432) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3547567) (lf 1153029266276384782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 1153055656032239652) (lf 10000375941)) (node (lf 12684992677) (lf 1008905279020367888) (lf 12684992677) (lf 12684992677)) (node (lf 1098999269653364932) (lf 9371954891426951331886) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16175194321) (lf 1130517866685792292) (lf 16175194321) (lf 16175194321))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574676) (lf 8855247890182446678046) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510338135) (lf 116560447045686) (lf 6510338135) (lf 6510338135)) (node (lf 69826975260759) (lf 9002641686692668473352) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14429708439) (lf 783720904101576748) (lf 14429708439) (lf 14429708439)) (node (lf 8389140541) (lf 1144006672785080360) (lf 8389140541) (lf 8389140541)) (node (lf 15906676901) (lf 9372081006510169096264) (lf 15906676901) (lf 15906676901)) (node (lf 9445872513900345131228) (lf 7674593209172499939340) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113556504708) (lf 1117002666804314179) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094345) (lf 123156845821996) (lf 7047094345) (lf 7047094345)) (node (lf 68726792478765) (lf 140747891343368) (lf 68726792478765) (lf 68726792478765)) (node (lf 3375377) (lf 7674584206371291693076) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 8560226106682844512324) (lf 11208302727)) (node (lf 11142328850567594852366) (lf 123151745286160) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16577650839) (lf 12080119860) (lf 16577650839) (lf 16577650839)) (node (lf 16577896691) (lf 1130533259983028262) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 94560953065488) (lf 11745222791) (lf 11745222791)) (node (lf 135802505322663) (lf 116558836432926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1585320401457348688) (lf 9371954895824997842998) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775440055) (lf 7231862342004387381256) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269899) (lf 900815593925050414) (lf 1269899) (lf 1269899)) (node (lf 4228309039) (lf 9150539916047970631720) (lf 4228309039) (lf 4228309039)) (node (lf 16577847527) (lf 136355548954736) (lf 16577847527) (lf 16577847527)) (node (lf 9445881521099734106302) (lf 6051198666989325418510) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8486285992611741450374) (lf 17046683715) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663115) (lf 9298167914032467279916) (lf 1663115) (lf 1663115)) (node (lf 1135039063399416036) (lf 698140415144149006) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473693) (lf 6125057705276382412822) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548875) (lf 3326251) (lf 1153052356557783062) (lf 548875)) (node (lf 11342749833) (lf 900812289282998288) (lf 11342749833) (lf 11342749833)) (node (lf 12396716473473078722576) (lf 8855256906177794457646) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114734831) (lf 1130517865612050452) (lf 17114734831) (lf 17114734831))) (node (node (lf 11342520455) (lf 3342697) (lf 1153051260938453072) (lf 11342520455)) (node (lf 16107552936) (lf 1117009263874179088) (lf 16107552936) (lf 16107552936)) (node (lf 12765696389844770111562) (lf 139650057355316) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 139104933028083) (lf 1130534362313244752) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3556941843) (lf 810737553727979550) (lf 3556941843) (lf 3556941843)) (node (lf 1405189058732671016) (lf 6715398561528040243240) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1925349) (lf 1135023662652096576) (lf 1925349) (lf 1925349)) (node (lf 991351) (lf 9002947931467330224136) (lf 991351) (lf 991351))) (node (node (lf 303139) (lf 1144013272338382900) (lf 303139) (lf 303139)) (node (lf 11953940559313576148996) (lf 9371729710346070769708) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803301) (lf 9298240000213807661152) (lf 136905372803301) (lf 136905372803301)) (node (lf 3187075) (lf 9076536752677232869390) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3506491) (lf 8781587017975575740452) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 11677319184) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1089988771796639890) (lf 138550143057966) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1657386792662171752) (lf 1062934734277804054) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1155085) (lf 3178869) (lf 1153055660864077932) (lf 1155085)) (node (lf 3557072917) (lf 7379472335485979164702) (lf 3557072917) (lf 3557072917)) (node (lf 1810525) (lf 1008906378532094006) (lf 1810525) (lf 1810525)) (node (lf 9298276040563618513108) (lf 1108015261108060268) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 47830836371463) (lf 819747502097350696) (lf 47830836371463) (lf 47830836371463)) (node (lf 2056383) (lf 7822239234749645635624) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 138551887888456) (lf 7315693637) (lf 7315693637)) (node (lf 1040507) (lf 7674512144379207122956) (lf 1040507) (lf 1040507))) (node (node (lf 95119098552453) (lf 1335360) (lf 95119098552453) (lf 95119098552453)) (node (lf 14430052487) (lf 1080958476085624876) (lf 14430052487) (lf 14430052487)) (node (lf 7315742795) (lf 1130494775062216712) (lf 7315742795) (lf 7315742795)) (node (lf 3211529) (lf 1153035863346249742) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 1153029267886997542) (lf 13221666949)) (node (lf 15906349229) (lf 1144013269854748688) (lf 15906349229) (lf 15906349229)) (node (lf 9003002017000365523092) (lf 9298276001523035996206) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 1130533259848810532) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 25840603766799) (lf 3416479) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 100066161770526) (lf 1499191) (lf 1499191)) (node (lf 6376054815) (lf 136351656640566) (lf 6376054815) (lf 6376054815)) (node (lf 69826975031351) (lf 7674485120582419595272) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 100615985488019) (lf 11543085091) (lf 100615985488019) (lf 100615985488019)) (node (lf 499757) (lf 8855337967672552390696) (lf 499757) (lf 499757)) (node (lf 9003074085041038983332) (lf 136353669906516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9335178535360133824700) (lf 8560226075896518934540) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 56628003266567) (lf 14362632278) (lf 56628003266567) (lf 56628003266567)) (node (lf 14027399365) (lf 139649520484396) (lf 14027399365) (lf 14027399365)) (node (lf 68726792429613) (lf 1130494775330652172) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178773) (lf 7231871355800711905300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3473761) (lf 1153035866970128452) (lf 1171591)) (node (lf 12819226791) (lf 954873077803057168) (lf 12819226791) (lf 12819226791)) (node (lf 8120885333) (lf 1116991671687970868) (lf 8120885333) (lf 8120885333)) (node (lf 16577880243) (lf 140754334040102) (lf 16577880243) (lf 16577880243))) (node (node (lf 44531361898509) (lf 100066497314832) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161190) (lf 136350046027806) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305041) (lf 13422362688) (lf 15101305041) (lf 15101305041)) (node (lf 135805995245751) (lf 9002749773083725561864) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 156136825651212) (lf 1008901984982138926) (lf 156136825651212) (lf 156136825651212)) (node (lf 8523341871) (lf 9150593959243499175976) (lf 8523341871) (lf 8523341871)) (node (lf 16577781927) (lf 139654620758136) (lf 16577781927) (lf 16577781927)) (node (lf 141304359002361) (lf 8781316789903305113614) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 2751782949) (lf 1117010366271782998) (lf 2751782949) (lf 2751782949)) (node (lf 1958097) (lf 9298276000423524368428) (lf 1958097) (lf 1958097)) (node (lf 1135039063399366828) (lf 1130494775464869902) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3408159) (lf 8781388851895389683734) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 8707610890496253411364) (lf 1204357)) (node (lf 1044928033423917192) (lf 1116985074618007568) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353737) (lf 900815587818078254) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485231) (lf 1130533258775068692) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 110512261111941) (lf 3260781) (lf 1153056758496673872) (lf 110512261111941)) (node (lf 92487031301390908245950482) (lf 1117015860944044048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056413) (lf 9371900851529957670964) (lf 2056413) (lf 2056413)) (node (lf 139104664576181) (lf 140754334384208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 10940039198) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 9371729708147047514152) (lf 516147) (lf 516147)) (node (lf 1990887) (lf 1144031961552699456) (lf 1990887) (lf 1990887)) (node (lf 991337) (lf 8781695088973470040072) (lf 991337) (lf 991337))) (node (node (lf 1351843) (lf 12214362166) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 8264952087519248678956) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474212521) (lf 9372063014101892137072) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260675) (lf 8560036925811680657422) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 8707908128071660404772) (lf 4630618117)) (node (lf 11068316684945203691532) (lf 1116988373152940048) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5704818709) (lf 9150539919346505515054) (lf 5704818709) (lf 5704818709)) (node (lf 1657386792527921232) (lf 140747891458070) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3020038157) (lf 3342709) (lf 3020038157) (lf 3020038157)) (node (lf 99517816152213) (lf 6715398556030482104350) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369941) (lf 1144014369366474806) (lf 8389369941) (lf 8389369941)) (node (lf 9298262528114529304756) (lf 1130538762373087342) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10256777044239291965458) (lf 11275624488) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1400987) (lf 9150404808059149271080) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 8855401035659521736776) (lf 6778560549) (lf 6778560549)) (node (lf 2056427) (lf 6125057699778824273932) (lf 2056427) (lf 2056427))) (node (node (lf 99517413499013) (lf 123156241842240) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200129670) (lf 7822320301741961707564) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040960235) (lf 1130517864806744072) (lf 16040960235) (lf 16040960235)) (node (lf 3326217) (lf 9076861011850404134926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3178841) (lf 9002947947960004640806) (lf 1006706695)) (node (lf 1433647) (lf 954863182198259728) (lf 1433647) (lf 1433647)) (node (lf 5839151127) (lf 100067638165556) (lf 5839151127) (lf 5839151127)) (node (lf 17248952553) (lf 140748495478820) (lf 17248952553) (lf 17248952553))) (node (node (lf 9961448974183116652550) (lf 3383707) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7986405399) (lf 10603724830) (lf 7986405399) (lf 7986405399)) (node (lf 17114603743) (lf 9150539923744552026166) (lf 17114603743) (lf 17114603743)) (node (lf 113039213253971785714155574) (lf 6051198663690790535176) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 7896026205551422750854) (lf 1116987276527599660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16980091061) (lf 116559507521576) (lf 16980091061) (lf 16980091061)) (node (lf 7047274535) (lf 131955757547606) (lf 7047274535) (lf 7047274535)) (node (lf 14093884496544365527102) (lf 9076734909961325903884) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120685952352403462) (lf 16107462768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399305) (lf 9150539918246993887276) (lf 14027399305) (lf 14027399305)) (node (lf 13429788193594314358828) (lf 1130531059214909452) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3326229) (lf 7674728321559367811092) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122313) (lf 3162467) (lf 9076861041537218084932) (lf 1122313)) (node (lf 16040583343) (lf 1135017065582231568) (lf 16040583343) (lf 16040583343)) (node (lf 6510256201) (lf 7896107282434980642868) (lf 6510256201) (lf 6510256201)) (node (lf 68727597867123) (lf 1062957274601717828) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1225023080250851340) (lf 286736) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 9076653868811560468630) (lf 9298113863140357341214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1135017065582231616) (lf 843877) (lf 843877)) (node (lf 135805189939383) (lf 8560036922513145774088) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 52228882882575) (lf 819754099167117364) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325175) (lf 9298239969427482083368) (lf 17114325175) (lf 17114325175)) (node (lf 66528037642281) (lf 8855446078252865290324) (lf 66528037642281) (lf 66528037642281)) (node (lf 141304358969569) (lf 7231799294908138962958) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 7046766631) (lf 1135039058432458864) (lf 7046766631) (lf 7046766631)) (node (lf 16040681615) (lf 98967723868206) (lf 16040681615) (lf 16040681615)) (node (lf 69826572574767) (lf 1044920335231418382) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195173) (lf 8560036930209727168534) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3309875) (lf 7674728330355460833316) (lf 1335431)) (node (lf 7181033515) (lf 954857684640038928) (lf 7181033515) (lf 7181033515)) (node (lf 7718215763) (lf 1135002771931004974) (lf 7718215763) (lf 7718215763)) (node (lf 16040911023) (lf 140747891441684) (lf 16040911023) (lf 16040911023))) (node (node (lf 1006739467) (lf 3211631) (lf 1153051262549065832) (lf 1006739467)) (node (lf 12282388627) (lf 1135043453861691408) (lf 12282388627) (lf 12282388627)) (node (lf 2056415) (lf 9150593965840568942644) (lf 2056415) (lf 2056415)) (node (lf 139104933028021) (lf 1130537662458789992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14295408773) (lf 1080953531370700830) (lf 14295408773) (lf 14295408773)) (node (lf 1564861) (lf 98967321215016) (lf 1564861) (lf 1564861)) (node (lf 1990819) (lf 1144037459110920256) (lf 1990819) (lf 1990819)) (node (lf 141303956283625) (lf 9076861008551869251592) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351717) (lf 1080963977066709046) (lf 1351717) (lf 1351717)) (node (lf 116561655931012) (lf 7379517379178834346028) (lf 116561655931012) (lf 116561655931012)) (node (lf 136904835670185) (lf 698136016694919176) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326211) (lf 1153012773601722382) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 1153049058962374692) (lf 9463472261)) (node (lf 11068532865973856010252) (lf 98960341893136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 117112149942421) (lf 9150548926545760272430) (lf 117112149942421) (lf 117112149942421)) (node (lf 16175194349) (lf 882795697320525860) (lf 16175194349) (lf 16175194349))) (node (node (lf 94567463469188) (lf 3252619) (lf 94567463469188) (lf 94567463469188)) (node (lf 134702859460773) (lf 6715425577628246376478) (lf 134702859460773) (lf 134702859460773)) (node (lf 16980386013) (lf 8855337975369133785142) (lf 16980386013) (lf 16980386013)) (node (lf 69827109511271) (lf 140754334695542) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 12282159251) (lf 1080956277062393896) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 954855485616947240) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 9150666034429723279432) (lf 15638241477) (lf 15638241477)) (node (lf 114852565098911132447113276) (lf 9002749775282748817420) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6641602578041397330052) (lf 139648916504640) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 9298059827641410191404) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 1130533257969762312) (lf 16040943787) (lf 16040943787)) (node (lf 3162383) (lf 7674521155976508391444) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617368583) (lf 3342681) (lf 1153049059096592422) (lf 2617368583)) (node (lf 61026049777679) (lf 1135007169977434128) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134423) (lf 9150404814656219037748) (lf 14430134423) (lf 14430134423)) (node (lf 1990771) (lf 1130517866820010022) (lf 1990771) (lf 1990771))) (node (node (lf 10671480971) (lf 3539327) (lf 10671480971) (lf 10671480971)) (node (lf 100617327796375) (lf 8855337962174994251806) (lf 100617327796375) (lf 100617327796375)) (node (lf 2089183) (lf 9371909859828724056118) (lf 2089183) (lf 2089183)) (node (lf 140204444672231) (lf 7674521149379438624776) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1220745) (lf 819750800632234030) (lf 1220745) (lf 1220745)) (node (lf 4362592311) (lf 138549740404776) (lf 4362592311) (lf 4362592311)) (node (lf 16040927463) (lf 131956428636256) (lf 16040927463) (lf 16040927463)) (node (lf 141304358953151) (lf 1153049057351761932) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 100617059360903) (lf 16912769148) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 9150548925446248644652) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104396091621) (lf 1130537656284774412) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293463) (lf 1153035863748902932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40133315338245) (lf 3309923) (lf 1153056757691367492) (lf 40133315338245)) (node (lf 8781505959233624260750) (lf 15033171984) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1549304248956272724) (lf 9298059832039456702516) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 68727597867061) (lf 1130538759554515012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1543675923) (lf 123156241842192) (lf 1543675923) (lf 1543675923)) (node (lf 4362526761) (lf 9371954882630858309662) (lf 4362526761) (lf 4362526761)) (node (lf 827427) (lf 16107044928) (lf 827427) (lf 827427)) (node (lf 9150697582724241866934) (lf 7674728314962298044424) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671546511) (lf 12080144436) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028284) (lf 6641611587432091074604) (lf 175926223028284) (lf 175926223028284)) (node (lf 108807456308923179341512744) (lf 9298239993616737894484) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 141304224686305) (lf 8781325797102559870990) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 57727112224777) (lf 1144052854756982908) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071978771065159822) (lf 9297969756748374245422) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13503521126143666995246) (lf 1130538755930636302) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3162407) (lf 8560226081394077073430) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p37257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20922fec0f3015e1ff42fe82cf00b2016c02b80551eca3fd48a291309ecb0b3c03c807b00b2016c02b8f751bdb016402b8055033215c489881e922760f3c1db83eb07e20fbc1f68de91bce3dfc135820b04060a140568f7b1ee64574256842b004e013c6f682af1ec9459e25684ef031545860cb8051004d3e661578dec8fa3045c3e888229bdb002c00085530e2e14ac8b345fd8ffa0b3c079807900f6016c02b807700aa17f48988ded209239747ca8e5f02fe03ac1fa83fb02b200540108fd102ae114c233845f074e4164256870f221e0e8c2a4853f0a9a1c9c10b8b509bdb0b3c89883f11f2637bc6f683ed07de0fac1e782cf22ae0edc28b856d0ac63e743878f99095a041c217843d02ae1c9c0c08d390eda1b3c6a24f99a2ba1e3c32d8f98a2af0f3c6f68def08ce117c7ce84ad0e1e45743c7865b0cb23e6610b916c8bfb455c3fe82cf01e6016c02b80551f3239747ca8e5f02fe0fd41fd916100b603cc02b91570ffa3e647ca807b00f2095c82481591fa209e482a83fb07ea397c72e845308ce117c1d39059095a1c3c887917120a617f482891738a7e0e728b8c545073945be2a283a4a21f10c4220910f0566415a7ccc257059e01e403d805b00ae01541f88f93079e0fac1f783ed1f3645bc1db850d0ada158c7ce8f970e1e17f47cc865308320e840c4801702ad45be1e78ded1bde119c22f8f9d095a1c3c8ae865b050a19648b6c72916a1455e1678055033215c40f480f300f201ec02b800b000205648ab82711eda09cc10582031f563ea47c487170aa645a2887c0090002443a3e8c8c90fa12276463889ca2af0b3c02a81990ae207a43fe805704e20a1410591571bee37e47d183cf22ba0edc8b5c3eb07da117c25651578e2e015c05787fd0ae20b3c02a80771be20edc233916a9be30fac138815908220f3c6f89157027a062a8b5c1990ae207a41058281050a0e9c20c84f30e5242f28b4c52b055e459e2c081a910ef457c443478f8a9a01441d045fd8ab2003400585250c4e16b42c088850f1e21dc44e850b0d9217f28a6c869108d1ff63fe82cf01e6016402d8055229a459c8988ff4a2cf0564079807b00b6015c02a91311f2a3f440bf80eb0042055c2298467222a1c3c82c514d859e1ff48a6805900b6015c02a91311eeb0fc47ba514d82b245328b2c4f30315445621b9114a21f045c8878480a2c721648afc8c90fed453603c807b00b6015c02a913107d60fc41f783ed1bde37b47b48f9b086e45347cb865907aa457a8aac45309011ff616780f300f201ec02c805b00ae01548a5914507e20fbc7ba8f7f033215c40f4820b1ef61c5c89647a18f421ff28a5c15922aa458c079807900f6016c02b805522ca3e547e88279086e41548a690510ac60edc2298467229641628b2c055033209cc13885711f563db40f48437041645347d45163870e03cc02d805700ee01541f083a7228639747ca8e5f02fe0fec1fa916182ae041c256818b09e2416a8aac0af22aa456e0ac838700f201ec02d805700ee01541f583f107de0fb48ad8f691bde3e6c6f68437229a3e5c32c915f8ac60edc22f84ad22bb13bc20c515b833209ac2b881e9076e080c0a08053004e45660b380aca2ab0564057914f02c603a409e838700f201ec02d805700ee01541f583ef07aa45548abc19904d64504056820300a6009a8aacf691f2e3e6c8a9c43722994546137826b067944a629b82af22520e428a6c00d000214a42a987172299453e208818aa29b16048858390a2971c3c88a51499146216a8a3c2b3192545167bc82711fe9450e10591418332447a89fc2b90a9619ac35b513d8042055a89dc2711eed44e639981eb0ad615bc3b651378cde148289ac11b023e009a88cd11909cd44ce39984df0c421daa898c1990ae207aa897c8411192208a3dec8bf0f7944b62a9910ca2571dc46b15129822e21143e9c8a30fa5225645f8894a24f199c357510fa21e1f42892c4bf06ae448e398874ca2432324420511f8ae207a288ec895117e210a88dc7cd10d9204e4678812a23323344365117908e21a43fd5115801a00041c6911389024446420910f919221623b3c7330ecd443600680010a520e3c2c0910b908223244434c1786ca0dbc60b50cf8a16433c44848a98cfe0d3439d4633915218ca884c5610b41235629e86b10a2e16822d5c50d0df516a62d4850d0b5522ae86188d09153235446b88a88f471e8c45550f5869e43d2883d0d31195441646690fd869643f2881c33104fd44060cd819d067943fe3ff88c7107d43a639690e8a1fb1cb425d867f0e7543ee3d187cb01ed1f9641a87cd919e1f923d2c7a50f9943e647a8026a1ef043433a844aa1eb12ec2e6873ca1e70a64878c22306aa0cf2877c4bb02d943b64668834a1d706b41474c0586c20d7c60250e989761cea873c549074543963fa883b918e1ffa3d3c7a71075438e3c788770a15236e46d8819915a206240bc8d7102d43860808026a1bf108c22550dd8366085a466c8cf1199436e1b1837f21b305f486bc8330fdb235c3f650d591ba1fce43987f2a1a7235c46a50d1910a433e4638876a19b0dfc865c8d511ae20ca864c361218f0d141bf80b7218b20e40b790c38f4a1fa2860c0b702de03dc85fc7e5119e1f2285ecbcb016e2a0a85dc4b5068a05b285cc36302f542de2e083370959) (ReplayFast.packedGroup 6 0x420e29087350cda12b282ac04f0745400e2af85a2a003063c88b81aa9fbb0e041c74fdb85aa2caa0d3c18f034d3ece39a8fb29f730e0429483bd071d3ece33484ac9f3b0abc295803903513e6e29483c10b013e6618687ff118e20827cac6ab0e953e4e0a384dd030d0316271837d0ed50306060801501893e0639984db0dea1da26f8c3611be13dfe35386950a413df61a384b3098e3dee2738f7786fe21c443988389eeb16dc3a64f718e62130434e874e9ed710e40b64e5d87ca1cdc26f86150ed60cac2e0474d8e621d2c3a686670a8614826fac04f073d1e4e3d7879180221e4c3c847d589ce1d5c103d0d310d502b61bd876c80f7150410385a480f314ac0d3400d86ee1d9a005c00d01e601e403d805900b6015c02a80ad1ef23fd48a281990ae217f40f38fff04063fac38b800b07fa40023cec79d0fa9002e7ff85530a56002c000912d0b023fec44387930fee06a415782b11f7e400c6f4c04f088a379e2a483a4815b003402c805b00ae3dd4056800d00b2015c1f883ef1efd02b6006805900ae015405685fd1bd20fc46f34de980aa06642b880ad03ce080c2fe800d00f201ec02c8057001600041f88f7b1ee6154c2958581110e1e4c3fb81a7046208d414686531ef902b6006805900ae015413880ad0e0a37a40ec8de71bdb19641ea85a89bd315c40cc81e90416379e38b8f7a815b09c46f681d9001a015c02c8de71bd209ac1378571033201e403d80af00ee01541f583ed015a061c0b08df51cba009c7bd804f023e19641ea8f771696169421a853d1f013976006805700b209c46f3826f030e02bc13580ad1bd2066403c807b00aa37d4013804f225a3dda6fac10322cd37b62b88199001a01e403d80af00b2015c02a8ded03d2082c8968f7a997710f422084ac8f3313940c5465f8aca07a22fec1990aca082c0f345318daa13ec2c042478a7a168a006c5310bfa03cc03c807b00b6015c02a800d001200040ac8df51f2a3f4412387050e1e1c5c38a905920a2416c82b84670ada195c29e83b70b460f441089049202610dc894424782fe05647e88e5f1cba015465d83f507fa197c8288563076e0f448248fb3086e404c3e881970422150415381c50382005400b8241048e092c07581570b8209d429082a10679197e1fe90551cbe397402a8f9922a6404c824819700a2153432f80eb22c209d41368799020a3dc419e465f87fa41548a990491f32404c2a6819707ea02a47b5865f07521e3a7b5c54d00a2065c12581c7054e1f44218916e8cbf415472f90530b82197a3ccc54d00a2065c72f8e5d00aa09d413680e1050245840e38105054e0cf43e887990872415a65dc1591fa2397c72e845308ca117c0a6911520920e9c1fa84ad221e32ec21c90571ed315241ce4df58a62016c02b805507e237d438787171f3a3e5c2338fa09beb14c402b805b07e205647b4807900f601546fa83ef1f363e847cb8f6b1f32454c7c28f93032e0f3c028854d076e2d441d281c50ada3eae35287269f430f547b6c563076d3dae02b805b07de3e6c03b8f97042e454c7c98f65879e1e3a6fac53100ae016c1f881591ed201e403d807708a6119488a8f9307d6455a6f8c34706fd1e662a48051048e0afc0e345319ed60b7c17282eb1be215c40cc85fd01e601e403d805700ee0154005800102b205340a283b70a623eb47b6870f1bea079c10582031f521e647c44df580ae0bac7d6870f02b23db46fa8df30ae201540a683b705be066413981d922a23eac7b283d11f423ecc21b8f890fa2150412382a703813d9602b80771f520f847b28f890a9a01447b8c247038514c62b8819900aa002c000827107ea0ff40f380eb0416080c0b380a907c23dbc2989091205e3f7484187998aaa45a2298cf6f0a623dbc00580010f323f6481582af061a208c3c987f7016e068a3ccc6251ede154c2c1888b0f32209418685531ede18942c188870f261fdc00580011ee214ac7cc81a7046a3f6c3288fde9ee33dbc7e38e47056640c42a490350ca21704816865f8a42197c7b84f6f8e2e1c3c84345318a62383c7238f991d1114c60058001067a0a34118824f0b823dbc7ec902b21020abc298830d03523e968af88229edf154c7b785210cbe3dc47ed8f9920593dc62a9800d001616b431385250a1643442c14f6f8016000429185490b02221c44587930f321fdc41281a7061a3f1c15990309ed737c42b8819901e601e403d805700aa44c40f4827104e6082c1018fab1f523e247b2c1591f323db23e8c00900021f441864df18ae2066403c807b00ae01541f88f651be244c40f3820b040601540ac814d076e0fbc1e78fa51f463e1c7cc8f6a9be301546f88571029a05148a783b69be315c402a819903d20a047b285fd00f602bc02b80771be22e7e05b8b9e9ecb0fc42b8819900aa3d941db83eb08263dbc89881e704063dc27d9c537001a000421b82af072244bc1864f71870e02bc03b805502b204fc029802702ce02b4112828c9edf15c402a8f65076e0f5420983ef07d60fc48a582df03b20bac1c3807900f602bc02b807700aa00340008159027e3dc43878fb30a5244b42aa85811ede221c21b879310820e427d9c26b033237dc6fc80ad22a2009c029824705213dc67d98fb922a63dc27b2c0af00aa3d940a691309ecb0e9c0a6915a8edb1ccc3b647fd9146)) (q (ReplayFast.packedGroup 6 0x232442091c9206214f42d182830181488e13885fca4231464013520b8096479a8f1c059011109b6136901323c647fe01491fd8062407c8fac53f23cf0f441d051e380b602243d787b5119221a44208807104e47fc8fe805b032215840ea830d0a06156c153902f23ce190c80f91df8a7e478a8a8c45d0959391626c84ac84db15847238e430332082c0f381e9241e0b84175901f1fd60e04018805901121ebc464884123ce47241c89031086214f433386af06ae454207ec0470179022e81580fd1c8a022c0fa9211202509161368245015208ba722c08b2412477c045c4ff09ee488c819808b241640b48fa8e450aca148c10585a507a2489681a901f0e3e14cc8185223a3ba47d2910c6d90a41482e8fa852d240547d627f84f723ea40cc905808ba026016c04587b510d2201c8ae521f859e07aa90ec4df0ed947d627b84ff2416404c02d808b0f5e1ed446488691082201c0ea82cf23ea119c89d8feaa417158c90585232437082c32685a2a4330b84173833ca41713fc27b902d0a5e407c907920b2066486402d820b2025486604587b510d2201c105915d2025482e2b183d1076e483c2338feb00b2082c89d901281fb40ac90580fca42f0f442d252159062231243cc8c910f2142a909c19903d1482e904920b2423158c0cc81ed03ce09c47c480572426407c1e8853f2421484e01880850f5e232442091c9240548462b191c70b4947a62b181ed1c8e07d4809819903d2079c8ed86e90dba09ac1db859323d21482905c56303da483c80f803123be404c02d91c70b4614f49059030a3bf158c8ef520f8ac60f44906c53f0b4d477e0cc81ed03ce09c47c4805723be14fc29e901f206200c4905d1c9221e02128efd1df206948260fa9012a40f000c06b52058a7e407a8e3c657206945560028138a0ab158c82a83d1203e0e0401891c6a0ab0edc82a9154a40740c4900c71f206941562189054a3df064402d855d22b947b62db85e8811b022c000808ca3c70f442d051cb870200c41c85143a396179a722c649206903f681591432026016c2b1808b0f5e1ed446488691082201c07e8e4505a60b547f5903308ce47b2722c19103aa26962ae91dd206503f6722805b01161ebc46488410f6a21a440391ff104e03f47f589a505aa40cc23391f4934b016c0c881d5134a0c34660855d054e0f4481991e7203d03f602d808b0f5e232442087b510d2201c8ff87ad118e1f6441387b71062217c16980fc9c8b016c04587af119221043da8869100e47fc41381910ac60b3c72281d5061a3fac281855d054e40cc8f791f323ce478a8ffc05b0e0a1c3c38a9035206640c4333853d23f247f616782d323ea47ee2338feaa3f306442b181d50ab640bc320875b0b420e9c37c5055886a10e480f90551f8d47963e687eea28747948a151f784560cf28fac563076e1bfc1e88667203e47ac81851e987ca17028f2c56323ca39147f591e9203e0f448f951e9806247a4046910fa21e21028f9c14d076d47c615381249c8b0b3c02c808b0f5e1edc3da87ad119220c443488c71082217c41387d901fb0c3415380fc8daf391481a46d38dae14043694e459c8a1c7c81886610daa1b4c2ac87d4a3df158c37491ed8e360edc81883d1203e47ae01891c881fb016403b80fd203e47a61c08031071d03f6093856307a20edc2298161090204e4027843101fa04928f3c0310722472421890310a7a1c028f2c7050e2a40d4818853d23bd478e1e8901ea3c314f435a51df8aca082c32b85a2a2770644169913b0115477638e9034a3b709cc2fe51d9854e0c328d7d1af1011475e1698713056647567cc91a2a3a7155c1698717234643448e74243849a090c19e51d18a36188a8e7c5250b01473601681591f8d472e28d86aea3930e0429991c7886a0e428e2c75b2069470e26a818aa1230f4c84851bf80ea15c41e983b702ba46fa8e0c42308d146fe26c804508d2108c1cf51bd8cce152429051bb82be3f1a8dcc437072146de02c8139000a02228dac031011146ce0239174a3630b748d151af9062223c2be51ad805e00ac79d51ab911a02248d4c8690f69469e2b682f580d20eda179c2f306520bd28d2c03f22fd3e760c78f9ca34706448cc51a183220b540fb81d521a2160a8cfc8030f8722fc3e1519d832207d40e9919ba25e02228ccc55700c207523eec19101fe0b4c0ea8139100a0b3645187dc85930b3419082c8a32f43540bd511f80ea447a8cac14709ba11a2899c4df0c1e1d925c8c37b22651ae635c8c7106a22e4235cc34706820d0c5cc400d8dc60032359c197009206fa2f7c6b90a221aca2f5c5ef0a1e17aa40ac8ad1029464e33f86811a1d46462a681c6887f10fc256518f8cce1ac28c6c6670a921ac28c5c37506f207aa8c4c37305d9461638b9184a30f14342878622a30b1c5484251839062223a8c0c0a501d545fe05280bea2fb1ccc39887848e03199c35a46fd8dfa145c380517b833245e62b781eaa2ef12f41d25175814a02f28b6c167017945a6212867291632324458516783360894013515d85aa07528adc01f0a41455e027844aa2a709e4147514f8ff222d645188b4a2970a6419e5145833215ac290513b83aa44be41d87aca25b44b4526867d148944b633f8681152144a604387f78fee443e46487aea1a320ec4424e1b855e386a848c0450745) (q (ReplayFast.packedGroup 6 0x20244188531911e231429847e190621edc3f091b6a46300b4044520981c2009a8e6d1cd0111481e0cc82eb223d48062dc84aca3071edc8c1857ea3c3460c3db51dd8c4202b28a8d10f0111451e2319150a0570fec25647d780e6119c1db41e9a40e020a03ed02b0ac601f41dc81e920261f5c03483b708a647ec8a3870523c2148c29f853d0b2a407c8188381086a477481986612402157436a88bb119221041c952018052026a8f0d02b0ac601f41dc87d7206a085432b85a48fbb01843ee51dda46a451a8e3c2152475451e8e390310e2a40ac3eb91dd0a7e451a8eed02b0ac601f41dc91570fad471e815856300fa0ee43eb853d22af08542d347d783d2404c03e83b920563ba402d81f522ae004c0398feb05a61f5c819855d08b20f0c27f87dd203e40c47e3853f088a0e8a3ebd02b23ba1f5a8abcee903d2404c815856300fa0ee41db845323f6455c81884ff2066119c1e1901f0a7e05848dfc04f0741455e81592010faf3ba4815807d0786407c8e391de89ff07d402d855d0e1248220f4d02b0ac601f41dc819900ea0edc27f870522ae08340f486e920664784818866102be3f1c15991bf1f8e40c480f9231116e05344188feb0fae48aa8f0d2012055455e815807523b6455a3eac4c90fa9455e81584ff0e0a3ba491e923f22ae0b3c105920ca2af40cc817855920621984815807d0786407c29f80750ac60ee41db84530daa231441887e122ae108c22f83a31fd6013c02c91e0a2af40ac2b1807d077201d41db83c3203e14fc26c91572056488e03a9222a47f40ac8ee84fea47b40ac90084ff80fa0ee48158563247a13fc10685a70a7a40c438a914782be451a91ed23d1dd1455e1ff84950742455c8b9523da05601f41e1901f0416483a91dc6430b4948e61598709245d224e4648892a46f085404d5235a3ba40aa919c53f008a0e82918c53308761a2a917c1f51f330b547cc915ca3fb035c8fcc8c70f7d228645f88a0934b1f748dd48a7901220c4453482991ae20a418e407da05601f403a901300de3e240348ee900e63fac02a8013003647e44d291fca45b165429051fd85a607d40c881d50ffe231c3d691fd011147e680981f51fd60b4c916855d0ab640cc817864323be407c01880890f5e1ed446488691082201c8e49031206a14f433391f8a3bf158c8ef522d83ea0b4c0c885632276075407687ff1e76231c3d680890062407c29f920f07a2168414380baa45703fc913c4370076045a912c4390901486e1aa82caa42b135427a52038cce1be28f9c53b0b6e18e42f45115859e04ca228c357058501f6815807d1dd205742b183d9076e114c7f58215013611440228041203e3f1c1c091f3222a1c142d3853d23d147ce8f987052405451e80f8fc7086e40c4164844d228d114616782d308a147ce90181750a4614bc8f9902ca3d33f1c81882c90e2a47a2906c199223d48268ae86610daa4854404465f8dd20bca228d0130332197a226c44d09261142902d1bb240703fc21b813909021f84418885ea3e71c3c81a90330c9247ca8ffc6570a7a47ce2b085a2a3d30acc63e513d8a7a169a27fc565041a0f7c9064175807610dc07f8391027220fc045c8c70fb101f6815808b23fe01f427f84f702ea3cec00580ed24563e2480981f5233a022412b87b510d2201c45c81d51fd60b3c8fd817f227a03aa0bac17500fa482c912417580fa47a40fa8174a3d3489c03e91e91fd647cc81991ff01121ed4434880722ba05d28f9d1ff0ac613fc27b8467076e0f4480f85332062199c37f82cf05d6404c02d922ca3d301f48ff805901121ed44348807117205d60ba9012a0ab0b5c36a41758ac6148c105921b241e05d245cc4ff09ee1b5e16981d4849b012c1d0417582ea40b20bbc2570bfd05d6297901e80fb05d40f68e471c8607d480981990aca48ac2fe81e91e7609bc03e82df0486030203ec17503ea404c8ed902f049a48ac79d81ed00fa05dc81985590aca06640f482cf0e0a3fac22c92030cc21b5445d88b91192231c420885720a905de2fe826f0aca07b40cc81e91c8e390c17091e9048619341484175a44e47fc12680890f6a21a4403920520664574809922b1e7609348ff8089240a40cc3d688c70fb21edc41888c510be158c9048e471c8606640f485fd24460b3c1b98f8902ea3fac16f8243052216648f941758e0a116409d817502ee120424184b10dad48163db883110be1ebc464884123fe1c1438d903120ab41548e49204a413093438285950b3e163410590130322016c1db91fb23fe02243d787b70f6a232441888691082217c40381d50aba40cc38d9055206147ee16a82d323f640ca136c841086e232442c8484849b09b41268f3b24564822914c5ad0ba50936136824d241147867e3884781fe04e2126c26d00fa07b47238e43033215940f381e906e6476c135902f241e407c914884705be093419e4847a06615647f5903308b20b3c178870f05320a849178847108221a446488c310b21b54240866123c148be1c091c907224786818843123c148a62b2819903da079c13581e91c8e390c90c824d849a471c148426d84da489e02d80572452404a136d227202609b481991ff233645762ae819122b948b68cd81d4a44f47fc91592271e75482e29f920aa45703b4914d2231f11489e044820b241e407c2fe85630f5e) (ReplayFast.packedGroup 6 0x423cdc79b00211e7e3cf80109f3b06648c54f93832e46427c4c73522d13e0639991329e77058c7c94ee983fa3e7203dc56500f5042e0b2810a8ce71cd4339422f833608ba3b2c7330ec91da639987688ed71ccc3b541e78332079a0f2c19903c9071e0cb81c6838b065c0e241c1832e07020e1c1970385078e0cc81e28b831cdc2e0474b8e621d2a3a4c7310e911d1e3988746854b067415241bf832e06fa0c3c163030d1d3e398874e9c8f0d4c8744e4389be47723ebc56d0fad271e1bb8f80818b1ccc06249a580ea44c2462c13d004d1fa68fc883e85bf0f0416f407d8f121a743c34005800a057403e41d58cce1c0a09ac557032204d40ea407d800a1fa47f5807d00ba3e24447c57110bf019c0cc820904e2079a42dc49507fd09ae033809a80fb01f43f4800500ce09ac1dc83c1203e0114420c209013520968e4911109092026313857a81b70f0406d47e9800a3fac809806100fa155c13581f7077226943f4800484d73fac002807d0e2e09ac80981910aae07dc1699199101220c442f888f1f36160480f852307a6424421884810fd3114c22c91a7206509ae7f5807d0e2e001403481990ae2082488f81e7059e09cc138826b076e114c26c83ff09460f9423486e90dde271c290852302be3f1c8f481750a92407a135c07d03320014104911f059e3fac38b83d3203e209403e8529033215c400280690412079c139902f0aa609ac88f87171c8e390c90c88410af61fa4443484180fa1894313902d049e0a42412d03308b248123f4c8c9108246ec3ecc03b01b51f462aa813523611efe2db85e68f6b0a3c87882908e870dcc87946d18fd20c74439882e8b7b05fc07545bb90622022298c1f70b750e3e01b838e88c703ac1449181051e02a4221c65104a90ebe2b3923e85cf43442bf42df80763e6c88580da848b07dc8eb41eb83ee1c348ae8135a1a21602002c07d1dd20804002410184ae035a002cee900fa0f3400240db870214a48dc400581b6114c774807d0e2e001402a805b00b2015c8098feb1f1206642b8846704e240cc0f582cf02aa14c441887b7011a002c8c08f3a800b04040ac807d0e2e036c77485731fd60b9c8198005075e01d4809821723f62d443748b2a800b036c03e87171dd23fac173903305be15b422e84630202391c7218005026a13dc2a985570b0a40bc809862504e607ac37486f50c4616fc2de9219095a40d43a18782826b01f41229245203d001603e8ee91fd61c5c06d8453110a222c44688c7114621a43ec885b0f6a120c04484e5000a04d4172c17303150b7e03e85730332404c10b91fb12821ba449741019dd201f438b80db08a63f1c91887b70f6a20c4434885f111e23144039225090640c4272816108ce119403990330aaa45742988581239e160c80982cf09f640b431281990ae207ac36880ad206a1d043c340db81b605640804245806246ac7cd41019dd20404809805b00fa155c38b8fc724621ed4434880722ba40cc2b691c48203036c0398ee900fa1c5c2b981990ae20edc1f08443206615543df80571f1209c40f582e505be1f447e38101009e009c12280a5111a3cec434800b0f6a02323e8c0db0ae201cc0cc8ee90f7e015c7c4827103d60b7c17282cf07ea0fec03e8443206615542b983b707c21c5c3e88245111622344518869104a1ed4186808d0566002c8188f3b0a921f8602583a4848b01f47238e430b02473c2c18527205a189481a9031048a1d0419e824f0bd51f467238e4308621f441598cbb20611efe06d8ee9239a01f422190330aaa15cc06d80730ae20edc1f087170f6e20c444788c50b02473c2c184fb205a18943df86d1833209cc2db81eb0c460b3c3a886d08f7f01f48198555111e160429390310b0618948e7902d0a4613ec462885f1c8e390c81a87410f7e1f843c384d509e245e41f285e6a2f33ecc25687ff820e10ba3f0c1990ea2137c36880ad243d1efe3a08431088210f424285e709ca16e43c384df0959110e03e80db0ae23ba438b923b248209c48178f890aa6015c8e291cc81b73ba403e87170ae63fac02c82e72066036c80982170aae16ec8e988090ffe40b441888c7111e1eb42c180890c4a46b4128829085cf11643f040db80fa15cc03a8571076e0f840cc8ee91fd6016438b8e471c86110c91880891f8e46b406d924509ee154c2c2902f0c4a09cc8bc82e705c2090c14640db9116228c42d8825110a231c3df8ee908863fac02c8089235a000c01492311f8e01f42b980750ae20edc1f081990e2e391c721924b248e4924906917904ae09c41408f890176036c053817323860ffa925c075033209cc1fc83f322f210fc924c2cf05ce0b841868243054e02ec0108124a48f10c408d8485004e45d427280a707fe13840c551d9820612b28e2c7b510d2209c3db8831111e01f42c091cf0a46149c81690310cce40d438c87410dfe476435844438f6e20c4447807d0ae601d42b883b707c21c5c7238e4302c2013c92284f70aa61614817862504e60fe41f9843f238a188c28783a4887f110c21f5245809e01f42c085230a4e40c422283a48fc31c3416b87e10a63155429852438322097c0e9439187020e4236bc19103a916ee0c885570dad09162dd8244a48309cc91d523f8eb61be291ec0ed010d48ee038819905d645e28ecc2cf23b148d62ab819103aa)))) (q (q (ReplayFast.packedGroup 6 0x9bc0ba88c7077200140af87c510a73f2c423c79904d91f1612b862b10a610323e0c0cb00ce08244638175077200143e0805d02ba3fb47f7855504de18ac294857b110e44843ec815f1f751f060ae80cb0412483435d80670ae2079c1b982f1053e095c167819902ea02540af8027013a035c3e282cd0f823fb47e491ab108d1f0635d855502be05d404a80cb00ce08244638199077200142b8920d04de079c294825706e60bc414f8027013a035c3e091f9224222143ec857b0c563f2a50bc5150bcd09be06580670ae205d41e983b9000a082446381e704de3e340778f39007e05748d08a169f1b019c10488c72046095c315885304de057420784e5142f062c453c4e1030d214e2a9885310aa227444485ff09f215ea300c7170af50ebe2af853b0c72168a065d1c701960ebc38287170e2a1c3c7c58f8d1f1e47fc7c843af82ea0f640658175000a0ebc38b9014875f3e5402f819102be057438283b90e2e3fb47e483d30ada1c541699021207640fc50b8667075e3cf437f86f9207244ec3a8855b04be180445381d69e6f3cdc20640cb82ea0f640654fe7890a44441c64fc3886e3f0a7e6c03b086e0e327c2c3770679035604f80d523593dce25f874696631f3485d4a138a4a18b42bd483fa292120a065c0cb202a05d41e990111f0a0ee441f815f1f8520fe3ec843704da20fc42284e501161f4c8a4815d203a12047f3845900ba03fc915901b056615b480c818b0e32199c0b991150dfd032e0ba83d301963e2c7c3855703ee3e6c16f88851ece20ec0ad8f7310b3018429841338fb2284a065c17507a6032c59883b902ba3f340af8fed05a6017c7e480ff007610dc0999025090904ce1c0805f0322216442b91210f22022c41d8391026613dc06881d6a04b10dc01d80ff09ca0e3441f808b05ca04ca50bc03b013e285a7e6c1f701953cb642587e284db09b43ec4b3183ee408250bc38101fe10dc3c6883f0719284e8d68f2c8fa314a43e840cb82ea017c0c883d3238e0ee40028b3102ba284c7e690211fda0e04169815f1f9203fc01d8437142e074443380cb206a0e4250bc801100a1e4416680c90265284e02f8a171f9a057c8108fc9086e284c2268719207d3f362ab9025110a20ec0af85570a623fa416f8fba9663017c1e983b9166240f4813855723760b7c848815b1f992cc61e983b902ba45a417982dd08b22cc28e3c09902e9471625e8448a277189481c8629206e094489d828ca04b16042c185270a5218ac812902320520ebe3338719075d470e888838aa37714a438b81348fd3035c3f4838ca373149c3898580a35b00dc7dc51ab88b240f2818c4e106ea061a809d03101ad036680980d8a2770dcc89d417580d2407c0ba803f2342062c270919ca34313548cec3ff2333029c05e5191886e40ba8c5c6410b4144ee89d827e84d70834135513b86620bb289cc29f021540c63e1879482eb447c0ae8005206244e487a8174a26710dc6924f418412019c4634f3790aa210a0bac005223e40c40ae8069234e22e40af82f322d20174899817501de3ce47a0913b1e6d44ce81e901505ba44ca0bad18b20223f0c80d83810a520b5c22c8174a3170b4c52951699fda3fa47f88fe70a52017c0f5513b8a5207aa818c0691eda40c289ccf7300d2469c45c8f8f1f0a0b7422c82f3197944ce22c8cbc8b0b0e841cf85490895160e2c284f70b052106033884089fb0644169853103ee04d440084fd0f2144c6442857aa1cf1114873511f80d201141db850d074122a638688a8a1eb01a47b650f382be112a874c53f074143062718186a16f0b34008509185a60b547f850358f1a20fa06ac7e901a940ce885902ca0630f1c1dd9020a05f40b4294803b110e44841c8502d8a5215fa80fc569076d404e8cf81d09fd71cac33387289f8f15141d04f958e1e1c5c81e4f6b86e60bba46bc3e7004d233e12f88c981ae467c0e948c784e623062b581e6917f1f4c00848a1914217fa45cc571076d22b625a8f6a9153155c8d048a380b64672441c1f5227522061a790c0871f0e041c741eb8aae07aa43fc05b245d21f60fb91d290f7066489c48738e6e42da438c55f238d13fe16a84fe90d3016c91c486780c222e203cc18f00f121963988f948e7f1cb439f41a5831e06920d5c18f0355068e0c781a28353063c0d4438b87020e2a1c6c38107190e4e1c0839283af06440eb41d1832207420e9c19103a51d4e39787528eb31cbc3ac47558e5e1d52431c72d21e920f639688a88e771cb439d473d8e5a1cf23abc72f0ead1f661e087d88fd720f43f5482f90e620ba3cbc8730f2d20c643988708f5320c43d4479f90621e7a3dbc8310f6d2076434881c8f3721a43cd485d90d221723efc8690fbd1f2e45687ca905b233c416480d919e2032425c8d71095018e46b80629017228c405486191462302415c8bf1055215645f88548f5723243d547bb91921eea40fc8c7103d1e36463878c8a73220c29c450b9102142a428c87f0a15213e43e850a909b21ec285448f90ce123a425c861091d20be432848e905b218c24743e390a20f8a415c84d07c5207e42583e2903b213c1f1431d905e0c72407c82d06392036415831c852f207c14b480b903a0a5a110c80d04411eae40582208f53203c11040638f52018a3cbc7ab00c500463cb80108f2b1e54008478d8f1a) (ReplayFast.packedGroup 6 0x2941ef8f1f00de482c83b803101d647fe12b88a2a3fb072480582f323f70b4c59551e987be0f2478f51c787be3c7c014802f038641028d2c53f20ed46862ad805b01e2462e12f8087225e074a8a9c3df1e3e454c8d0909d238e46947b080492315477683b83df07863c7a8d2d1a1213a00a400991a523af41841ef81f51e3d474e1f88fb6a34b0f7c78f92230bfa3edc12b8057013e03b404291fd0f5946861ef82011e3d454e1ef8f1f22a63d848d091a5238f471c820854103da47361dc83df1e3e0f2484685631f91471e1ef81fb1e3d46861ef8f1f005646847db805701da02143d787ad0f7647e48d283df1e3e03b404f8057238e41040f8906100ea04042fe51c787be3c7c01581ed0a82070c11880b8a3430f7c78f91c7234242728e3c06f03da0f7c78f81f920c209c48d5c57103cd4696100909ca343488c0fa9060a2a70f7c78f9153231707ec82051698cae42c28a9c1ed07be3c7c100909d206b092481a47b98f1a1ee405c513b80760abc0d4511580c20b4c36b50b78a960712848c29906e60bc281ec49108d140ee09090dea073050408550358a82070a722c4231c8940ce01e8537204e0abc42487a10351409e21b83909f77157c8c54f9d8a6e069c88b83909ecf484c0f381c50e86070a3e0c54d03890f7e7b38fb702be3f941ef906100ce08243e083b91f763e7404d9077008600fc8208f61031e027c90688b9029a402c810c05d055e40827ddd08d1f761f027e4c6590b493e7602283dd01353cde2a681c28f830f7c8308f4121520824033815f1fca1f047b0803f01360f4c1ec83d720ee427484685530c5614a43ec91210c03221c30047c187be4184104920d059e019c0af8fe51ece3edc04f80330f820f5c45c809b08a60114021814d20ee41048058381031e017407f90b702711f061ef90611e8242a40af8fe51ece3edc84680ef0f820f4c1ec9077213a1f643158f368f83019c45c84d902ba1f0423444fd8492070a1efc15d09fa42747ce8fc902be3f94034856307b20f7c1db809b20ee1364021843708d2410421181ef169513f60fb85571f3a3f247b38fb700be057c7f290272082010c38b82df20ee15340e182491ec2027c019815d201603fc27e50278a563ba42ab915f110e409638b85809f3b3f240af8fe503da0854107909d2082155c77488771f393fbe0d490409f933eec84683b91ece3edc02f815f1fca3f2484e8557078241dc0348045013607b410790411dd21fd441d81d304be0fbc8544fc99f7642341dc8f671f6e017c0c8815f1fca085432c8fef20ee01a42b1809b0b4a010c01f853d20823d8485682b5013e3f24810c03b070203fc45f922a9fdf0ee49194fbb87720f1c1dd909d246641da7cac64521613e2e0348fca9ecf3d9c7c5909d03ee223c8304f8b87b23d9c0f680650136010c82081fd03de427491190609ecf3fbc10a909d1f1641dc7b383bd20353d9e7c590771fde085484e8f951ece406a7c5c3d3008a3fbc1079041042a42747c58f61006a14ac10490611f763f94873815b215a402c1588061035243942984fbb9fde085484e820f20823eec774915f110e3e741e3901b87e242327f8c7d30ff13fbe032815f1fca3fbc84e83df20ee00ec7f88043208214dc15781a90ff21f4c9158fc89fe3019404d83b91f290f7e02283df01353fbe7dd815f1fca1c5c16f907700ca01147f6c3d301353e560328f95213a08547e5c3d901353e567ca8fbb8aa2155c42f90609f2b3e2c7b08fbb211a3e548d6910b1f393eee03283d701360824107904120c23eec7f28ee90ff645343ec4fbb82b6402c03082d323753e2e01f83f1211a3eec7f68f8b0412083c83090410aae3fbc83b83bd1f953fbe1e3852b0aae15fc443888b22be1ff47748fe507a6439c856871702b60ac418682d320153e2e01f806501363e2c1e990769f173fbc8208065007e026c1dc8fed07e242347dd8f8b1f9641842a8885e9fdf00fc7f3c0a51fcd3fb6052803f03fa41047f3c249017d3f2e01e852b0afe221c8af81a7046246927e4c15d20153eee31583fd21513e7610790410e2e14ac2c04f8b8aae3e747c5902c9f3b221c442912110761f647f2815b10b2402a7cacf6102ea3e2e312862b22a642a27b3c043008200fc8208fe51ec246b442487a11dd12a5e2ab81f903a52a5602d81f92461230654a8a97108f11ac547427d84fa2302170c027029e03aa0bad033235904ce1ba82f08197032c0338571026605d41e98f8707b23e2c1dc815f02ba3d9c1708717108d04ce0ba83d902651fa604f87e89f1f0a641614f8d8ade079a79ec2a11f11214e11585208f8b126c3e0c4a307fd0b867ce88a684df442c2c141338266032c033820902be231c38280cb00ce06640ba8f950ae2483490382e10e2e1c5481d903f0cce1be43ae83ff09460f9c0858095004d04ce3e0815d000a03bc06580670412231c2b8920d03ce0dcc45381331e7a00fc3e241338196019c2b88209241a079c1b988a702ea09bc29480670412057c46383b9000a025442985530c5615ec443912102661f168d0818a8dab116436a47c19f1a01743e080cb00ce08244638175077200140ae8ff11fda3fbc2b787c503cd3e360ae80cb041205d47c68fed07a6483481082cf0772057c7e48437007640947f34f8d82ba032c0338571041248340f38373114e)) (q (ReplayFast.packedGroup 6 0x20c3d787ad22be20ec0e982571f2a0a3411887bb231641027cacf9500051eee1ef8f1f1fca00b4035906103ea3edc02b80f101061ebc3dd823104923d8404f80b8a33f20cc1bf518b855e068a7f7cfef211a460e1f780029fdf3f941ef8f1f00d641840fa802d1f6e015c00180f1010646a44468fef0c4a190c84e8557079615fa7f7c3df1e3e0f24035906107be3c7c0fa8fe5005a3edc02b80f101061eb441d87af22be460c84e918b04ae0744001855f2242409c83b853f07a21694530821105f23fba8c5c28f051a084411881a72081460e1ef8f1f1fca00b4035906103ea3edc02b80f1010646a444687ad10761ebc8af85571dd20f2c54b86d72082160412b828f051a0bf418081ad147d40962a69024a2a71ff418650a9a352020a80dc04d0a960b040e24eb180960e7a335c3df011a3c7a1fcc54d00a20e92035c3f9000609cc2b581ed00d50fe600183f9213a01d48ed43f980063edc1ef8f1f07f219ac1ef8f1f00ae471c7b08eb11fe3410401780889d630f7c78f8203049201240e1854d236a41da1fcc00304e615ac1fc9041040601aa335c3cb07de42321fcc0031f2a000c13983df1e3e15ac01787af22be11948568ee91fca269403a857307de0fe431183771fe2407c1f08549228a19ac0ac82f087f3143c00183f307f20fbc2b983df1d623abc7f8901f07c2013c8c54ff180060fbc84687af22420e9c7dc88cf20ed0b8628d850f0d6901ae03a81e68007000c7f88fb6800701ac84e90a922a60b848c190410a56154c001919f0afd000e17080031ec2454c1ef8f1f111a46a48d283df1e3e454c0018f6105c222348d491c71f6e42a4035909d2306410429588a320353fc6035909d2306410429582e100063d84854855322a60f7c78f8ff1238d0a2e138828aa38f00ac02b923ca33f18ac80d5183a33e46a444682e100d642748a990a90e2e160c31591832119467e17080031ec2454c1ef8f1f233e4696005808ca33f0b841ef8f1f00063d8401591530111460e8c18f6520ed460e8d4888d215201ac84e855322a645a638b8f9aa04b01441d148a38056154c079862b2306021a43bd10b1fb90b861ef8f1f00d60f3484e400380d642741ef8f1f079a000a06bc8a30351000e1ef8f1f0006015c7db80a500b641840cc805920160154035909d01ae410429590a90aa6454c13889a505c20fc40258047211a41dc7f2862b205a21dc89d400380d6427406b90410a56000c854855322a60f7c78f80891fe346a4446902481af000c8a983df1e3e3f9c7db805701123f9c06b8fb69fcf01247f340d787be3c7c02b804900d6427485487ad235220ec4468ff120c2097c54b400380d6427485483df1e3e3ac475780010052000c0178031005a410483b8fe50a9a40ac8469169234a3edc12491c70406418412f80d7233e2a5a8d2c54d07ea0fec8c5c43f074945a61ef8f1f01e23f9c7db502b879e09327f8d0a900d642742a991530492080c0e185230a96160438990ac9f3b14fc1ed824c919f013c873488387ea40aa3d8c8550f611196158920483d314f438f85a080d7454c85483df1e3e3fc40358f6103d2082c830855b08ca220c7db809f01da233a441c3df1e3e0fc41e4908c88cb42a40f4820b20c20f7c78f806b1ec23fc48a98465211a474c2ad802b01da462a232d0a903d2082c830855b042241041ef8f1f00d63d840158ff122a63ac475780f323fa468404388831f6e1ebc805806f2242457c7b691cd08ca117c1fa9077095a14fc8df8fe5055e06a429a90ad088245ca0f4d15303d246947ce853f0ac645a42d252058a6a06a28ffc2af16393e7684683df1e3e41dc1df8b4883d30f7c78f8f9d03d241dc81ac53f0ac640d20f4c3df1e3e01ac7b0802b1fe2454c8a881e9208214dc035838f1ec147f61dc83df1e3e01ac7b0802b1fe2454c07980870f5e44848e683d120ed473629b8fdc83d3158c2a081e9211a19642d291a583d20f5484641e987be3c7c0358f6122a607a281ac65907b616926f6c121058d1f0e2b185a48b7b0a6417841e981e62842035c3df1e3e1f0c0358029005e40d4820406b80d61f0c32c8ff122a642a41ef8f1f1bda41842ad85bd0f5a02241dc856307e216947db854104be41040f481d28b7b42a42ad806b1fe2454c41d85bc9bdb01ac3e186591fe2454c1ef8f1f0aca469404487b30ffa0f546f6920d00f6169438282cf208214f418682b1215946962b283b90b5201ec2d287052082148c29e920d215a0b3c15881a91f4b3e941864ff187be3c7c02d805720c2488c7db4f9da39a0f0c8d248a39fe2045a401c3b91f391f0e854820b20c2156c1ef8f1f00b60844820806b22a607a42dec1d304be474a0f4c3df1e3e00bc40391a901120ee41e19077009643a2035c3df1e3e42341e490a903d2082c830855b07be3c7c02d8211208200bc846915323423edc05287c301121eb441d9115201601ac2de47c387be47fc78f41e9a11a454c1ef8f1f03d241842b292231f6e015c07891e9011a1ebc3d6912123f201d42fe825701ae000c3e190ad239241dc1e88a0e8f8745a429e85a30e3e42c20f4d15321520f7c78f805b0ab6228c7db80f104be074c40188070f8646a40f448a3a152156c1ef8f1f00b6454c05291e923fa01bc1e890770062022445187ad04ae20ec075911502fe402a8fed1fd02fe) (q (ReplayFast.packedGroup 6 0x129c1ec80971d3211240f992a489ef05940b392ba8817471c27b8dbd1fca39dc077816307720f6474c91ad108621543cc840aa38f1004255849909ee36f425080c71fca39dc03483ff01de05941928333094e059c8e380270082010c70a8e4d257e3a64438853d1d560b2c22782b50876320a95fc3bd14d9471e28989c310e20ef474c4fe580d2011495f83d30a260e8227bc0c7080212ac25083ff09ee00ac0b283c90f7607b4101820b238e393474c87af0a5644848af81a9239a119477482a71cee3aac70a804f088a04923ddc2731b9513de73281f50792471c897809f00ae399427b8e2f032200ac1968333238e1ebc890915f05a61b5c8d185031d321e4407f8e1505da1eec726821116591eee8e684651cee1eec7f244f79cca00ac02b92cf0792471c3d787ad224213dc41d86d7059e4b4227bc4f70aae157474c8eaf0fae0f447ee8e76a5a3015c0b2816300e6055c233915d0005232612f855b11914b3e0fa8e6481a706448fc883b03a60744069850302521e32966c0b716114b2e268817ca59339940fc8e98a58f059c0b1806501d537ce29281f90afd374625d83530e79372e03a91aa9b3f205441b4d9b9b3e366c07680ef1b69366e6cd80f11ba1367e6cf8dcb01e637ca8b2c163031545160b19164917f22fc08b43af8b6e0cb4199853b075e451436e82f0a58b14ec2d252c38a26009a1eec545008a0f741d052c1829a1ba417852bf82ca059c0228026a57b1dbc3a552bb832e010c01352b98d1e19ca8a8c4d122a14ade3eb8160a56b05340b052b3a1ca074a945c04d251518f62a2863c84cf00ac13352b185820492957c5b722894ab62db876aa55715543858580a55307ec04452a783ea0222908c16502ce4842952c43716ad4a8e3d0850aa5430b5458c529f87e237ea94ec3b9011942a685487fa9c7f0f147ee4db19b6201440228da89b6336c40218e3ea53715940f3529982ca059c0cb802690cb13041ab8864a52f04840b0529588ee11e453a5293946211dc51652918a8a150c223528f89ba1ba40aa8468a51b132439784b510594a2e1609282a513177c2ec8520a50f1a5c3548520a23712d4942508d86d6423218ac4b5250a446c273423f89461274234423b847e0c5411d5285869e02dc0b751ed86fa1e2231ec63d23d9405e776903703f2405a941c54b038d4a061bd927f8dc2136c3b4527d89b20504234527b8eea1b847c052798dc2390a93bc06f076d49d60ec82f2a4e71de4308926aa4b71bd492d5271a4e231f41808c54a4e30c1c17c8cc0a4df0ddc37f526d89ae1ddc935c37b0ed549a68658754a4cf205c1305265896620f2931c42b021549862498468a4bf01b40f1525d8fae22e4177525b829a0bc292cc37109a21d5a92bc2a9105149561f39158a4a7151c0e15183821a460a8e8c51723a14946336842ea11b1324846524f8efa493634f874aa497135c3b652498b861d3a2f0c1df2311176e2f085db0a41474e26691d2a48f19d4723524586ca1d52920c5b70a86179a91fc8d321cd48f61a686850e7548e625f835909ae1dcc1bb91230ed21dac2ee91e0a0ef133c1b886c120ee439a8ebc35923ad48c613e82f2a45f06b416152258bee1d5a90fc299058d486634e9204a42f1aec09382f2a13b134484e520ba1da1cf2902c3590efa47f625f874aa3d3048422551d7897e475a8f3c549074147862b3874ca3bb109c08551d78efe45a28e9c6c10ea915de2bb8636a37f06b416251a5876214828c1c675058d18ce2fb8632a2d3178c89146338c661d5a8a8c3710eaa43540be4d898d861b3c6c451138846111a0b8c0af02e143d625b867d0e75439e33e8e46a163441c39d50ad8d9e1d5284ec36b211b1b0c3aa5077a20e1d5283ac54b03814186225900b888e3fc60278fc69fdf150c358851b0bcd3ede09386bb05e13e962a081c09ec31f2c3f84f1f886e12148a4803b108a409a54bc4370076444c1c8481987b243d2408c53f242d203e23282b11f491eee29e853f20e901e601e8465222e4722035c52b005e1ebc3d6915f107601e40d48a970692086c0354267a34a0222035c55700b62a5c13386d6800701ac1fe800284cf0a541b382671032203a335c4d70ed114c6018915123910f7e0169231221e036a13ec06d04f901ae7b0806a84bb155c8b4406b8cd60f7c78f8fb700ae097483b80310a62021c3d6883b0f5e448403590610f76402c4338fdc8f7705643dd45319f6e0f7c78f80f1211a14c427990b08a63000c1ef8f1f1f6e03c484686470f7619ac12e9077006201ac830805701121eb441d8159201614c484e83d5083119ae8ee825d9ec219aa12cc52b005e155c02b87af0f5a457c41d807903522a5c36b82950692096412e8829102208f27b0c06b23ad19ae8568f611f6e0f7c78f8fef213a3e7484680f123d219aa7f7cfef215a3d841ef8f1f1f6e015c1e680c104923fc2335c66b1fdf01ac83083df1e3e3edc02b87ad10763fbc84e8557230542b63dd804f00d641847db83df1e3e3fbc84e81f90aae46fc87390ad0a4e0f3438891c723c216028dfc06b20c20f7c78f8fef213a155c7db81f90772471c3d6883b00ae460e36b806b20c21eec16981592015410629f91be9fdf14fc3dd8fe5809e479a7cac02d0786409a3ddcfe507be3c7c035906103ea00b47db80571fde13dc8c1908d01e2) (ReplayFast.packedGroup 6 0x5740af83df07b207b4205844f80d2026a205c1ed012a0e421efc3df0086102c2278e4903de3982227c1fd03ee38ea205c03f00860114014844f0026010c03b81ed03fa381c6d885290e2e0f0454b84530815113e1928333058638ac7088e491baa03fc1578e730a6e384424c84a70892489c21b879d148a1fec05b81aa87bf07b40b2816709ee0f7c72481ef089e398227bc1ed07be07f40b2816703ee38ec227c19900ce009a205cf41095612848d588b904e20f5c1ff43df8086030a1c8c64d0a761f0a06dc16502ce4b0a069c16502ce147401340c38496494a035c0c300d63a2c1c880d31cee036c726803d01860ee40358e8b07aa3a640ff83df0112036c72680c301a639dc29b803d07721ebc8908fdc87bf01ac7458057253d036e0698e7701860ee40358e8b01b6004c0148043009a36f470a83d51d321f641ef88490f6e2a54042808d1cca015c0f691ab04e237ea1efc0db008636f40248dd901da102c6fd40db818601ac74580db07aa3a6206dc0c300d63a2c06d839187ae36f206dc0d31cee14a42b9819701860ee40b2816700623f2c01392c900aa0f7c70a80890f5e44841c891eb08624ac475540d380d63a2c1e780c38186034c47440d78a6a0ad406b40d3818613dc2278e770186004c06980db1b7a00bc726854d0741034e2278e770186034c13c8dd901da228a069c9670186023c0358e8b089e39dc13c8dd9013e259c0f688711cca030c02a8dbd140e1eb446480d2940f030c02a808292cf030c451844f1cee259c07682791bb1259e438844f1cee01ac7458967206a4b224b3c871018e39940358e8b066e0cb44b38a0707de09fa4b3c06b1d16232612f88c891d301bc6fd48c987de3a9a227c0c3089e228e0348dbc889f113c732887180ea030a227c0c3089e13de0398e2e889f049c22784f70392030c02a832d06660bb40fa82d3165646ec1088e9889ef113c0618e4d03e214dc01880550026059404487af2242457c1c89027035210c48f88e14889f036c1e18dbc84b3150432c82110b49036e03480c381863a6412c8e770782036c6ec840b1bf6113c6de80ed14d9113e22782591cee12642538041089244cc70a444f80d63a2c1f882591cee036c6ec80c31d3201ac745833702ca0c940b38dfb10e20f146de83ef004e13dc12a844e90e3096473b80db1bb205940b390f901da36f404d81ed041e057c72690331c29096606d8dd900d63a2c19b8165064a059c8b0825504b2009c20583ef089f37ec0cc8e65066e0cb4753827f04be23a405b8946881701ac1f88e8a84b301146de80db1bb2030c74c806b1d160fc46fd80ed079a29b206dc0c31d3209e473b840b005200fc02480471b7a393470a81ff01b609e473b88490f420962205c0c31d3201ac74583ef1d4e154c13c8e770a5205940b380bb1f96009c1f882311cca065c6fd8e4d00be097c01e81f3081510ee87281a684f3012c8b640c3818609e46de8215012d09e6061827908763994227806b1d163e7473b8337065a0fc41f78dfb1d4e09fc12f83c31625113e0f88e4d00924a6221dc27900d63a2c0618f9d1cee0c9424c8333094e15947e586590092011c2d28e4d1c2a14f475582cb089e0ad421d8c75148a02045904279818607b40358e8b1f3a39dc01882111c9a14dc12c87fb229a3e5470a804722d9096629b8167034e44ec1188e15008e02ea061c06b1d1637641f883ef1bf63a9c04f80c31b7a03b402b825903da082c4648e6484b301ac74583f11bf637640618dbd01da158c32c88111cee0f0c53640c38cb20cdc192821509ee09541484097807e026a035c25904f201ac6ec804b012e0f4c0b3816500d2009c28984010186128425583ff10e20f1c74c425982ce05940358dd904f2012c04b8069004e0f4c0618dfb02c6245406090f90136033c1408966812f01ac6ec82790096030c6fd80971c9a36646de802f01e2015c4518fcb1cca471c04391a10f5e1eb412c8ea722be20ec74c864308ca45748ef8eab0e363aba7e5c16502ce066403a8026914707b406180971c9a100425584a103e2399403a88a284f310042558e77018637ec04b8e4d00d6376425080c122da08c4009803f1b7a03c41df805704f207b40f88e651147231c1ff42798a6e00f489481a68187025c726806b1bb2059c0b180c1046201bc06180eb1cee095c13c8271007a14dc8b68ea71cca00fc2ad8dbd03e2016c205d2b3034d030e0358dd90096030404b8e4d02ca059c0b1806f01d6009c908827904e20a0c1408ea71cca204474c81f30c5624f204bc06b1bb209240248167018501ae2058dfb00d64aec04b8e6504063f9204bc0971b7a07d403580971b7a03cc4518e9904222842451c0971b7a03cc015805b010e1ebc890806b081637ec0b28167235a39dc037916080d7025c6de802b01e6102c6cc8e4d1f963a641e581ff0a564b34732805b114601ac04352cd881637ec95fc16702c601b413880ea9fcb09c46e54fcb9c9a3f2c73b8fe52577025c8e3c3c91b793f9604b8dbd01e60f445364fcb812e36f401580f3081637ec1df91cd1092488c3db8e6500b607c40434097881637ec03292c704f209c47538e651fca39dc27b8e4d238e3a6410a83bb1f963f9473b8499094e010470a8097089244ca952d2cd1421471e2ad862b077a07cc0ba4097808238547f28e770932))))) (q (q (q (ReplayFast.packedGroup 6 0x45941a3835522020cf4113828f1cc2462c3b088d30f4e37c41bf8363157a385408c811d03ba459a3b0c6750e7612dc29086ad1a951d7e3c58e2b03151d761bf883506aa40d2255c0ad190e359425592eb051a1d84371875f0eba1c7414781ad0132085c43d818aa5ff037c013487ba47621ec63ac06d06392f8e9198be28ec34b340c544ab815a321c6b284ab0eb61d842c986a30e4d1d866b28c87015a12ac3b0828c95a3218c5c347618ec21d6c3998ad125fe0d1c96e837f106a2334923872695a30d5414c82f105de15ac03881e7035a462c16186930ad6066463a8521044e0cf412a804701a5143e14c903489572b44289850f09552b461468ad125ff167c1474ad18e561a4c394876322ca2b4297cc4df0ed143ae87582c895a3159c1aa8733220236b2056cd651cee4be46b28c871c8602b40c5433786620c8c19b8852815b2e4438c80ad15a23a9c14881b502b20b2297ec0dd004d2b460568d5f15a2368c11583e50bd6170297dc29d0ce54be63108d64a5ef0b14163804d03854bc63d1883695a3218c4aa40ad8c4202b45c8878b0b860d1c4398e430dc62b4425d92c38e7a4aee95788d290e70dec966822301d23a9c140920704fd02b6310822306aa0d1c05681b904aa02bc439878b0d460b141648299021a4bc4568837f106a1f340b548738a1e1434289851106f61ccc93587670942136c3a186ff09571a8c95d40ad8c420d545c8878b2586129c1998499094212ac43980ad0e320b140cb8da2a5871ccc1bd835522024b0c11192f587ca1702979c29b004d4bbe27192eea5e3011c1bd84e322ea4bbe0ac8186a5db183c975c0c503154b1637992c4a5d303a40c552e78ada1bfa972c22904fd4b8e02583e090a74404429833c95a30d8c1af8ad0a5bb0d8496e52e1906a4b7e3e69233178d4b761af8c0ca5b70a7419e52d9819e05f296bc5110a1a1bfa96ad1f905954b4e19e9101044e1482968c4df0ec94b3e054822ea59b138c1be876ca593187429052c58dda1482961cda31c854aee39587250b26368a959c6e31c854ac6267817ca55f1e9c1bf52a786ea0cf294fc2270b8113f602484fca53304c493ec4cf02f549e6090844ca4b70d7c1bf883524a71f34919523d97d248ce25d9284a4630a640a282f090c7218c25d88ab2509489625d873ca44337c462352118a421b9c0f082eea3f30cc412a51f1856e095233cc67910f1473608690eea38f0954111828ea37f067c11d46e78dba1b9c290460b902e20ca302c6050c161482099c2990265183626c83fe8c0f181c30685208c670dbc31940bb80a202ea06cc05f01b1035607780d48fab1cbc3ea4e3b89aa38ea6f9c5571be546ee02d92a682eb0ef40ba426d878209b254bc3c1152d46ae1b792249013154c40442e78a6a0b9a8d0c37724b54666215927c84bb07dc12e518b86aa46fa8a1c039231544ee0239198806b00d48e650278076409a14bc195052d202e0ca880a8443064c11047a983261ea23d5c1930f5520ae1c1882a87c70e0c1f1481d8706207240fc383103d42b626890ac9ec30dac7b04e1186ae38426fbc3531bed376626f8dd8812f01a404b5133807a4732205c20b081544a625b923c9023158c4085119878647aa753c4e11d4d3cde0288f36917301d445c4f9380a23e4a87cc3710fda434c26890ad02f61aec0938468a18313cc20c50ad86e21d5281ac35309761f34466816d2306391a818c35702421aac1634f9d83b246227b0c4cd21593c7e26b83770ed13abe25c92849d5713443f690d302f60b5c3aa4ea786f203a40c34e998d4a112a745d2791cef1e2c5c84e738c221dd40624e6582aa40c2730c29906aa1d0c87582c285b3434c3a982d910513936271837d0eda0514918831c9c9305f47b080f89c771054717c3ff092a13d245fc09f006622fa103c2070ea938ae271837d0ed138560a2837505d9384634f87489c0f183c0624dfb868e43d26fbc4bb02dd376630d86df0ec937560b787eb11a61cf26dec6e10e4936c620a84f49b5336a41ff4dad8c2a14826d4c06f2301368e36f92209b330df427180c50ed21824910431d86fa4302168c35f04360c7416882608187010c10780c298eb150c957409787ae025a404c52510112c4e1ec9232952f07dc8dd47ad8a86450a173c2b503510706035824b0a8e0c9419987ad058e07020e9c2e703a52a561698134940f1a743a5496782ba11a2474c03d0a6e069a464c3db1f8d13de29b913a87bf14a47ee43af879e3f1a129d1190e7907960248252820301ac08081e5075e0f7c46443af83ca07b4061804d09ee14ec125864d075e21c628a85e8875f14ec12581c10c9a168c34f85ea83cb07b425584a1257e102c4388565118e09cc03883af03c921c61ea83fe8f5b013406144f787be07b4192833311920b1c1258fa4820301ac1ef8101051713dc4388db882030f7c45181ed02c6067c061824b009a0124014805111d2194c14581011b62368c6dc85290e2e0f043cc8f1e82030f7c45181ed12ce015c1008dd51ce60f0c04f80ed010a1eb48fc81011b9523a645181ed0026231c47448a3914636e40fb8dac92cf08046fb48c9919236a40f78dac91d312842558fe507fd23260fd81f51c7513de10084f6914708040fa8e6090e307f41008da889ef36e40fd8e48881719342b292c484a7151c12981c287bf) (ReplayFast.packedGroup 6 0x4c3a2dfc37702c60514062833d063a16fc986427d801a4cbc895933b15fa35945c3818b06ee0d5c14c8163028a38540628e2b22020cf418e856f0b7e2f9c13e4c75899e436a5c3cc750f12062c1bb829906ae058c0a28e15067a0c740e48219018e0d145c3837f06c230a25c3c345106620d440b87cd10264cf45c3836104c131d63c4818b06ee0d5c14c8163028a3854880833d05e215bc1138c7517cf4a1c8c54afda6760a64006932f1b2631141bb91a1068a0d846c3916517ce0dfc1aa8833067a1fb440b821915f94d0673b8d92a5f306cc16451bf868a4d043e6933d10260d5c97c8bc70d5602dc8df5341821a04840b6816b097202dc5e9533f815e095299ec4c125f12e1e1ab8b87016e3abc0b58c33021a1aac8dfc74f0592170c8df533b9ac20c04665533786560952997c7330e62364a995c60f265d4c9e0ec8e149af7311c5f48d7b097243225f3cd93188a2f9c8d083610436361c1bf88330fda205c57ed30f15fa051470a831d0392031c13053258316058c0a28e1506ea0cf4178856f044e456c0f353238ee22e4298ec11d05854be66a58eaf178d44ae895818b1c0e3592895c00d2256359292dc4b902dd48f616580a18f1e1132006c00d10f60282670d0eb03152cce2cf872a801b2ccc0068347178e496c57fc86319c12ace906827e801b2ccc0508347001a0d9457f829915660dfa7dbd19721592ace1b98833106a1fb486987cd0ebe2acc2688bdba15a3edc0bd4aff801a2ccc050818b06ca0d1c1bf88350f9a20cc86993231ec243ac5ed4abd9c2a062a255c12105364c82006c0a1050a2ccc0508347157a003491e87cd106a0dfc1b1875f15fd0036308800d095635825f1c83506fd2af65f1818b1ce62af296cc15d063a062a5b9c19d25e52dae30880c49667028443d80a105022dcc050818b068e2ccc17f8cca96670de41b2837f1066434c5998f6116d603a479d524786ca4be2875c1471d4d2dce05090eb10f6339c1408b72a1d7062c05088738c4221ca15dd1650e85028605082bb05191d76086867521d50aee15d80a1068e0d941bf8835098b233492387cd267643ba15dc2bb1ac9028615d875d01421312933c1c904c2031c45344c5868e4b641b2837f106a1f349928365068e0dfc41987ed16de20d43e68ab3068e0d941bf883321a60a641ba8e15028a072417886bb0eaa13140c380c724cd4b666238df1106a1f3491e40a18c4a0aec1a392d9188e0d9405052d9a5b21d72983c737044e0cf2982c35503721a8c16252d986c24c1a5b7c4d125b11d763ae8b6e85b30b6413152f99d56232a970c3470dd923162cc87269137050c46240a186fe12ec1aa8231106a4c743e688cd1bee391c39e80a10a5a226a8e6c06501352f8e6738b7385fe2dca3aec28719960bfc5ac42bba5c21d7415d91cc95a31b8c97c42bb853246841a3930505760dfc41a87cd264e2b445f151cda5ba4b841a3837f106a1f343ae8be315a247341a392dd25c20dfc41a88cd0eba1f3492382c9033e2f8c4098bc70b9a086c11c475da66e4cac14c82bb0eb94cae1bb829906aa1ccc0b18e15028a4cac880833d0ad60c741128c7501ca06b41618119023a009a99dc10d21d54cde97092dd068e4cdc08693398ec243ba99bd2dd068e0dfc41a88cd248e43aa99ac15f05914b8630792e0a6670d84134860b1be14cc6351858f0e554cb60dc86a305914b86970932d0532468498282bb068e0dfc41a93270f9a4c92997c4df0ed54c9e41988350fda1f349935305853238540a281c9063a031c9339305170d499e9338bc6a65b4b84995818a801b1dd4006532b86aa0ddc14c873302c64b340a291010de60c7463a81ad05864ca608c811d25fd43ee87d87f0a617166c14452e1a5c24c2a993cab3261e2f6e9198bda956748cc5595325a4662e1a991d23317494c8609e91dca5ff039497f531fa1ae05ea970c18b25c2031244dc5b10f52226c2e9531d906a20cc3969035052620a2959d2b31ced4c6e1b6817ca4132eb44318d1881cf039c904531982ca0a6c8785317858619d4086931589760d4c730816ca5fb038c97e5313836e04741645311a0b60b4c8025253819e0db4267817d24a61fba987c0cf06da4ac263ace15028a31d40f34e619156391a056c8150fcd01b67308c87015a3594036818b16de381c970c2870eea2af25b7d2dd068e4b8255ed30f157a2dba987c30b05fe338a986c0df045d4c2e9828bc6a61319d439d406d868e01b415d930725c34b841bf530785321d761a3875ca5d70dfc81a883480db4bac1bb82991c2a05140e4831d05e2031c03686f303ce02641438be5178e499c94b9306a4cf0d846f8821b24ce20ca983cc33246622ac6fd5305897643246144be598862f94981c4bb21914c0635782c6a23b44742e952eb8b321dd437187289cc302b443d834705062f1c92d8cca957b0c04599487b8ebe062a3b0c7e506fd1d7e0a28ea68ddb435c1bf44ab86162d620eec2c91e6e1132056c347190e359405684ab0f16077406282bb09be0dfc3b5883506520c7c81a42bb86c20d8c55e41dd8ebe077414687330ec6159c1a392dd06fe20d4466916506aa440414782bb067a462c11386670ec10aee14781ad0ace0d1c96e837f106a1f3414e86ff01320aec8e682c885770aec0b08147031507763af87630e661bb414682990ace)) (q (ReplayFast.packedGroup 6 0x1aec8ca4b23801a12ec5918c6b172e43241428bfa96472c8c7308307050a2f925a0c83527492c8e1a9800d164631ac5cb92330f9a20d49d2924919452c8e1a98b41174a02dc91987e7102a339c7398b7125ba0aa417c8b2304363032673cb4119ce2e965d282f91759339e1a992330f9a20d467e93a505f2339a5b8ccaf27b230725a0cb710eea2d02904c35327b52d0696f8b409c9b0a7c7ce4b718b364d245b88b41906a0a141a98b41274a48825b8c8cd1c8e19d43954b41975a347c60e92330fc6205c0a2837506de086c591829324ce385257fd3dd1682482417c8afe96830514753828c84c70bbc0e4826285530c6c154823696470d4439686d124652c563718e4c9617062c9ea8b7109762c2c94287e7102a1f8c05b872d001a2c8c1a58b410ebe2c541b0821b24ae08daa01c5410389500615086911f114ffe086812723e509a6179865f0d76361c266875884cb09a418c8264a7fb05346e5865ea7f719343945105a20a1fba9fcc14d27ef13648e053f58a7e11329f9c6a10d224b229f8c53d0d6d4fbe27091c0a7db0ad472353eb8d421caa9ead3d516b14fa61a584b9022a05b29eac00d27a939865d68e611a354f9e21186bb08d14a661b492989cc319fc73053e58a1a1ac29f1c00d190d4f8600d801301794f7e2b08702a7bb00345cb886319391f0602887c0a7b71f3446690ef0566391a9ecc29504360d4491983670e5a1b429ebc53d0d614f569ea8c5b060a32ba9eac2fb05fe31aa9e9c6a10a414de625d835326f237da5b5c023003202f2346c77116d51a2634684fb0d1108e61a18238a593185c96453d18b361caa9e7c04f05854f36163804d05894c760d9931c9d573aac3f153cb89a20dc40bd53c986ae1aac260874ea78f0dc475553c5807e2102965c37125954f0e9db804305854b962b392e5004d4f060fb8efca77f150429e82c8a77b146c28a86fe837b06f416453bb845249529dcc3e51c894ede161917903854e669cc8756a4230a643518693242147de39b91f68c3f186430f852082a7054c0a78026a76b159439353b385324c9a16dc36b09a242b416d817aa5b71cd496d52bd86ae1a7c95e53b186fa138c3b6846706394ebe21584aca75b0d0c1bf53ab83920bb29d4d309059146961ff83e523494d061ba9340a74f274c01350cba1963d825edc4d106e21fb48698bdaa2f30b0c2a582c68307060c8bc52a785324a9a97bc2c50a8e4bda11ed0d3215902b6056823c85b30dbc40b82d8a5f3047497c53a586ca0dfa9d1c14527431b8c178539f8b321caa985d30b0cb94e7626e8155030d4e6e2b686faa733430c46e5397853246823c9c79301113986730923295ff2bfc5d2539582b20b0a9bcc7eb26f14e4e05b80f4a59f4b3c19e53918a8614f432e4ee59dca07f477b538f894a125c22453738abe4dca9c4c61527114e3685f80faa4b70d1492d4889912a22222f0c1490bc1478671591e1018915ae2b58622a717137c3b587690c2a4b129c4c61b250d3ede35d81271f6d4e1e3609150a70b0d4c87752fb88521b6c34992faa707176c9c0d2f50a414dfe310827ea32f0dc4268919724b14df6074827ea6f70a641764dd586a612ec6ea537991a61cfa9bbd2ff114d4dd635782c4a007400c2d193738ac21db29abc12726ad4cee99d8efca6e314ec29e92d49c0338046e380ed1bc54dbe75281fd1cb14db62b086faa47f0d4c87787eb247d0196032809b002a03aa9b5c5750c694da621784ac81eb37dc85f80f4a6cf10e445f536589be37646d6876aa6c7133c1b88f610262465a9b0c36d26954d7e1b791d2856f0adc19e535da5fe0a6c19e535b844e4bd29acc6750e4d4d5e086816091af138497f818707fe050c46b53559dfa07ec80e400d801a33f29a2c57326894d4e2cf8216a6a302bc95644c586a613129a7c06724254d361dc8580a69717dc5b790d524b14d263718e2aa68f10e439d53458b8618da9a1c4cd23554d06374815505e144c626c83770dea0702366c6c90d9a438c898533b9de207cc78d524986fa1dd499551bfa29e1a2a57ec8351be10aee1a3873a8383183c3b6400d83822bf40068365068a0dfc41a87cd237d070699d828126762bf415d869f06ae1cc4006934105321d0c1628499249207029a0c34506ca0dfc41990d319963d846708d54a6772bf415d869f001a4d040d6933b05914d0657e82bb051e4cf62f1877b1c210aee00682bb267704840868345267612e46a5533b86ca09ea992c7cd02d9175e0ac8ea68bab02bc0b542bb95fa1cc499d82bb15fa0d5c99d8299058606b416386a90d2e1cc499244f98bae13e42ea532f8d4a0772986c6a525db048416452ad86aa47e416151f380ee0582895d1f30e5540c61788145031536661a28361097209ee3b0816c801b359457e835704f61a7c006932f0ede38443a5849109323664818912b023204740c5837d25de440497f512b85920b1c2a38329255a17a2818cafd04f61dbc9764d9995fa09ec34f83570ede1d2c24c8e11001a4cbc2f285dd03160314715837d0ace1b6488085209af71a8c0da82c8970f03143018d9895fb00346b145bf84564bd213ec3e50c2a170213dc00d265e44ac99d827d2682359414c835703160dcc0b181451c2a0cf413d831c84fb4cec14c912b001a4cbc57e903104fa35ec5c3829906ae16fc0c54be78fde) (q (ReplayFast.packedGroup 6 0x4b52081c60f259a0df43b887750e6615b4072816309ca130c44194230cda0edc973842f0206053c9bd885f02c150b65318a85145e50ae1b092ba8de7183c26f913106ee0edc379876ca8530d140b754278ab60b7aa03d4071a2a11e46835425a1922ed2a11c45d1105508625982baa83f0fac722541d880a34ba979d10125e60cf2a0dc83109cd50661d39295a52a2a3c23e8a6ea82f2a0c23c8a7aa6eb065c0ce9374a82b19d495dc34725760aea9bac51f0a264dd2a05d16f07c12b6ea058d0d08ee33d2569c30b05fe2b4a566caa515b60c0c566540d880a308aa05c47d08f233c2973c3a725cd502625984b11aa1501e239846b1a194c061638667260150160bf92ff05364772980d17926014fb61a1834714494f562028d2ca7a70ffc20987d6a7574fa48f292988d231a449e953a387fe12b4212861ea73b130426f8e5d0e8e448c7bf831f0c361daa585c4c116154dae0368a7ea20f441c39e41df852a0d220a4c14903be0bca9afc3a108994d266228520a667101c83783c31e254c260768f58820b0b8c082401d8042007407552dd8bca1a6c3a44105820a489633782a4a3c3150c35b4e4d827e3932894c6a51bd901b60c5806d27aa1d7c036828ea1df07cc784508386de1344724c0cf1c912dbe1b78b6e80db07b4036462f8aae156c3174fb790664eb268dd3090e4933961a0837e99c70d1c39e4ca18db61b942ed4c9f8856042c19a84ac993b15b48414c79894a042a1a4c21b0692203257fc37303b20dc42688f9d1f6e0bba455c3590d1e1d2a09bc359067901b609b8b9116b201b40c54635a4121fba10cd3ed21dd01b60068c8700da2bfc10c8359026e22ac67e87751ac631e441a8df10c6931e625d88cd107a3582621d2090f9122ae09b821900da2bfc1ac878b11560cfc67148ab863e0c849d14635860e310a036c219063e04dc271876b0be22bfc1ac833f0ea2003414388ab17f631ac6508c9d06c201b41bf8c79106a20dc20388cd0f4618d472385730aea19d43958c9e9157086457f8359067e22ac671ccfd25ba0dfc671883491572bfc10c83591155338e17c920919c9316e2a385e6843308640c54c458046007c0754219801a321c09b8219001a33f46228c5b25ba0d2c3b78a07282931165f2940896830df439981632202338c891431b86360a4c9d5826084c71b848e04219831600346439405026e0df457f82870ea200346228ca117f631ac64e872d06a60d84036837f18f220cc41a8837080e205c3e688cd0f462d0491280af0b86346c3c586e3259a17c41318829043209541018d91828a0bca68dc0c5269217c49b58c9e988b04dc57f8287069622ac3c586e3259a17c468d8c451a3a0d841bf8833102e051418e8d77a81a0bca68dc13715fe0a1c455878b0dc64b342f88145063a0bcc06381c918524ccc67e48ab826e4d246b188ab21fa234c3d38c291be233f2455cc431a3637c4455883499c717748f04caf89be1484962861b0ed9326637a91c0826f04dc5ac4c5b993231aca058c5a99333264a058ce29933346c17e8cae90b7124442d442d885a19ca0eac72903aa1caa5a0cdf719412c8e8cf87568e7f008400b80bc826f04dc1408afe84cb0d141bf4137826e062a09dc5c30cea1cfa09bcb5904ca501a004c13b001204da132cc291aca2d04132800d190e2c8c1ba8163069633f41bf8833106a434c3e693e91ac2352c9af8d55273a1cc4260842311052d06132800d16822fec621830718392d060068c8719fa0d14591837f106a23346b090fd1ac522ae18392091b21099613294068c174fa4455912884cb35941328c2884d31f345a0426584d20dd40068b23282e1dec67e8c9909ba4e740aa86e90cbe031c8e081c91aee32741a285f706fe182c1324d7786820dfc4198835102e1f3413285f727d235da64ccb23001a506464e8c99068a43349a1541996460d041bf883321a6357c9a18d54a82f2bfc591826906b200345038cfd190e0d04a0ac37f106a1f349f48d4aa827051445353598d764d62a06c0c72819467e90488d89b1f1ba43944269801a09a46c98c471946504468f4269801a09a46228bfb183a34661a583650bfb0dfc904883484d3051457f828706ea00341348ca118d632746f885f71066229c8698817018e4d0c1328c990392197a134cb2315fe0a1c3c38d1906ea0d2c2fe8d1d04d2467a2fec5f7028a0dd490488d90ea61aec45382f301ca17f43944d199b1e3464a08d20915f9281e2608a0684c70c6c1498262a81f00fc05e4d87853e0bc2134c36f102e434c6c78d870bee4e740aa80c704d250360e482649b0f363c9a18d86a8170be41808c9ea8130c1c6b04ce3860e338aa02d40519f94f663f690d32596496406393d895ff2bfca03ccfd001a321ca02c2f919954f8e865837ea7bb4f643ac53db8d3a1c9257fcaff03154f662f8827e95ff1d7c57f530b828a0c7296fd1210725499e33386fa95ff2bfc0c552578d361d1a910c5630a412bfe57f8bc69cc310042e1930a95ff2bfc6144ce78d3a1caa57fcaff27c52c2e34e874695ff0a3457f8b0b181b1dc47034b0b964633f410d8b0b106a4eb25f2c76f26912c2e05b87cd161612249424047807e011c0b04b2386c20dbc68f4b0b869e1f34409880d02d608de155823695a30ddc5684aff8316358c5858b2315fd2e963ba934896e3) (ReplayFast.packedGroup 6 0x35676281f71dea3b0477980d51d993b167848ec51dee3c5c76880ef04be4a4a7d5c20103ea3e5c82880f114d92d8e5b18b4b08d62d325b1c47708e22d8a7c4d2fb076223d2544c6a315113dbe0a7839e951306e42a748f58a42089c9c1463b89c2104c1d4859907fe0f841f294510d4a2a22117c18509c208bc0c084e502061e142f186570cb60a1c14183ff28721254a2e84a3282618ec772885f11ea0ec4933919491eb1bf432acf6f16b918ee0cb81b7258d122e2648f8888874234663422f830a13840c0810309ca104c1d483ff092a0f941f383550f0a178c24588f5017a110a0c0c22f030218ec32a86411f5519560c0863b045e06146b986551f573eac3eb92969aeb14341db4d7389c21a941ff8a8982420ed231dc18509c20604117944327921aac260864f0c760ffc251900b076908be0c084e1030a040c2728413045e1a9409083b50c8a0ffa1dac4a3092a112a117c41309c21e149e486ab098218ec1ff84a323d10606328818509c2191432b865b28b6518c3bd940907fe128c08194250cea1a4c351871903020de4142875f1566465419883231aea1324117943509ce11dc238886d206a35ca117d409045e11dc2388405151108be6978d8d19dd060627083ff07ce0f9425484a302c60a24a1c822f2892085c86e852105820ae415f83b503020cf2a12d40909c20ffc1f284a90e4e1aec3eb856d114e3a9c194831f06ba513c144945f058e06d4086852125f635d4264875511b223743e6883109ce509450e834f02d935d6698847708e235d2a31c4e107fe0f941d483e128a30fe4a2886930d46148400c83a4a8bf058ca24910106f20a22a2dc18509c2191432b865b07fe12541f284e502061e14a2e86a928b6517c8758acd15b6132425a8365282e5014a30c3451ef5517e14494392892085c86e92c6a8bb0d5c3a7545b87c20ea447a83a48303009c0c0810aa837506c46e5459840e139aa2bc34516630dfc5988834a8ab132492254359a621324273886d119a50d47c4c3451f11504e1ba9412a8a7363459c54518592513c0ac88a6a89f0ca418f82c4a873269473288b8a58f0d5c24a83e70e9e226c1608160977b43245de52a7869e497e2648f8986ca3dea0c2c6450309028605082c8830b06143cc4bb386a62eca0c2d4390309110e0cb819b088531e6213815696e70a747c447a582c64a9a1fdc5e32791090625a8880830b13940c5817f030a03940748163289e0d541fd84e50cae196c14392f324be0904772885f258e1e947388db71d120f14499424181ca037c0cb81b704824ca446b8b7318f1513e32b879901d20a24a2492c6a89b0d1c9d2544b8a8e17b281cc42b2071511e1b093aca84b1014a06942519dd497e92f8f8d0b79510e08184e50f0950fe0a6937aa80b101469284791a594da61e1807890bf217c5a452f38f1e0e746fa854905914bbe29e854105894ba625984b11a1d345636186cf1a29405686b93ac87f70fec142859d09ca40544d28217032e062c963d32926b940560c5829926ba38540cc93289b1b0d9495d414f80a2053a566cacd08e611e46ba4acd9b1a11ac6c148f58032122e1ab92870e9d0fee56682831b960d541fd88f50ef612d432b806f082613941f0818b01be4d745b98119265245841628ee50cea50fa1fdc8f50cae0e9c1fd83f508261394566835505064b9c0b1848b07c12b3627292e9051123d632b8651075201bc209810309ca062c3c2917d02c6061407480df06ae44041449329048223d49798b73044e4a1c16548f586ae44041f083570096053c12a8227250d1e960c5818526ba4404994448b8ef6005c027805109860b0c19a829d26d1040e32d84df0c1e122c081877509ca0ffc251849503160df496692ef202a0c72245cacd050a0a1c08187710eea510ca2592c7041e082403b84b5018e1ccc272818b02fe057c1be84ab012650f416492ff0cea440419f88f5091603e447788f10602240a245c7c70f921f2c3d28817119a21bc39d84e712e626f44ac89a709160b4247ac4b5280a511c47a544b82061394a1c818aa893065c0cc8216a887510c5665447a88a03d44ef5445816e2542817c55b205d014e0d98052a887040c272818b02fe026494b5441a53226d2a1fc92b128650ac498543d85320ddc1765039853640e2a1dc345285b0d8c1bf4acd89ca2b340c54f898d323e22973c015002603aa566c65b0c1e4b341be81030eea137c56683ff25de0c742518495202b15b4233814508961a6437f4acd82062b349739015239a048c01f80e9285a0d54144542d85860cc42218288a80b1014a1652e7a872040a566cacd02054b4e1aa92d2959b183c07280e9159a4b341be877502fe0484a1c8095280a4dec28f92e6a87304849ae54378d32112a862c47d218950d67238cf6a18b11dc6a74ad3a18a0dfa566c4df134a3e341bb876c8fc315143f04aab86520c7c1654aa3959a2b4c55583011545040e32d8102a867503ca17c0fd02c1040e3ba860f09ca040c32b942ea86301a4021809aa85f062c1be92cd25de0c7479d856d02ba05143eb86ff07c2199c1fc82c882071394081818aa02b010c8e64f858e660a647c24eeb80c22a52772ceeb040207dc7724eeb9dd607bc0fd8ee49dd740540fa8eeaa6bb05fc0b0485f880a2842120c16306aa440412081b726b9053e1aa804b009e)))) (q (q (ReplayFast.packedGroup 6 0x326c1e182151e491406382871d193610d41e181ed169e0ac428082151dc52d3e38e8c9b042a3bc2410c1ed0772100469b8213041a20643eb84531f920eec83e9029169e3ff441082d300c2022c8aa880e9f930eec827486787721f5c7e4450185a60c3441085011076219a280c823104222c441d8500a0870ccc19682ec9f9347d47c5c04f1e8701140b04d418fc605b264dcc9b1a82013c02283b9256d350664d8019012e15841dc85a50e3a350469b88190db6181447a85210c9a16fc1444d41812e15841dc8fc89a7b10e45904c9b812e15841dc85a50e3a3e2c64d86591a6f34dc78383bb1e2534de1e483c320dd326e04b83b907413156497893105f224b204bc393012e2ee42ca853f0a82164c38d85610e3a1c143eb881918aa1ba49a78c9b0776001401e9311101e425264dcffd209e0b4c5964c559a820e4a5a7d07d20523ff482782d305620c32280c68b0a0244521c9c09717722d3c2ca853f0a7615042c985230e361c74382839318aa326c7928ef11a6700f421a82b12642119264dc71d0e36148c2c985410a7e16545a78bb9012e14ec1c98f0718ab0f0c814907d0e0a00bc15881a9101e1fd43fc82cf107622d434385010fae483482791151ff91a268a781a887270e4c79083c320f10e4e3828393078641f481487d7005e3ff440782cf05a6483482743938b9a3bc47928f07086a23a401e9116812f2ee42ca853f0a82164c2b0871d012e4e041e194511de21ba40f7935500ea484a04bc5950a7e15042b0871d012e40a40f78c55209d025e3448b4f193617345dc85950a7e15042c985230e36158438e83bb20c62064374934f281240743eb809707e20fbc69b8f431f223fcc0309045006e0b4c12f855b072643fc0eb4c9b8b2a14ec2a085610e3a410c62ac06724261ba440c468998aa340c6998c55177214fc2a085230e361c743828d3d19361a246b1943928b63542344c4770d11326e62a853f0e36326c0af93bf089a0c1464a4c9b82be315418282ff193534f638e871b0a82163c29f8595052242bc69e945a99372ee49df8c610dd211b464d50af8e3a1c6c2a0853f177234cc29187050d1235062c78595052234f614782230b2a14ec2a0809707de4c6c12a4d3b807a06aa344d38107863bc4792803d060a1a248a781aa9a6f40a421a90469a6716542c78c7784620a4262ac5950b1e1c7492e82909773164c67785950b262d2438e871b0b26150429d8bb90b2a0c146398e1116a60bfc62a86bb0dd21b8c70882c91a76351c086930d099a0d14699924509724c9446c4c559986384462a4bb9969e165429f853b0a82164c38d85610e3a2ee46778c771a6e2c7417f8c549a6f31dc2c9859519de0c1417c8b2a98ef164c3718d310d761c7438d85930a8214ec29f8595169e15845dc8cef0dd21b8c63b8d37060a2d3269bc59319de1aec5b64c7799022db463b4cbf821a0d9465e4bb999de0b24086930d17720d7c65ec34726712ee65dc86e919712ee665f8cbd0dc60a6425d8d3d260a0d949058bb8997f32fc3718cb8997f144435d870305324c145b68bc11a6a17348574b6d86ca1334934944c969f165429d858f0a82164c38d871d0d76519ca319469059204345b68b4f19e60bfc65f86e90dc634dca368d4096db1c7438d85410b1e14fc2ca859328d24eec99a938128e62db42369470a8e71ba459a87d7241a51be7fe82d3209d4eeea37871b0a8251a4164871d078610d49dd5471a61a2d92a37c58f1a9a15049869468a8db133492288d928d71f349c254698b1e51a4644541b8992506c92254698b1e33fc18285950b1e2d6aa33ce1119fe2d6c1828c88a8cb0c7c19087d711720bb2a31c58f1ad1517e0f78ef4a8bb08d45c9545ba70210d479281fb208d4e069c08f06a8a351440f78ef0a8a322e49aa5443894612542235439897a111c24dc49b09e950d6845843520d14cbe54084051a5542be99790aea84b057c2265409807a07bca0490650ff610d48a68392a81306ac0f782b120c94eee0af8f24a387470c2405383899251629c0c1fb2051418e002906f212a418c01e8435200340041c95063800a0ac484a44038812100c53641e780ce079a821d04303de418a9acc8b90dd24832412c4351049445e88b8392a65f10d483c5321a29e1a2298dc323063e16542c983f1156609fc37488b8a5ab12f486f529186aa06b496a5201a522179c39b9200a5bb4e148f2d1e502f54b1e264834709ce21ac43690d3119a49149ac873a9bdb0a646f6520b868e173490593ac8ecf0dec3b352978ef62c2a949c37123a52ece1a28bb2a4bb0d6496e51e982364c82173c03905cd40e607093ba885b0a8c21645bf8c3216fa40dc02f00090b4640d82d08fd303bc3f442538966094a805c07324b9300e1b58c02982b0d941b0835f18293eae1a7816e9f1304849974f17863e0bc25d9c34f17653bde0db82c29da3046481c4ecd819e4c6a762c49f1d8312a41ff4d7390da139a5b1c073076d18ee2b8852081ab03543cc422f833a08ba270c60d076d08be198829d270106160ff81f120a1060611685c081ab19141178185030218ec32886570cb60a1c6b992f3151203545b18f89126611dc49c40d5830a0604270822f0c76195c32d8283287235cc97983ff07ce05cc7728197049206dc44d81610232009c02a80d51f5608040fa83c920a1) (ReplayFast.packedGroup 6 0x375c0bf8da883a71cc439987831d4904d69388ca918ca0bf467a40bb8002083c1088dba81171cdc39a92208003012410781ed0176022c6d78db30aae14a409a800100be36840e98dc50e1a09742be87d107fa370212ec8872242083c1f88fb91b6d074e0f687350e66119c2b687d70df20ee4382910c826b083c2ab81ed0e6a1ccc12e88851076457436b8dc5059e4552045c717017601240f681970116396c02d8557026a47bc41d888503a60f2c73883ef1cf64adc73c81eb8ca621820e9c5571152473c31288611cf104d639a87331cfe05dc233856d0fae148c38183b9059e04d2045c71703da14a41e2808b2242221c2c18581200218942a988611cd2399c1f7862d1cbd022e0f6871701160f1429481d32352223480081ea83a707b438b808b03a607ae88c8e6a81170f14294803103da1cdc39a87310a9607ac2aa8581110e22144469121107646a48e591ef08621adc0d981ad0bda399c04580891b9e015c8bf8dee83d7152c1e285290e6e12a439a833b093e125c0cb8521193a15442c0888d235239b40e9c05b236905de39b84a90676127c24b8c9d1cfd02ee88b85510a9a083c0f6873709520cec24f832f092e1ccc19a8197017636bc0c88c9d0ad20bbc6e28dc10e1a0b543e88dc902ee218467589a11b7e14942d692b7110e21e436383b119b905de88b8551041e07b414386511f2636fc15392b722a6222a05dc0bb03da07ac2a6873709520cec24f8497032e32740bb824b10c23e4c32882a7242639bc43f8ebe82ef399c8fa8002817707b40f58049222e15a424f854d032e125c39b84a90676327403985250aa202ec38688050afa39a4442888d0b5a0f3444e91a904ce02346e7902b1cbe03c46f7817f02ee460205dc525222e15447368eb700b60f3438b91cf03a6223412f91a91bfe099c6f08249014a02ea402c70d235e47ba0f5c62510c2445c2a6873709520cec24f8497032e32742b481eb1d6e189c00141eba22e15a44028ea91cd2149402d83cd03d520162a683870c4e18ac7b28e8d23de40ac4038ddb235200ac1e691ba877b00ac0798086811700ac2928e3e809308440f68e1d077a022c731805b23de200440391a918b639d41c080310112020c1df8e8923620a9c02488050aba064494181c71d3e148c2a386611d3621e42d683ef1d3901260248dd701da0fc46fc51b18e621ccc43f87051d4a196c3c14c5b83da084473191ef100e46a44028f93054e1c3c43f48058422398c02d81ed0492375c015808301da03cc6fc83f11d11022e70e83bd03da201462d88612362399c2928627079a022a8d8cc5b10c21c342aa83bd03da016c8f78807107646a444292b710fe0a9c8d891b51cf146c643081ed1f2609246ed802b04ce020c1e580ed1d1a0fc46fe4c5b8e1a0ef40f68625050e46c42c183cb078a3d9462d8e710cb63a1262dcc5b1f253d9672f8f651cb546c638688851116223441d87fd235247bc712805905ae0c348da82a71f26396a402ce1d077a07b440291b1263739a4988c6451cdd46c68d891f580b60f344544c5b854e21fa402d1b110c2316c29288051ccd316e38685550afa221441d808b079647bc62d8e6881171554386857d011646de02d81ea811722348d488850116389416b8459236d46c638685550c4a21844028e671c4a39a4292862d00b2316c2c0888d235246d427d4c5b878a13ea430c7370e62316a402c05b22ba20ec442880723521c342aa887f054e0f340f5808904ce473c2918029038e092c1248dda89f715a488b91f4877b08441078dbb1b5e369c38683bd09f61f442b48dc089f707b48d8883b110a201443082d50e1a155c2be84fb0da91f4639b87310c4a189c62d8dbe877b07b48d8883b110a155c10787370e6a065c88b8db30a521f442be83bd1b6e14842a38dbf0c4e46e61f78dc09c3b084419a832f05da083c0f687350e6638746dd8daf1b4e37142ab88590ada20ec88b86fb110a36cc3828f9a9c3b1cdc254833b093e125c0cb8e1d1cc6389473680590ada327488b854b1cb639ac98d91b49c3b016c8dc85510ada3a8471a8859100e20ec8d48885079a38728dac3c5236946e602d87370e6a1ccc0cb91170a42148c2a591b926424cd49888702a66b38d475d871315294c462ab805b0e6a127c39984a508d21bec3828a950b02389c7199311110d4c868dc8e750a623a7a98dc7af2623448488c51b9879a0f0c73a4e1d84ce02248dc8de1005a3aec124928b1c394ade29286270af949a63678e6d05a638d2927c3c1078e39c2909c70d1d7d47d61f78e70a2ab15b42338702a29f0f4c1d051178e6e1cd40cb854d0a4143fe29690af886a0e2a832c0670086081404d50638a924b52822ca810b9a2a12299c4350a661a2a800c5570b01074e2ab81d29f93507c45c4d378bee1f5264dc36309963dea5dcc3510b9a094a5a7c5a9177215842d2486786ae12fc9274821906a14063e688cd115a391a109c537200106ae01c85350355083638d871d0e0a0ee464d81ed0b36219c4108501169e084c106905b209e419480e8435007a119440c87f908a6452423f84e508312d3e38e88670a02326c5a7820b07863bf25a7c20b209d1406382871d0e36326c433882103da0ee42b0850120fa41bc10a82591e0e40a401787d7101e0b4c7fe450187721f5c64d8b4f042214025a7c71d0e36)) (q (ReplayFast.packedGroup 6 0x9c476241778002372c3098d4c817702e405d8e6902ba21f471840bb809218b439b8735032e15a4290854b017639ac24b84a5088e10d49888d4c8177065c39a87370ad214842a580490802000424f8497094a07dc5ad8645088e13d43958b5716b211e45ae4007810a012405c80010e6e1cd40cb8dbb1b8236cc292862d0ad20e04290854b1b861c440bb8d9d0176284c4438885224222c47dc838b000e153428287bb1b5e092435982a70d0e07dc49a40bb817636ea0dfc3e1169105de3168525235a4484443857b0177155c3dd8dae810b012405c80010c5202146dd8db30aa602ec6ce8175235a210c42a81771b4207dc7f28dae82ef18a420640bb809217c42008fe71d89021604285530a4a012431485ad017200040bb854b037e02ec4048887110a224c44e9229046217fc12b8288837f02e402481770a9602142a981bf110e1c5c50941bf817201240df85250c52224c8909229235a08c40608dde837f201487f4177810a010c00081c30492010c00081c30462149405c8197037e05dc3868809111222a20dfc0430002070c118849f032e125c39b84a9067632742a98525009202e445488991126453444391ad14261c2c6f040858086012431485ad0172000473a852f010a070c27e823116ca375a042c54b1d3e012473a852f008618a405c8001092e1294223843521fe210c4228895116a48a411881bf054e021438a868a810b1ccc21a8d530e623544330867719f22db48e14049809209bc042863b05be36ea042c26f0c7639d40f581f51cc618ec0008dcb04e237e402b81970b76152c74f80310172446442487b7010a03b45998dd683d709bc31d8e75009207ac018852f0c7602e400083df1cc6016c8dd85310f5e3a7c890854b20360e3c81384fd1e610f7e31d80b90002065c6e585bb04e2152c6fc8e9f00ae14c2137c3df04de13ec73d426f87be012413782df237109be1ef804903d60fbc10080b900621c5c0cb87350e6e14942a885210a963ad441284e50e621ccc13786250f0e3ae22a8c5710ada39a48db8eb684df02e400087370e6a065c137854b2036148470c8551232109be75a91190e2e09ba1efc04905be154c0f586270c0222bc890867903d6149405c8197040215fc442883b07be39f42a585bb02ee1f4472d43df817200c41ef4679809207ac313855305be180445785ad0172000433a85250ae61cc410087130cf22ddc5bd865b0e5519e633a84a5092e111c89087bd0cb624fc33c48af8aa6189c29280b9110e08042bf460183d6149405c86011b6607ac29280b9000244841c78d9d09fa152c8578dc2900b4484388888710110b7e0008b0883d718ec40283ef000207ac73c8ea90aa62c246df8031115e39e405c800103623ab480d86af1c2e1c1416f41b1a392442c0d848af83d600044578b0987ae50c2024c04903a63a32024cb091ce218ec744852901722d2c748871100923a3c5a98808809318ec7448b4b1d221c445848e710a5202e439b87330ad2316c65486250c4609241398dd31cbe01241c74ca98c763a2462d8b4b1d221c4405c8583110e3a4473891211d1214a48574b53910e44841c782491ba52d2e31d8e891ce2000439b84a90e6a0cec24f8497032e152c80d85bb193a148470785511d26397c0fb870d05bd2c26738863b1d1214a405c8001064e1cc419a81970182374c5d38e8d071e44844438b4b1d22152c80d8b5320ea16ec5af8b092786397c2e68df31b6d2d2e7388529071e448444386750e2220247478b4b18b708040fb8db71e82397a5d3c7370e62512a49acb090b8e24d48714b4b9d2239c424b84a5088e2d2a5b2d11d071d2d4e2a580010386010c1008db6881b03bc20641d38e6e1cc42a381d283cb000475681e51bbd2d2e21a8b569277385c0f28dcc8d5f152c3574679927619e45b246478c8e22f2599c249018129765a98b4b0d0a2c724d0ce630d760cbc19a82ef03ea0b5459a48bd8e6e1ccc139856a915f08046df480583d63a6a3e8c1f523dd1abe00087350e62406c9c786ae8f7b3a148f58ebc81730ee400080b92862201205cc7d10c760ee41e6878f1ce9003e45788b321c61ef400780b89143228445e48a98b5a189c2e9486985aa2cda402c7d107721e3c6d947d1878218ec1dc8001078650c46dd463b832e150404545ed80b246d22e8c0311f7116ee39b87350c75153644986790ba10f2e25992c68003080c00042678e6a1ccc2b786f884bb1cd4399939a83a30f1c6db41b18e223e6a05dc7111cf9012688590008003012400080bb0422398c0d8870503a23a841e580510a9a099c12e8e128a9b07b475091ef100e46a41248dd700561e3c1dc91ba8797074473a803103da3a848f788072352016c1e1808884cf4a2c393425d90d221fc74f82a72505074624f81d1032e125c39b84a9067632720e9c24b0bd90746286854b0a9a39d402d81ed0e6e1cd439987d708ce0ee438182cf03a61b5c0e8855b04ae3a7431186451665074e018919a8363084405d8001009207b439b87350e66065c0e991171cea0e0429085230a8e152c0d88e9b1d3e097423386f884bb398c0c8832f0e620cd41778ea10aba0b548f787090cc216ec6768ba70b8e142a0e9c56d0002084473180bb009212a424f832f066a0bbc75082d503a60a14752865b0c8a3a2474e870f1822297412f80f31bf2) (q (ReplayFast.packedGroup 6 0x198429a87070a66324c45b858f0f4232442e68d3a80eb15242dd4007800239640ba8dc903f601d40418007010e3a9429581e50fae38e41e6805903a62a548d48e6f111a45ec2c0855304e63ae20f2c0871d7e1ca40438ea50106001c0ba8dc903ca09740cc85bb241a26942a18273050a0f347598eb90c4e34fa12ec007000239646e481fb1cde085c43441e5810e3a940418007000239640ba8dc9064e0cd475e82c505620f3463e40878106001c0008e5902ea37240fd8327066a021c75f825d1d7a0b1439282b10cc2262443f81e51cde3a1429f85ba84bb14f404580871d7e05d46e48083000e000472c81991cde0b5443f8993055e0f0c71088cf1d09021e04180011cb21cdc39a8327066a158445480970e3608342908ebd058a0ac44bd40078e0a001c454870f1d7d020e12e800702ea372412e8ea5010606642dd80011cb200bc0fd82cf010e3af42a48e85078a22e4229832f0e621ccc19a814d1c720bc40e986e90f6635146a187fd22920c3c24184b31b19097604181990b76000472c81751b9207ec017853d0a7e3af474284650ff6453488c4083865e0cd417787d705d901d61978335010601d403982ec810701d402a801f0e6e12a419d849f092e39bc0418ebf00e6097464e8e39012e1cac2a482d31d4a2a5c742408380e6000472c81751b9207ec0178e6f00aa457440391a905aa020c1d98e391cde01540008e59005e063c19c849f065e01bc701818701e23a5c1f78eb904fe097c4b08ab7181604ac064879a91531cd4399936c84d72c6458d8301164905d60008e5902ea22a413588b11cde22bc10a8ea50aae1c5c1e08e8507de0f7475c8eb3127e4ada457c06904d6000472c8327066a22bc04d48b184d6000472c8327066a082442088af8082388416182af163d09ae0008e5906720c9c19a826b26de07bc71082c31cde0abc9e2840b1bca3acc12a945c9153000472c88a926de07bc4588e6e9153000472c8327066a22a473782091082010471082c323fd22a60ba81c914263a9410a8659126a2d3c75f45558a1a1be20bac001115e24cc9b78ea502ea3afc2aa893a82eb3a5c39b8735142639bc0cc93c51e8215bc2908de511523ae42a285530c5605d47424a138002396429585570e2e160449fc887110a457c41d8ee910b238840ad8e389277000472c852b0e2e1604443915f1dd2057c7104933915e000472c87370e6a0c9c24b8731066a129410a88b11cde07bc49989351d7e1584290853d25de14fc75e844714b924d619783350d760bbc7ed48b1a78a102c45448af9d2e22bc1dd8e84915f3a5c58983c71d4909ae0008e5926de07ec0f78dc91cde010413548a99d66000472c8339064e379412a8235176922761b18345096a2b4a449cdf121ae2dba444c4091ef521f6198832305850e4e2d4856107261692132c36504c921c626b876490c30ddc3b54855899246aa422c409104b0dbc69b4805821a05b23f4d33b03e207fc82f47d98002390421a8e528e27441c92c470d8e1a1c4c38490a68e1b42d438690a48f7b0d841bf47bb86ae4932385c4b50fa91ace87d817c8d5f12d41a28c9a8807100c997468982064caa343c359224519e61be927e8cef07cc7da464f86da392231dc0011ecd18061ba92308ba30d642f187488aff0d648b4457b8d3e0d5c163455185320ddc9d0454d835a0b22297c1ad0135149635292788a0b12fc26b877309e913f635b872a89f712fc274c4d309e9138638c80c48883136c2564213807a084a206d0e508c90f7e14c8355245d0e3e26790b88717064c0ca880c86a3033c7d342df807e4b8a124c66724760bac37f87030e322e420f5c50d10e1079629a803d0d1214ca0e9c059005e4aa20dfd14106e64a6a0bbc6ab1bd902ee1a885cd09661cf205cc44923ce112a043c713101d02162a1839d088210f43278741240213a420c40498ada46f2003c7171d490006000911707521e3c000c001009210040038dcb00ea07aa003c0850c76001c05c80bb1cea398c018852f00b63f7442487b702ee07d404341778c76001c02480f101e637e47f38dd68177001c05d8e5b03f218ec00380770092100405c8001037d02ee00382010172001c04280490c5a174489088871be600045ad902d0aa64c6a042c00700ee18ec024840107c218ec0038049080202e400084a91692074c74d81f91cce372c2b88075118e09c427040378c5248a2003c63b000e021401b81d31b7d00de0e980371666376a01bc1e505be074c0cb87350e6e3aa42b485210a963ab421a8249017614a40348049017200043998037235a448444381770c4a188c1fe8257118e37f4733805f0fd105de05c857b0aae05dc73342df8e6e1cd40cb8e791cf6151c137c5690a4107960f281d31cf107962a980490c5602e40008529049215ec4439121235a1f6413781e5203624ea137c0b90aa601243158529049215ec4439121215d092639a81970e0a1abc388870b1d5a3aec4308ba70ada176a05dc001092e12949c7901b088d021600381d31d35001e05c87370e6a065c0428007017639d474e85690a42152c74f90ff108a1f4c0ae815f1c5a384c159922a817702ec73d81970e6a1cdc2b485210a9639f405c8001092e12942238f411cb607dc43e8e2702b60c9c19a8e0d22f20acc69e40bb809201a420080010176372c0f5c8c70387) (ReplayFast.packedGroup 6 0x221c8af81a50462196c0f44085879a0214043c7310e6609740ba40858332370c1e080751b6501e60418573000e000419c833b064e0cd40e88079042e021c0e1830f02d20f346d58dc3078236cc2a488cf010a09341618da51b7e367412a82af046a2c0a187c3cd1b5d05a60008335064e19d41628573042e074419783cd1b560ac41e287d705da369c1698b18810f020c2b9800100f2085c0e88b4880f3020c003873100ee01e4043828702d20c3c0638a6d1a5e4e4c5da430f800e0c3c03c41698cb605a2187c49f0cb61914760408780f2001c32d8083010e493c022844e810f001c041807903a2021c3c0871716a1021e0e88001064e0cd40ae815f22fa021c16187190ad22c720e8c00103fa07dc71e40878e662d54197833505da2cac24f84a508d249a45a640798106001c03c815d010d056e38c85ef231a1122043c15b03fa021c712871703a2057c70541d18e621ccc77482af0ff21ff43c1830d0e32120a043c15b03fa021c0e8815f1c09074638b87310e663ba415787f90ffa1e0c186871905aa38d2043c7170a56018454a81d1008a233c04341d18e621ccc12e924e82b7000419383351c7a1c5c0fb81d10586233c0ad8e411c4614a41e08eea83a3000471e81d102ba388a0e8c55703ee000439a873105a6018454b8e41119e152470486b10fba1c6422c8e5480f3020c00081d100f238f438b81f70aae0c3c2b4815b1c460b4c0308859152e2a5441d8e41078e2214002857d07de0f7472886271c9d0c3e0008e3d03ee1c5c1878e2305a64752187c0010e2e394c19a8327058a15cc24b84a502b6112c704843919261f5c39340798106001c38b830f093e102c0fe81d100020cd419382c50ae61cdc254833b092e1cc439987830f0e1c9c27291a708a6111c7358e5f056201e44bd8c7b1cb6327431685451ccd111e800883f1115102e398873304ba05a21dec281013505a6927804502be021a041c00702d2195c04182150b521c7c1de815f0ad10ef60b480070cae020c10a85a90e3e125c25283bd0a7e011487983a2877b05a40038657010608542d4871d0e3e102c1de84a5092e111c0008335064e0b1464143bd866a0cbc1778001064e0b143ec84ff086a39ac1de8eba89ff0cd419782ef1cb60ef473f440b80020cd419382c5042a0ce419784970e6212942b293c5269e102c2d2825505e214fc0ad84470ad207a473c8c83086a3ab20f4cc8d17261734644408382d2001c32b8001064e125c3988335094a13fc6d581e90b520e4c38f8dc5058a370c15883c50aca102c2d28dbf0a7e111c6d98435010632521e2cdc5000236ac19783351b5e0bbc1dec1ef254107a632b820b077a370c2b181e8877b36bc0008dab0e6e1cd4193832f066a19d438a82b1058a0f141de8dc4878b1aec16a82ef12ee0f1462f44ff82d2001c323820b03da000427f87af0f4214c472947af800238f419c832f066a0f241e180051c820fc41f7853f077a022c6f5827f1ca20bbc72a825f05aa257a298c0011c7a016c2988e410a7e000471e832f066a0ef404582ef1caa0b544c944ff82d2001c323820b03da00bc27f87a1077a1fdc3d987af1cd91ece01783bd0fee000419a8327058a1c3c3d982b110fd1fde7358ebb237644bc3e843bd865e0cd43eb82ed07791ece73582b100f225ec72d853f01151ebe23287f723751e860b480070cae1cc4399871f0f0513fe0b480070cae1cc439987830cae158c0f4864704161cdc39a849f092e129438e85950116456c00c8f6d08a611a427f83a302b2112a27fc3c31cfa39fc27f8e5a8c8f195c2d4871f0c8e1e841e481fb16911e861e48497094a204422387d91a49191e00087310e66191c12e80048c8f195c40881fb0cae16a438f87310e66097474893691ce1161638f93d68ad300042b48e53056638222b4c2b11c3514ce6a38c810c1634d2241c2d71cd90f162c6922c877b1c7445441698002392c003873706721cd41978733066a05a46dd81fb005e0ef410b8e6300b60f142418ea105de0b548ae892f167620048af84651d3e14cc29085691d3a0f24744865b134217dc58783f104fd14ce3988b390002392c01785230a92150c0d38e751d360efc2e68e890cb62cd2241ce630002392c01781fb0e6a0cbc39983350fae15b471682ed05a61bec3828719101e3a7a1e2c00702d20ef47318001042e392c6dd81fb065e0cd449a8ea10fae38b417691fa877b00047258dbb005e07ec0cc83bd1c5a0f140e987af2242457c2328e9f0b7600047258549226639d21e2cdbb061e0f2474443bd833200047258dbb005e07ec0c78327066a1f5c2dd8ea10a461c3c1de83c3079239d474485490a8a191c1628e9f0e4e3a6c74e82b108ca19844c585590b5a4a8a1decea10e1e00047258327066a0ef473a8549058a3a7c39382b118f90ef60008e4b03f640cc0ac8e12806b00d488783bc82d300047258007064e0cd4187815f02ba0b0c7098039055e0f146eb817502d2120a0bac2091e8205d2241ce2d0002392c19787310e660cd41768e6303de0b4c6318c6118a60d9495d8715101d0f160008e4b055e38b419787310e660cd405793c505da398c1698c6318c2314c6fb87e528990c3e398873304bb196c279878683cb00040fc81ff1c790746000852b0a4e394a0e1c3cd03a105d60e18dca810f125c25285848107)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5132474c16311d124be1b1835f1221246e9c28915821a4b5216cc72f043617dc16c4909816e05aa47ec4b3257523a6399837d2201238e41a87cd223523263f193e8917f06740cb88bd858604849ba48b7833a065c458d317058922be3ab862909cd22a64d385cd133d21a643489fb131a1a044f5486990d2260433e898890d319fc34289e88c6306640cb94490c611fe626a87f8877b0ef443489de91170624471486992fa21644d783630bfb0d342fe485d86be0d844af48598312245a41fc60f1c75204626a8db090130d8c1b289268ff31e046d847f1897a13d2318cee512590ef60c4897d0efa06640cb83bd0c620c7c503891b12260be418289111212197c48e846d122a192e04c93528c63244c17c8305122224240ce819905de0bb40ae8199032e085c42e871b24090ef64be877d077a1fe426b81d124fe1dac2f8863110ee0be4477899b261e2e444af46318a0a10043be81d10fde1fc43e687a310b22c2c67385c30c9618c23fcc3bd12fa1fe4902869d135e0be41b1883f033206744ca89e505da049c9e547f9902206640cd8869110e13441b88809129a26441a580b70ff21f8c3f690d327964b2c5b782d7018e4f744b1480986820be44a580b70ff21f3441a88088ff3006442c816b021a1fe2443c9bf05f226a2442c2fb060a2642434c01910221df425f8199033a0bb4177812702b205743fc885d052221a438d87470c964852434c199032e3b944988945125224e41b184d123ca3aba42ec77d097e14742898199032e085c2cd871b0bd21d1a408c19900320674478890705f20d8c26888ef05da049c0ac817b0ff220fa1dec97d004a00643be831f140e049425f92150efa0c7c5038025102212fc891835d0a3a144c00c801f082a10442f4883f10ba1f3441a886902ae05841de887705f2266c477930f12bd21dea20899090d30d741b98ce5136a23c4987896290bb21640e8837327d227b447e8b6f12d920fe3f787ed0f9a20cc672883e90231df418f8a070332197c4088859907e0be49f48998907f4fa44d948118332197c3e6883510120be44d74809a876264232fc14d0cbd18c62b98631199a0be44dc4801906a50ea3fec69d21bd1fe63be84bf16161a74226872b0896232424d426389b6098a3fbc5190332147c0ce82ed05e60ddc37c47d9921e033c4ae47b3928224b433f89428f5f1bd472147a1863e0bb224fc6f1093d191e308876c8c2b1aac81d45eda08a28722ddc5250f1e4c322c0c72d096e20b22bec3630dda3b322b0c363068a43322a9c53d224d14c637886eb0a4114ae26a846907de124c27a40ad816e02b488d4527868e4b0a27fc6e10d1e0f7424f44a9821a51aa24fc4db0ec9120e25f8481882248521d7c4bf09a613d4585869d25aa444c02783ae889f1f34466938521ee1cea223c4110a0910ee3b983570e95102e26b84bf0ed2074c3b543dd8c3636b201ac3bf00690f1601781f100b610ec36b432f8ac244da187c06d11fd09be04a8091004d09763a5849109321da48808da2811b0f0c04641e386b222ac92e91230bba14820e9c5671eea448a0e8c6e31e3d070e2db826e83633ecc65d86b6834b0d1ca164175a70a22fc6fb4087866a1cc4193800105861ada042c4df07ca18541ff40838dfe3e1437c400f801e1a2a03cc045229d01d61078b0880e301141cf4021850a1e1a003c0830e2e021c0f6800700f2020c2b9802100e24d643934071833201d2010c00700021cd41938731066a00842a488cf05861ac2010c007010a000419a8327058a31f42b4804f00f20664010817500e243820bac08500020cd419382c518fa021c197817505e20bec6604175810a127c0008335064e0b1463e8569021a1cc46a187331a8a021c0f68079094a099c6e58ea7034a2b82010c007010a000419a8327058a31f42b4804f021a1cc46a187331a8a01e40cc849f065e1294010815926ee2b840ba8267034b43e43f1938482eb0cbc042849f0e66351419a84a508d20bc469c9363198105a67c682f103c5021e0038079033216ec2a4808501061c5c0008335064e0b142b980870e4e31f42b484a51172127c0ac8468810f020c0038079033216ec2a4871700020cd419382c5010a31cc3eb88b9033216ec2a48545010e05a444691a902ea0ac471941758ad205d4158815f1b8505d601791e282d306642dd85230b02160c2a982b10c4a22f475a40878002114c3988e4f1ca6021c240885d111a20242c18e510c4a22f2043c6851a861ba466182f919ed001e04280790106001c00081691c82000438b81990b76148c0438dab040200c40ba88770b0505d60008625117a39442a986270362393c2a18e5282d301e40cc85bb010a020c00387310e66021c0b48625117a05d473d862b04ba39c20bac1fd0e2e148c0ba88e90ff6457c8d488871f364aac2a98dc11d6e17b43eb8e3082eb189439882310bd61cc40ba83f1034a3aa43158e8c834b173469741758952127c398873304ba0ffa0b4c1990b76021c0fe87170a46160c443888d2242457c8d48ee902d200f47ee41699b6638340e981591c4d021603c8083000e02141e683c1010e36ca042c007010601e41e6808502d205d40e1416987de021c6e04085833216ec2a283cd010a021c6df40858aa60f3404286750e2e000419a8327058a149c3988087038636ac0fe82b1256e) (ReplayFast.packedGroup 6 0x396218dc6c30d990c5e18b831a924f15bc972421986960862492c3732421247e26c91a4923b45c47b748f58c0a23d2189c377195d0aa618982a892230d645a0490f86ee4e2a19bc339066d24363ba8b8691170a843394885884e112243bc37715a24cac5ba4869853e04fc8c4440b8ee6102a09bc731026d21661a2836309961abc1bf80ef21b1167625a848a877b243c1de8962820321644e9401f82021cc400f83590b3a4594880459d8b3a007c1ac819b032e21dc1bc837510d222144868b6b04aa170c4eb89e512d213243194885803e0d640cd81970bc62dac12a486982022674006898505f226da3fbc3411111167600f835911d221da228c35f1351009670f82af1cad007e43b8869288a138c1be8025003e11440cc819b28921fdc2ce80f7018e22149bf828c910b1dc4321876a8b3b2434202859d138521de080818a90d3009400f873102c621641428379121a440419f89af13ca12d492f485992a226bc4b484b52191009608087310512062c0b1837922020d5c49b89af060a25f200fc1010032007c0128023274d11462288077020251143fb80fb13a6101404c89c28fef511408087c90f9a274c4a884b51f55114649b815f08a205740cc819d05124624318c88512f20bfc4bb4451833a065c228462f8332067455e43bd86da244a080c101135d0bde25f88108203040417b83bd0c6218bc42c463182020bdc0cc819d0c620c7c177886905d918c631783bd097e448c326865309d21fdc0ae86308c5f0d5c3174869877a146428f814d26561be242cc86913460be44c447d986ca0d844ba46318332065c77294490c620c1c4a0462f897e448c32992148203062442c835905ee2dac0cd8197020224dc14087d9188a09542e18199068a0dfc48b89691116275c4198835106e15f47cf87ed0f9a1e8c24384cf0c5e05e43ee816c820321641ac819b032e2dac12a85c303121cc40ce81ed02020a3c19e835d06f624444f24859851a062417b8b9113ca0bdc5c8891c85ef062427587730efe0ef428c851f10b226ec4df891306e2243c17b90ad11ba1fcc9e58127123e1bec43b91c113660e9c23d89aa923f06640ce918885ef06640ce86bb0d861b044c882f7136921663bf81890ee6202442c891f13f20d14268857d122225c242cc773124a279442c936112d124963b989e50ee6062448ec80912230ef41a2837f1066434c49286bb13b6434c0cc819b23a6249c48893d906e62652488c199033a247448882f7829a0dcc17b49278d8624968568916924726544f2891726c6273a1dec8670779246e2048d36921f258c47889b912264d2c4df490d8812275a485c23d13e5241e0ce819706aa0b0a481c07902c124061be86e11e7623b61fe92cc917f06640ce8e14916f19d448a46b1a4c213d211ec635116e08f40ce818913be1ac440491a1125d21a6183830112ed1ac625d85130a3e1ac41a2837f257620d443487cd123522de4ef8199047a18d445f831f287e06244978197095312ec1a2837f09524aea31ac189033208f41de865f032e4c3449788ed120222dc1aa863492031ddc48046358c6a27ac4ac89050972431a480c4d3033a065c370927f0eca0c7c9ca852a91db066411e83bd0cbe065c986878116d623b493d81971202240c45e89de92070bfc4d44901920227fc493890712762512480c345032e1cbc45e892513d6269c4ac890512863abc14290c312e6033c16848ed8332066c0ce8197050e0d54161825502be19343948ee50dc2251445e8942916f24bc1a2819d032e0b0c45b810d13fe24944f589a709723aac0b64635832e22f431a438f8eee49fa11ec93f13be08f41c787790a32147c7c0926f2655222e4b48917019e23e23ecc36306c20624486438f8fb227bc4fa888b12ae24a44c4920905f21fbc4d181890fee248c093838e9117218c48147d986020c2c183888b0fb208c414647d9911606643ec894712a625244a583611be250f40c48833024e242c3f6927c8fb30d14494898311da06243ec8c75121d222e4458901050224b4494c355116d24060cc89531292252c494943d2766049c485836311cb133c98f943a911712ec472888b130e267c48093b3218e0d8c48f488b8976482c43183631115239649e886311c9256e0ce8197243524fe11e877713be24fc1de88b706aa2e44146493f847a24e400f8023031203ac41fc777107d12a633a883509520b2211ec23d13c924ee2cd82872892256c03b82852726033c4ba4635897627e4905893b116d08f631a823d077a065c45ec8bd0cea32fc16448bd8976363211ec197077a4c341a28199033a27c44ff89eb099a0d9425c8189124a22f449f823d063e0d541768959024e05ec3f787cd250a241211ec3bd068a06740cb82c3021a05b411e87e2927f27fc4f89363134d24ee1aa895a917b13340cc819d032e1aec36789a705e60bbc093831f02f60b0c3f7810d264918d628c851f0df224ec45e8365127e27bc26689fb0332067417982ef024e0c7c1ba88bf1246262431a817a927f22f41b2851f0a321be40cc819d060e0bcc1778127063e0dd445f890f1306474c86a93ca917b147c28c86f913fa06640ce8197060e0bbc45e898e927724ec49f89fb13de268c3678b6c927f0c044d3899b0d822db249dc9a9060227f249cc4d724e524d60f98dae917b0c7c45e49338f4e)) (q (ReplayFast.packedGroup 6 0x24544e8492586c6149a223c4471215248e14c93409217062448c44479216111c4f3890b12461df44d889dd074e27442b092929247120c485491f93ce27444b09244922f2e444b5490b93c2245c485491b8cfa4aea48bc4cf074e2742284c3630a12140c46c87ef215a41540bd49138fda243e419943a921b1344483490b93620d8c1a3872d070a0e0c25d92af091d241e3968385070624cc247490586ee102a47fc2dd0789070626f81c091f30a648bc84a10b79181e34c819c830f181c0c348f59e3607d482f48f1a83a358a477c06f1ed923a625f874e91c3513c9bd48d783de4572380c4bf22e21c0492b839c8e0312fc8b891230e8e0c7c1ab85490e0219aa18cc34709661c3c38a90b128a908ce18c823315a501360269402917f088c13f48bd8652440a457c839106220cc8698365099212cc4578970915312d41a3925e90e31ddc438489b8802497a443c409062906a615a81a88dab198438386d4835346fc0d4426f8a8616e40ce4019803209ba0e1c01903850f7600c83dc8a63006429841d38032074a0f1c01903c513fe00c84fe88170064205404980320122045c0190115217600c88f49013006499447e980324e8a3ecc01927391a4600c869082a700640a947bb8032226a189c01906251ece00c8ca08f570064493476b8032249230fc0190c3d1d3600c92c88e1700649f946e780324e22366c01911ad1b2600c891e8c0b0064302467780324d9231ac01926ed18c600c890e81cf0064073462f80324bfa303c01925f9176e00c890c8a430064962451f80321d3228ec0191b45146600c85da8a27006430344a180321b9a228c01922690ef600c92888713006494341f3803248e20e5c0191efd067600c8520804f006401340d7887200e406b419b8682497a0ccc1031c0d065e80b819720ba07c478a419783fe07cc77c418d865a12843b541018976149a05fc85b0f7502d60f7905e80473b2c11a8f20803f1fa499d901d03f240fa00cc9af033a04040cb88f9003e0a0c1a38613039620241bf8833033200640cd8023017e245c4f293d906e6265486987ed0c26072c40483470e5a189412b8513033200640c692cb279642b492c909d05b6033406482dd0252156436488290b6a17fc44f87ab13b6238449189590f2221e44e483a5016a0e247a241cb8332066c1bc937c833b065c08089390339007e00f89de832f007c0cb89de833b062c074819903360dec9bf4197833a065c47889b903960ef40cb840908a204041bc8163003e072c1de8197096613940cc8787137e24c426484e710da146488086cd03de39ba28cc29106aa48244be445182020a044a689bf099224aa1dec19703961394080801f137223c41de8281129a24ac2638e8b13690ef60ce810110e60a420cec7990395065e1a381cb09ca040400f819d032e062c1de8291264e1144474835b09520c641af88ef129622a40564451832e14644be84a9117a114228ccd19110d0ef60e584e503160404140875f125218c2187c4e5047b21cc0c541cb8202007c28c85130a3e067411e81cb0f0e459447f800d0e660dec429818b10e60d6a11ec30f0397007c31a4101820214740e5801f077a26444d489a712be267c6f8823d106626748698854877b007c0e58101077a1e1c187862f0fb219dc482897313fe27dc2fb84090e1519de3ec84b3068e25c495d837f0cea20cc86989e509925154846925f0eae1aec314872513e918be0e58101137e18bc4dc88f112c60dbc259891a877b007c0e58101047a06241de4101803e040431ac23d135d18be00f89bc82031474080818b11d20d544be862f136e0be44ce462f8202062c474801f06aa25f419f851d135e21744ef8b31096a0acc95d45b1988603e228ec62f03121474080801f033206742d8837705da0bbc11e86f502b223c44de89631376244c4da8907261e44144bc45b18396007c11e83bc8a3b072c00f81d1031218d41de41cb8b621ccc08082870a32144c28f819d0396058c1be92d30c6222fc0e5c101050e1ecc498896311e216c428e85190a26147c0cb93491226033c48581cb13220ddc0c584d50ef21dac7c886430ced242e0cc8f9f0ef2062a3d9c5b102020a1c00f823d031623a41aa89df097625f411e818b1c0e1dd418287b28b6327944d7801f13be007c11e944d106a23343e6883321a60d1c08087d90e5e189411893851c8e374408686750a5a256c4be867b055a20a42d885d3112206344e988e128aa25042ac90e2882f12f420b84f4820326bc080801f047a242c47f896f26062552080c4e5020223e24bbc67f257525a686987ed09a225a40bd492b88122ee23d9c92b0f6650aa4bad0b1252525c6259852692db1fb486993cb12d3485c856496189a64f9a00fc01f11f125761bc813692b318ec67049579e6e013422640db887e0e6c06d463b897a1fe2033c0670086152c31d495380ba027c80949518e821eb24a4c29f24c522ce44a88b281af03fc06b49478dba0a841784945812e4faa4a1c725041a1caa4a0c36509922c8a49ec4db127924fe37493f8810f1cd404342498ade0922318c63118a924f60a68c9889d312f4274493b897a1202197c19d065d1ff626087fc8c8f0dec3234937897a444a0bbc35702ed0cde29b8d3a83570ad40d5432b86560cda0e8c77703a124be0008daa925b000472546cd8002) (q (ReplayFast.packedGroup 6 0x62456c412d806e33ec53e8567031226141a3899506fe20cc41a8d59184e27343188ae90fda1f3446684bb060e0d540678179285205b46fd873b01fe02c40598d490cea045c6f687cf199204b43c64567868e07442b3837f106a23343e688330fda29f40c4870509ca26146648ae9184e27346fb93851c8e37440678179016202cc08680ff0cea170c096896f0f1a321442b860b08fd00de6aa818b19f600dc53e896b130e0a0c4bf89738ebe25ca4c3c96b19f629f41a384b3136d25ae67d803714fa25ac141897f06be1d7c664496b94fa25ac4c2c9a11aae267c6ea496b90e600da344c145162a1b8c93a4037806e35522b3c361130900de67d8567031629f401b897f06ba0d941b0835f1882302c3448ba512d500de1188987006e492431849878462066401bc4b3068e00dc4da484d909a48a22b3ccfb14fa159c4bf8361187a218c5c2497f868e0dfc4bf88348acf062c8b28cfb13621e2c2b3863092d72fe41838c3e8c6332141838d588acf12cc2b38987106a1f344668df7270a508467180af021a19d42e1896a8acf0d541be8e2b018a159c041833113660d841af8c0b0c62504c404917893670d541a388fd23062cc24d8ccfb136226cc67d49b792fa26d692f8d5c9367309c6f88835241232124d8c9af187a111c62089b106be154460549b1868e23f44b88b3106fe19d42e1810d12de20d24d7c3471be20d8441a88fd12e22cc433a85c3021a25ba428c81d10a126ae07f89a98f3621424bfc7cd12fd23e61aa8163053205141ba9413260e202447c420184024f024d3c2170e3e0b222a8c1450aa1268e6ae8d590d8633224d0c0b71789267e2e68bc4933b166c391497386ca0d7c66f49538d1622d4427489586ca0d8c57d484d912a21321d1c97307450d461a8895282eb0d440ba479386a21e4a4cdc35126cd0c6e1a8831a8f2b0d443ca401186a200423cfc3510f3d1e361a8878c909b0d44426485186a2214243cc35110f1142e1a8850a909f0d44427499986a2438a3cdc3510f351e461a88790932f08940a9499586c60d8455d49938d261a8c302499186ee263e3bc932a884f1f1421380e6931b1ddc5c8498b889a112c1ca842513130ea442e49879be25134620403786a212cc6138d5d139a0d846f884c91b1a25c4419852d21a61d5c3aa85fb0bf200dc33090ce930b0d7c6054983a4be362a4c0d20910d925fe9198bc481074b6c041497d8812355a459d22911661a2a493c775124d216642c889c92f71054493497986b2102a33bc76f24ba19da4b9c017085d25be3e68df7015e25ae948828e8cef1da436c867691630d540d68299116125a61b290cd2355258e1b08f7a92bf12d47bd49319bb2078a0d2c8350349249e7c0860f0db2376428c885d0b1e1972068c05d01a21ee63e687b891f7100428247b986a20d4c25d938502de03fc01987b8915f20a41498bda85b70dc439787ed21a60b6c414477185322bfa223c8af28990e1618f8bda87071dc42bf4351870624c41a8847313a10e0e498835108fa0e9c4e2435193ba257c4f38351120224c44e8846b13960e0c4f083510ede2f944328997124e26c21c1c9630e5a0d4449884b5070a0e0c4e884c71096111c238886b119604344e284e71c8e19d422683950bb6276420488fa92c7098c1a8c3510315258692c92cb279642b42f880c7024e1aec485495f936224c41c28383251a1d9641a82648dcb0a8495c43bda5f6384434f83bd0dca1c92304c731257a38441ab869f092612442ef85d904ba147419486730eca18241de495b8dca1b6c0ce49558c0a1b32223c3850706111a4a6c32325e9252e2dc9122926717943a74263828e098a498c35113a924a60498e4d011e009a48fc69d16164d1439049198dc2245e476831c916f4eb445b8832921708fc30646478c8e1e2a483c37d1e7522de4b481d9052101b63c3806c91431dcc5c8435186a226c2223d38509763cb21a8c44706a22712283c8cd0f9a4e1445b8e4686a30d44485438189a647021a8c4d50702276420a8351139612f427a87790efe279c4f084d10976241a1a8c47b06a1140e25f877f09e90d461a8850313ba111c4e289d10ff212f423689ca8a070d44283850313ba2784284c4bf0ff1141e1a889dd24f6279a281c3510312114c31284bb0e5a0e142818507070623ec48c889309a215844169259114214221a8c18913b20d4448c490d874224da3ecc77909ae183c7c084151c5e15b493b4701873e0e740098d74870305cc1a84325865a0c942054351921a0e141c189e1123e1f641a8838113ce1cbc48b43818fb2247c2238381070a0e0c3b987011d06245e417883928750d46223838109a2279c28287730e02245c47d83f106a11f6648f83450fb2134426789e713a21dcc4e38865132e249e17c897e8fb30d8c1c2838306fe20cc42589290e5e249c4f385c30fb1247e1a28363090e12e44e5837f10661fb4869817b024e24a449385c30fb2279c48f892b88b242b23ecc7730fb124a622389c5080e23ea493c447138a0d8c1bf88370f4618dc2ba89dd0efa1a744a1491586f6102a486c9190976245448689e6922b24541b183470e5a0e141c18df1257620cc41a867510961f34267816d13a2043496a8439139524561b183470e5a0e141c189170eee2774a1d92bb106620d433a867d10961f344e584cf02da) (ReplayFast.packedGroup 6 0x1bc626083e507ce072c228844a87ef3cf442b426386b2130421184d902c6241c25683e507ee4b3437586f110ae072c3a7420d8012098c1d384e50316108c2728679080610648ca90eb0d76083425a89198806270a106c20d21120f041e6906f1e26251403c426389ca00243cc8263028e1e1c1ac895a801324640049416937b44b4499ca8f1496182c54f4919874e13940c5814721d6002425a8919104b100c499847715262a344128a30926728b453c882514e5245e04991c69187101456d847d08ee324c0cd8d828daf241c73286fa8da705949d74009874e00220d7c3590d3624ca004c4b508a613942018419035e245c0c58adb02e643ac0a39005051e07b436b82cf138e00243ef882711861b4c86289c28da71c3c369819b061926ee06283fd120d245e0d784e50f121b5c0a686f5122e062a36bc1af218a49c456d41af89ca06bc0c590eb028e0ec436b86e9251e363c9fe899f08521c942ca81e30d6d1b5e20184e5083206bc0c586791d2a26ec26184e50832100c0c58147200a43ac0b98e95000e114c4d2905b0dae425c4de845d228e3f7c441913b02be25f236bc0610aba0b7400487df100e1b5c4e2c1ed051d06be2728419031643ac0a389190f0e0d644e28e650dd24a3c1ba92c127fa0ff406f919908520ec4366833110ae06bc049942f04a92716272818b22ca051c48c87871377051c48c90eb080612d44e286bb1376270e4e18d30938b0d640a38919080612d411f899f232a46641d88429054a215c3a7869b033a089c2e093070be20d743ea8d5308ee341466282f9190126f625a89bd137711dc4dd8d52937b26f44e1c4c9182e51624dfc4771aa526f664081151a6926ee26484e710d6434c3aa9245131126e61a089628aef26e42bb8a0893730c1417f8a3c936f3d5c78880ed1f5926d64d28217051d26ce7848f0d0c4e3c2a357c6af15e926c62048d66935726ac6378d230d0a34324d5d19318e219f463449a3881233fa4d0ca7b08ee29b24cfc493207926562e0819c91eb0cc48f84201840223d24c6c719058d0ade00082b693170d944c4c36f1805261e317842b110526162028d309307162c2c9819c830f0de40c3497f885211a24add3ef12b63dc24becf1326123eba4adc5e50bba256a4bdc40519dd25ce214867292d711e46b74931829a424248fc40919111ad62f286b491f70a7c09b489d896635c244dc51910ba163c5444813992a11dc1d38c7e8d5f1a1433e8ac88aef0be4505434980de009a166c0ff0272044c166414f806e053c1a482f78efe0bda1a4c3491aad14761ac8a06869300dc0a78349114233ec28e8d59068a35741b2837f1066434c3f6818915d24f2c85681270d76268c848897a8a3b29f401b814f19f60d2425f877d10ce263424083451aba321469383650312101c1bf8ae9106620d441b84d121a61f343d1924527d21aec48f8d488693355c53e8cfb006e053c25f89cd184e0d841a283490a3a3564146837f06b220cc41a883722461fb43e687cb0f46170c0c48ae90d5e033c2be890502f2121c6648129285202c405988fb0aed147653e814f03121abc01b814f14fa0d2425f893105190d263b981890d5d053e0a78d54847b497428e423b88f22f420a7ccfb14fa053c1b2823b096a431c5e2423b847633ec0a7803714fa12d41a48d5906ca122c2028d2728ae043423c8d490982262c34a86a71311053e67d823b006e29f440984b51342053c9918be1113a431c4b98afa829f29f401b823d029d204e01b8a7d047a0a0c0a7cae9029e309a1a4c5e30ef649742e883450d1e181442e85871136197211ecc0d1ab908ee11d8d54846f204c1a08361043608dc1a4423b94fa08f411d8d1312fa12d41a28982847708f453e8cfb081212d42458d5c8343172c0d0823a8d5f35745749361184d08f653e86af047a344c25a896b10e62f74863835f01d2504c66e496b90b22be211eca7d19f608f442c8ae9096a0d1420489a128521f9c3e687cb106a03dc1bf80c706be0c740a28cc8847b08f4357ca7d12fa33ec3578a7d096a2f148648c268d5f33ec01b896b0d5d22ae0d692ac8d5f22ac3578ae89157356423c8d49115625ee1838c8492df031ca09496b806e137c33b837d031522ae260812127921aac2f285dd089610941ee819d0ada4b323b3c76f24ba078c455874d0dbe1d9a166c2cd0021238e3b78930912b1b643a645e984fe08ac2f447ff8cda1ffa42bc5e50bba06722b7c56f0e051f3e6c58d8919b91e4e2b090ac8c630d9447193ac8aef03e431b8577001615d43c944cb869605ba0a7c4cb068a15f201bc0371ab504b62568671085d00de01b812d029e33ec1a38a7d0976062444a852725760dfc6ae8ae9139a14b4419883509a215843f687cd215a1d5c0be817b1bee4e1433085590b5a033406480b31355053e53e898d031233ec25d893906f61ccc574898506c6088c42b92bb0c4219d4318931906aa37b4140814f01ce2aca0a7c4bb199226141af88572576149c08f86310cea170c0a7844c825b00dc53e812d19f61f3c4b5877909ae10543f88189132a215a4b5c1890ef210544bd863b0ff2183c3ec885b0b324b9c144865d0132502a42bc4bb2576356433e8d4885bf0b7c8ba45678ef225ea096c12d0ace00dc53e87cf9aba309c449818915d1159e096803714fa345c6898c1b26c2)))) (q (q (ReplayFast.packedGroup 6 0x1436bc1fb28bd07d60fa86d703de3bcc21a8efa8daf3bbc21a8ee683eb07ec0fa9019086a404230dc61b0dae07bc76c84371de51b5e77384371dad186e0fd81f51f86404230ac0451bcd02d605a81f703fa4072299c00503fa07bc82840b5816a40fa28dc50d142d13f67f584fc8347457c0d1449f9f664fc220cc409185508361e683c11dfd040e30d849e801313940c581030012083420c8e070dae0024299820c883313940c5820d21d61062131c4791a15081e1a98206841b098c106450180324d720c3c4dd028e061a081c10309ca3382103c50111b1040e28d800909ca040c30a83fb02421e1499692fb040d185628d80090df6098c1d38ada8a63130430a451b8a36139400487890316241c8f6878b101214c228dc4e50a361e1c27280090d3e4c4c0c58ed1028e18d4194918b051d0f2e1af83611455098e272818b0796002429982630dad106600484e5031614cc20c826389ca062c0048199031614cc39989bb04c61e2a35ac39d0a922472298c1471da218d40db931310fa1aa4373874125ea14c496643cb874e1ad41e592948d6b002437d86b48fab19242c389948df74bec1d8885d11361a8c1d3891c8d6b13940c590eb0796139428d84b5074e209228dc90103150f2e272818b00120f2c28d86b503321b5e36b842306aa0e9c09091950ada1bec933829d2479146e2728ce109ca062c1e580090d6a13943ea84198f12219436b8813096a13943c48423232a0e9c35d856d0832246437d847d0a36359a3eac3cb0e66098c27286b50f1626ea35ac4e503160f2c0048533824214940a3932d12050f2e27283cb0315110e1b2835f15a90f2e35a82830a6600241e584430daf399440486d688870d1460a837e879714cc1e58009106620d486987cd2176043436b84430faa002408686d70886101423c83a71a591f561a284b524be25aa221cd4f0886354a36bc35505320dd40aa92631dee18d2299c6b5033200221e5c6b50012248c1e58c1500120d147bb933d068a12d43ea8be3267a12d43e688cd217614cc27384c908721b5a3eacd530992139c299c3a70a651ad687586b50faa0e9c1a284b50806497c6b7847d1a611f5600493970d6a0d143ea837f06be0d84604847918211f5641a87cd2176043441b87cb120e031c0bf87d510270e9c20147d5a3e603e235ac0091246240460a834506fe002441a87cd2176043435a869f1da2051c989857b065218d235ac9010d691b5ea108d708d6b002435a83a712b51ad661889af1ae1147e4a5851e8cf31bd417945b18be24e622bbc423251d122e9fe859b1b1d0f2e3ba867886370d6424984290e961ad489141f984462572005c76f0cf100261d384e5031607e4245831b00120a0c211800b0c4e2dc425a897b138611f468041f983f21004245831b00120a0c211800b096a465435d83cb138611f40cd8d6e83f3058c003831b084613641d883b30dae0c6c00583b30762108c8ca848b001213943c285b103f20024143857683f30c6c00481f90bc613041ac874f0d4e1a5410341f989160c6c211800b001213943c2919507620ecc0fc85b19cca1bbc06f83fd10ba1464228865d27224fd20fcc423232a1aec14181f88917122c004890701be0394606831b001616c4313ca6908fa29822d8c5b1018e12d44bd845126ba01dc07c87c9119a340423e883d1a5d16c6632847d18dd122e004890701be039418d8c0d22620a0c00582870aee0f2c1438307096a35b4063845126ba01dc8e68045089a19d495d85b106c250321e5cc8b08fa31ca18dc4e50316002ca0c83a700162b6c004831b181a002c25a94051186122c698431b89ca062c0059419074e002c56d80090636381c00583ca8a6726144ad8812879712d4a0288c3091614ca18dc4e503161394261800b22fa058c3c289070012183ca1192cc8377178c94b400b83760ec4004842300161e648ca86db128a21720ddc4e50316002c00481bb24ba17443478207876221720ddc2070376083667c83a708ee33ba103c3a7134106ee004800b041a0e9c1d884c9096a0a0c4ad881309ce21ac86994550d76465439484290b1e2172005c7990012002c1d38423251e25643bd927b232a1aec14381bb0aee28fc52882fb141906ee25a81f912f6341426481ba83f312d40fc84c9248a237446f88310f4e204c27341f9991e0be4669400b89ca002c0c541bb89ce262410340f7a19a4912005c009074e268432d80090ef6139426189bf028e0e9c00383b10506058c25a87050c4a08c4229862709920f2c4bd8c1909ce0dbc435886f0faa434c3e585f10bf217ec3aa86bb232a242c21480c7130e21740dd8523000a0a1c07c80f71b96002c0c781f911fe41441e68cee83f33ffc7fa83cd063607e491a43cb92b60a0c40983ca937f0ec438e858f232a10a442e481389ca23c46f8940c879712d41e5819b1025256e26484b509ca20e441884e711e210141a988211a49189e004877b041b0e9c93d89bf0a650026004820d12b60e9c21184d909ca001c8b283b10766189c36bc4c10de212b2313c4e5031626ec1d983b10846465435d90eb0832100c25a891908fa359c28d86d701be0ff42289093139642241e083cd0c4e41bc789908f139b01147e349cba3be2354226451b8a22146c8e885a10bce424c4e4d0890c4e423a4adc4e50f121e2c8be82630315) (ReplayFast.packedGroup 6 0x139c43687cd119a42ec3ae94208b9f15644b08a8511f2131c1038c130b8f0d7c2d64207898e081a2d6c4b5068a22222acc6250519081e2048345096a258a099cbf322362a82007c00f02662ffc5fe820708422dfc4b087050aa30d94259846b0b8d081e007813317fe12cc5fe8a29040e10869248c00840f0d948634133884223e41038a35147212d41e585db026628ea103c42111f200244b082070bb630aa103c35509ca15446258c4d0f0e303c3198f61040e30d22a8cc15185e15646184421884228d46258b890966431c1b2835f189a15446074421945e49242108c3106ca156626484b3257625c4a2688a90cea14b4419840521a61d5ca2a85ad0d76156433085ff118a227c4b2887888432e3431888e2801f003c4b084210b9d1a2e36e94008b9f3224382924904620d8464684b308d6171c6474421801e0d8421085cf153a12a614781ad095118ce35291291bda1cac392829d27bd173e210800f0bb6173c54384b506c204ce4b092bb16da11c433a86bb0d9e04cc4628a528b8f0d1c263837f257625c42e388328b9f25841b08aa1068a173c86694548b9f1aec367860114bd1086007835512c2002411884210bb6173a210c355046210842e7c1171ad1171e86985ce88430d5411885c7022f37c441a87cd09660d84263834708d64aec4b8852d107220cc3969457206a50a414980b3016220a410f85d31122225c40f87d3105e108408b45cf8a5a2db43ab86c71165171e1aa8d710b8e1a942dd91291bda231414e856d0e05171e23583450f7a20cc86994551ec21aec3008cd8801f1c14319800f149a292450d85c72492293a2e3d4471066434c1b089710b9e171c25992bb11d613243ab94550bf6198442788b510421a2a007c63306c2003c54e85ed12e122b61bf883308d6434c3baca931ec2295a007c00f0bb7176c3ba9330801f12d49f683610e0a0dfc419883521a61f344568a2511ce289c95d897128ae50a4264875728aa14b401984390bf617e4330800e915b0d849f6837f106a1f3441990d3096a1c144a592bb12e214b42e38a8711ee13243ab94550bf61984456895292970d849f6837f106a1f3425a85bc8c6718cc35c87bd106a1f3488d8b928c6718cc92483450f7a20d43e6911b17da12cc4d746338c66252a4c2c46b1aa5252e1a287bd106a1f3488d8bce8c6718cc01b83450f7a20cc41a90d30f9a3d84a2a86bb0c0233449198ba08c6713241b084dd028e0d143de8833106a434c3e694550d76470425a8f7b080a0e9c6928eaf176909761be825c8687102426488450c6625a425885c3067e0d0c7b88b9491c74924628484d8b5a21323d0c13f1b0d03461b18df1106620d43f6817d01a205ea339c3630ce51da606383168ecf005c0098156841b1d9c10689d68ecf0eec1e383c91e0105a60b482ec8d2b130434a894a8cef0c843d0411b853e046c8ee41bd837a23622e5c69d089912262e589a8846f1f347d5816b091208da15bd01502f508e610d94471b3e08e213ec77b056d01ee03d944e847b1dbc11e41958ede0652113c22704f9046608c811d004d08f61bd8767092249ac3b48617047919ce25d920a832b49741ac8dd90cee238c19481951cba26143a441958926177442b8745047a19ca0c9c193032a20a24bac67f069a25d20dbc1b7004d102e1ab840a93cb23bc1ff499589a21cbc4ca90f893c312f4225444f86a6113a290c5211e3d277e25d90c685a31fcc16849dd9cca05546bb476d8a421db24edc3eb228d17961ac85e50a7a1d3a4ecc3b10339275e83383c31e1123ee111837311f505d607f81748a571ddc370852b10e127563708871024e14aa4e9c777250121c6370887093a3049c1c0453594aa102466641a98a6a06a24e7ca831a9e3abc5e549cb932619724cec0b7174116f65e6928515090ade1ab869f1c220a642ef85d925ee12844ce413386aa058c1ba8299243e4f341629307260a0adc250813284bb0d54399876f0d3e384492e85dd04b9089611486d0826f0a641ba8163026e08941aa93070b79265e1988323058d04ce4cb81328b7b1a7c98293cd0942054c2de42db9a2a1b04659423386ca3edc1a3924705b608cc6e849c386ca0d7c66949bf86ca0d8c57949bb86be0d8c56749b1821a35024d7ca81250a2f2248cc7cd1231268631080e92761265620d884a93130ec4348498783b2085a368c3732295077e3689284837b0dbc39781de836306c439341238d5a048c0de49858d1e067218dc423063525ae0b28c9e857b26c454141c3a3a2070a15bc2bd056d08f63b7823c91eb0d5447a467789be19da1dec77b077908163c0939e80cf081403343af8efa0eba221c36308852586004814e8c131dbc30446e58dba1b922a9c71b0aa506c62a481b084bb1dbc12e42d186860b42410c3531041257626a8e2e815b0d3c056495b8e2a34ca27fc76f09fd256606387c521f1252e1ac85e30e9d25261b08363157125161b08365147524761b083651861246646c87ef12c113fe34d84fe85970b2c2e191f883030fa40c041c3a30e070a485cbb302dd240e97a819c91ff1cdc9dc48c38b22067244dc0cd01921e6a412c1e1104921be3408af6907b1cc42608e4488831ccc22045ab8a2216aa412c6f705e5204e11291588083011402084488df710a437d415182a2252237dc6ef1115056e0ad844a8dcf)) (q (ReplayFast.packedGroup 6 0x76e04a8160817f076c34f80bf25f23a9c3dd80c1207107766828f61195502fe0ed869f06ae03a4148826f0ef6184c05f41db83b60a14875851702421aac0ee444790da1f3443590d3088e446c2624517829e1394566940708e611ac1b284b51182431c5eb44c5960e2c141808b0c84df196c329874883b70d5c398837909ca1e2443290eb052203040748ea720721eec97c931d0d521a5c198861f04fe076c117826f0e8a060a210d00508b2425a162c2990da2000416240c58d4610843a680c4895715bc39444218d461a4c38c8420836b06d43a644a98d5a1a6430f4123a79a048c303418382c6060a223ca0b1ec22862163c37902c647dc1c482c688431d34966441983b643721fdc5110a1a1c0a1e5c17502f50d0e25a8844826f04dc6de42db919623443f690c302f64d5c9c240d18ce60342152c46b029d047608e8160853711ac61241a58f9a06920bac05d02ea05b2131c00b0f3109760a680ad8dee15c4179400b815a002c60c42418a2e4f920ccc671054902b6056800b18cd02b6131800b015a0664120814f08e6097468084ab02420d541be91290d4a14949969313053a0f742dd83cf0d990976120814f08e63404120814f098e0974974846b14ca342c6878409098a35ca131c28d03330664056424189ca241c4808199048214c43c583fd0189090600481991202241c06384b504fa098c14d824114c50a6e23c8baa84fb29a45d880bb1a4109062048880826f1a8c1ee40bb88120902056c00b015a02ec5348137074e189a05dcd05017609864b084731a0102ee1b780bb029e098435d860105b50986264875511b211cc3e6911b176102ee1b78ed1028e0a2405d8375282618d4404809326b902ee05d8253874e25ea05dc4c9096a0c549c18bb10d862e72056c00b015a341405d8009029e23e4531836f096a211465886cf13464e0a05dca63099212d44228baf0436446c18a80bb0fc6101465890d319e63d840e4c3a7029d02b60058d05001602b400481c9029d081e2358a648393045c1aa812109561a94894932d262616ec194829d0826255208bc46b19f102b60058a63015a03545d4811701320a22056cba906de132488d85b10159045e264897b062902b610d83151cc202b205dc36f0532504c3008e15018e1aec0e4875511b60982007c30118ad002e0078bf7001e28bc007800b017625842398c2c817702ec5c086311861003e08b800f1485045e005800f19160284129400f822e003c0058a8308e611e40a7853114f5045e08b800f0016081c1b0896108e6258426382bd0795081e4b083fb08e611ac6a74117801e002c08b8207096a432423c8bc2840f081c08bc3450f7a20d43e689cf096a0d141b085310d562194090814f098e222408b80d508e211341e98d2c840f14c409bc473029d045e8648bea801f002c0078117026725842398a82822f2a141b08971022e0c6454381990bd9045e1a3837f106a1f3425a90bd285102862398960801f002c007896101420d8425984c7068e22241188355022d02862398d6c801f0d841a2800b001e12cc0508037098e11cc44490c90aa22fc40cc8bea81430d8400788fd0cea12cc1a2837f106a1f3409980a1026e246c05d923317b104de05d8d831d5e2fc2050c121074e0282099c4b311520c6420283a71779003e1b0834506fe20d43e6800f006e11cc88d8bee801f0d841a2837f106a1f34007813301770664146400f86c20d141bf88391062132425a84e7080a0e9c8648bbe801702ec517800f001602ec09b8961098e0d141038a4912d206545274207801e002c05d813712c206ec2358a44826f4cf434f813704ba0d144b084c7040e25a4543420792c2296c2358a8d05fe04842a68a148177002c4b0800f01762fdc263933d026e097420c84b5182a16b460a8c0f0536313205dc961098e0d842d68961017632240dd846b190502ee4b0933d026e09746b58345096a497c3de90cb0a69002e0078207001628bc521869f06ae0d841a2945706fe043441982c9058e434c14e8855150e1dbc0628e2b1c221b7c2db85470339002e103800f00162fdc204827d096a0d1492f80ba84fb1a7c13e40bb896a2e3c863824112de3052005c36101760d0c25a85ad218e131c5cd800b029d09f63b780c52256384205dc69f06ae0d842d69457098e04340a782c9058e3b440a383290175081e007820704fa28d4514877b077a21940a7846b146109f6103800f14862a041a2827d0c121dec1de8865029e0d84456429b8d9e4e0a103c00f040e0a6c5fe8b7f0c62108214dc29b029e111c5c4911b0f9a21b426384b50832139a223c69f04fa18243bd939f281a305426383cb868a257a14dc4b5077a002c4918b89182a431a103c00f040e094e25a90c91725081e1b084b528ae43240868207029e11c45e4869f0ef64e7c5da42078af60a6c194869f0592051c05dc161008618d2007c00f079602ec4b08a43098e10241038bff09660d1c2238f7d04a6139c600835d06be170c4368bf50f9a1b8c0a28b1505e20bcc1908331285202bc10182548177003c1e584a91436293451480bb21da511a254c00f079612a45ff886316fd12a620486b906c21ef441990d310aa12a42598f7d2416053c4808b9a89531ae43de88350f9a446c5cc43cb8c4a156447c85cf0bb60f2c25445db8966258426386250812) (q (ReplayFast.packedGroup 6 0x8a4082813d24920df40e08c0d01d2002c07280df08a20304307932b0c4a10c40a1827d029e24f41d389a50dd60a4c8c68585051207b414e847d054a3cbc7a98f4f1e8e40bc7a442a594da2e7c17c8cee853b030485e8f2f1ea63d3c7a394271e910a4e25a8021018211347c98005052642f423e8cef180a25dc69742939e5e0ad47aa427d896a131c273847310da42f43e6890a8287008405d8229020a0fc409ec60f06fa0704606924909c6504c483831d25ae05648c783b527a504162728021017608a414689a11c862e442eb875f1d4e03040828143027a40e4013827d277a1e2c3eb8397089a0ea40e5427d86fa1ccc0b1876f04fa1b6436f835b089a0e6c429427d84fa1c2c966427d8e161382129d3bd244a4b3a114c253045202ec0b1814f09ba051c8e0856d076643ac1d3827d00160a4c14e840512f618c45da429d896a1aec26484e728364e0c436836f1316233460f86e924ca3402149c0bb0452053c0b184dd028e47042b683b304fa43ac00583a704a609fc3748a8314c60c6423e8a7684ff295417c8a6284a72f3c0b180bb0452053c26e8147238215b41d9827d113a094a13ec4230de220f2114c0bb004208a413e8a1d080a2e4c5da8ba905f208ec5d0427d869e09f413f911b0c621f8c40b90d30e5e07740a283750ebe504c60c80c706de086c18b882884ff02ec0108a4314c60be452a814506ea046c31a811f02c211c404a8a6c84fb12d4129ca871a0a43248638c310ebe270a11dc1452826046c06f80e508a21402114c229179e12d40108b930696497c5d44229898e0c5425a8a63254e2a1a112ca6b037b0be452f40e38812167206ac47308e229d205dc1bd0452035400580e3044a299411d890717563434063911b01761fac68588d3181a43f4687423b81c6501c112c1bd044a131c480814e844b08a40718bab037a08a40718a65110e492468540e381aa08a407182251786002c25a90c9060e30da112c00b060e2a3a071c1bd120203540058341045206f40a784c701c6287c5c184b506c222249248bd481c7131c53d84b5110e43249248c3481ab089411480d508e6353a06ac0d504522eac875814f098e06f411480d514ca39cc4438d0a81ab43ac114814f098e08ec06a80e3096a431c1af84730ebe335a11dc229037a1a247398a7b04762e8c2e38bd4847712d4863888706be3352114c1bd054a241c063822904fe182c23c89011a46303413e4229854a06f448380c7068a08a4005890127d2182c3e6883508f208ec3de8c4f171602ec6068c48847728dca238307144506f611d84b5037a094c149829d09920ae45d58315080a0e9c67842b98c622f0a14ec29d1a210a4e129800b069606f411d8a31143e2a4c532836f288e086c17c872f106a203452b829306ea0e9c960929484a743ac0dec1bd047633e20dec4b504760d140a784c704a6002c0de829d06ca18c417c8b8317461ef40a283751066515ca3088a721a6043420280df28aa05845db86bb0f42006214ecbd9219230ea0dec25300160d1411d8a31128a287c5499447043606f43978833105205141ba9413102e1da2129c23b0042094c14e8631172a0be43af8ba2853b12d45ec90c706be1d7c66d42538476008452282f90ebe295a11dc4b104763414264829d27d21f34436846b09ce11dc0a78253074e298214ec2a504ff43ac005423b8452002c08a891d28ad08a62358225a1d6053a0deca9314ae06f43ba420386561702010c2a70042098a100c3850a1d06d615e84e6823b232c46887ed218605ec3f6872d02fa064c0ba40e381c608ec08e41b393061c9a0c3c3530f9a23349a3816c822f045c67d418388860dfa091c6e9126104765ef80e388d611cc5eb40dd9136088206ac4e5029e11cc46040c5816e2ac205fc5630b45021e14c85e100a60462041d2ef0b4d014e0b38224804313940c58053004203a40418e7306f20c740ac82c9132e0a446bd8203042209fc44a872681071a4c06240538042014c27280e925b1014e010805306ae021c06a80bf063a056406e8083259a187430b8389058e0b2414e81b481070c740ac835725ae4ef4071808325f210641c44083828604f41bc81630f761eac114808281c70d5c271837926e60cbc16340dd8d1a0a42029c02100a613941428e7680a7008405f831d02b203542728053010e4ef41bc920701ba0cc419193b7260215b409140dd84fe184414840bf81ba038c08c935c810f0a640a285e1063a4d7406e811880a7138c3238e2a80431d7c05f84e50182021c75390eb0bae40e40ae87bb25f206cc029811d0d261a94010859f25e504760438ea7018240e43dd92f90bae057402981b310fa43ac07483790a2e13141cb88b904fd03560a3811d030d021e05f82011d4e175c0ae80d5010e1cac392899705720a42043c0bf1d4e057406a81430bae43ac27282011f12130c3518693010e060c1f2819d057e162c7b642bf8ada1ca206ac4e501aa1e1a15cc37926ba0584903864304fd08060608ea721d6175c81c815d0f76080416489570a2d080687585d701d20de428b84a9040221f45594201a1d6145c34c86ad029e131c7538143017e13943c2837902c6000415f82b910a60ea49068f6d0402217c22343fb87f61c9a010c217004212aa298ccd91ec23612262d0eb0952145a0c3ced1030d111e25a844709cd) (ReplayFast.packedGroup 6 0x2c05089a309ce21ac86981350266077208bc00b09ca298c43d819a821f043c1f1817f0662131c05d800b01420d9c1418d6a821f045c0878199001602ec17c82830336038c666419b85f229520ccc261021e045c25a800b01760cc400482830336130434e81b303f206640db41b3857e2b5a0cdc33108d632b40e782c706d61b3c2049382822f12d4005810f01760d640dd8283022e07042608f710d3a06bc2ee84a11e7a06cc201819a8383002c05d8283066211ac6a68365066211ac26485ad14f5045e05d8359022e13047b8869d035e17742508f3d0e4e158c42b41bb866211cc05d810f001609841418365096a132415e9460821f0cc40dd846b08e6070425a800b017611dc141838303f2066408784c10d3a06de2eb844a821f131c05081b7021e34446c0835f0fed07060dd800b0ebe0e0a0ddc41910b205fa099c75f01aa2b5a089c1e10d3a0fdc7b8410f814211ac66d40d5863a066a031c0a119a5002e19880d500c61e640058c1905f2301c238823b18450356198829b00c7035403182530176258408784b3108a101406a8063021e12cc4228799001602ec4b0846b19fe33e42388cef047632ac17d82871679043e05d896104a6018c1b784c90e5e1e640058133068225a41878307106620d441c87a721a61f343ab875508e217ec2fc86c7096a26e422c845528ae132c94681930226043c05880ef01e62074415879510a2226444688430f2e13e47e6825b039a20342c182ad055614e2099c0bb12c2018c1a18cff022e11cc68181bb1a01035605d806306de13243cc800b01aa04cc53182f9233e1d5452a86bb028a0bcc1438dca82671e64005834d00c6132453189691501035603180bb12c212d423984c90f32002c0998207043e03540dd82252826051408d844701ca037c2738451038200640b040d5817625840318799001611cc1038a9f0bc61a541ac84c10e9e1a9c42e83a901a9111e1a0836f1eed087e53581bb14d1081e25a80bb12c2211c0e7820708d62a42103c77b0bc649742e8868f0c0a21742c3865d0802066a0e7c0bb040e2582099c0630176258423984c90f32002c5318a8515060d044b482f914b6504c07280df08d62a3434e811b08a24d7431780450899018e3cc800b088e0d3425987390e5a0284099803704a6131c20c836102fe1ef44dc8889106620d43d3852711fa1f3433d868313c6515c6fb8113021e0ab405880f301de20a410f85d311221e344cc881f039e123c22b806288ef02846b744478f32002c05084b501762584263841906c211cc223817f0fee35c46b781bb1ad5111e050898488330284682440586de11cc3968df116da154441a86c70d9611544a0928d0bf20e1646687cd06a637dc7238dd107160e121f1c0a11ae10e6e68088931ad90e16058852d10a10e0e0508af2861f0d043de426388b60f8c425423d82ce03aa0dbc0a108d62a4a0bfca870143028405d828302fd0286050817f061e00820dac2811565014e1aa8053010e0a647c785e1036d028605d817f014206d4524826310b221cc56341b5817606d44b084c702fe098c11e80a109ca21cc9598a010b8e2afa11ec961098e02840da84b504c605fc2728363047a0d1c970888925324acc51e423d90b229320dac26302fe028405d823d036a21cc56141b5814204cc0a788590369098e0508263158205fc43980ba84c705cc3cc41b588e6292a0bfc26301431e6405092490f3206d405d887302fe0e0ca088c2a870705fc05d887312c2131c1b38a2f06c223f4159945682ff02ec05081951ad202ec4b084c7068202840ca8873096a05fc1b08c2e836b02ec4b08383096a131c67f81b514c50e0e05d80a1032a340a1b3c4b3036b10244c084e682ff222454241178266045a050c17f01760d9c68083410266053c25a80a109820e0c0da88750f4e1ef41828c2d05022d720bfc7990266053c0508385181a05fa1c2c133029e0d9c25a8625036a21b43e693e91a9d0d9e23983308267002405d40a1814202ec004814f08e60984099885910e62bba050c261014202ec004814f08e608c40998367185904ce09980ba86cf131c1a684b30e5a0d846f88889106620d441c852725763df43e686830cf6515c0b781930226043c15680b101e603bc406821f0ba6224440f89990f1a212c0e784570f2d098613080ba814302ec0508d6c836b131c23981b48663258405d432f8aca0bca191c7692825086e250872883bf086c0ef431d88122bb218bc6e10e510c561908f168473170c11c42c79a1611ac68942bfa6c632aa15cc98b18420d9c65b42a5853245e2151c36906c632ca14ec2f9166d061e25d818683b7163c0ed429382ca23ea0fcc16303f109f61318bfa84a708c405d419982120662114c4950a3d076e32087d4835312dc48d4039807206a206ec7ed06e24b2c06e882883870e9c01b417f88d611cc6be41498b6617fc40e88a4817702ec3cc411b827e046a0a1c1c30f8904f6024844a826b1fb4869892b27950496092816523b104160a483730f42009a05dc229020a303492480bb00420d6c09e814302fe24f41d381db08fa04d20edd3d51505070627288f1150905fe924837d038205fc07280df08a2094c0ed862f23d2046c15183a90dfd094e924837d038203a407280df08a2303439981630de64b5c129918f002e4d7a0a1c0210176))))) (q (q (q (ReplayFast.packedGroup 6 0x399437493fd074e037c07283f102a63e2c04982bf0cbe488c1064329801a0c6608781b705f211aa16cc0b706f10b2e1fb844b0c16102215ec3b30135078e6fa8f43073d076e0f183a703b5078e875890103120b2c245893f12461dec22b84030c160d3a0edc189057a12140ed84570b76078a0edd0eb12020624165847903b60ef417c840283b7062425c90eb12020b2c23c834508fe25141a7860b080650544a181db021a05b43e68afc83b74bec768814702c20b244cb81db008618d4194831f1319076e11f872703b61c92165c479068a11fc18c8945028e137454085f712d2121c1bf8833106a434c40b87cd0ea605bc0b686bb015e04348e089dd02c2115c242811505b2100c1c1828f041e1534165869f069d09ee1a2827a8987135411242cb86aa4aec2938675059502fe2a080be830b00140c290ef1de9120e1bb876c86bf0c7c99b41cf897e179209dd025279e0e7a09bd0ab214218b484940219502073c0108c8919fe04dc6ab8483027633340c484c515d904ee0e78a81026e355c2418cff0986073c0108c8905fe2d6c1af88671ad212ec1a29299099e04c43f792dd0f9a233408692851bee2f2405781ad0a9a04ec956448399fe359c2638d6b039e0084644834506020c2c6668b5b03120ddc576840b06c635a425d90c70016120a263c34506ca474c46f87a706164eb43de8b5b0907131c5e441379502073c67f81371ace120c6b584c3004232241a2830109a233342be814d053230ac7ce830b16b5120e6b38021191233fc9cb8301199904de0e78a810042322497d84831ad61ddc09b4483839e00846448483199a0bfc5ad835f10ce35a425d90c7179206245768893098f0a046154021854e33fc64481cf1502132c6ab84e103122bb41838d67060a2d6c0108d4d27d21f8c3f6930f1856131c14084c88043138c0108c2a89c7073c263877d0a3a1322270c2f91999132e26583071acd132e17c8483199913265e48345039e02dc0608189060a2bb45ad81cf0efa12fc0e88d6b03a61fbc3e693e902d6353415982af19ce1a741088f3e83a707641b993cb03a64b2a263c1cf03a235ac1b28d690976431c5e4830505022d6a262c345039e07446b5837110ce35a4100c20106fd120e0e781d11ad6062457684c51912219c6b4848319fd13160a681cf09a61ba48e08d4d0cbe062457681d11ad64fa43f187ed259633fc0e7818915da0c145ad81d91856033c54044c383122bb221dc4bf087504de09b8870896b4bec43886e10e521c9429e83dc8797133c1e54483840251320a9c1531b0e009a100c2991066080441a41d3818e049c93a82ed0642074c45e423d8efe120a0ccc0871f1d058e0b1823c8227066408942c3866a0004161403580b607c401a41bb821e12dc25a81ba896f003423b427b86c209ea25ac307036d12ce14c92ea896312ec4ba44ab86aa4dc2239c7b312fe14620d2c1a52709084e38b826c835708d4109406d887206ac8b184728013002403644a980124daa136c00904d912160048a5888ff0024519447d8012358a23cc00914cd11de0048a7e88e7002423f440f8012103a238c009090911ae0048cca88af002454544558012352a225c0091a11111e0048c32883300246bc440980123472202c009172d100e0048a4687ef002463543e38012328a1c1c00914410de60048bc686d700245d6436780122f4a1a7c00915310d360048c1c8687002468f43318012359218ec0091b250c660048a9a861f002462342c780122fa215fc0091a510af60048a7085570d3c484429b8366437a149c37109a2141c46c87ef215a05ec35d89d084cf1c9c3c142618bde25ca12dc0a5281d036e3bc89c68037006c1f380da84a714ec3df4225897e1df427a421f8e6a1cdc0ce42078b3e164c2cc828f03f31ddc0fc8206811312fc044420786f619aa0fcc89524d9078e0048a6714b20be452341e1894236420eec0091851073e0048d5e839b002457541c18d3a418458541bb801235820dbc009190d06ce47f898883330664562867d1595066633f886e82ff1c5438b870f214504ce0998b690cfe2c82099c67d0d022c9a08bd29f0339044e3578b00821f002467e40e38dba222a05dc36523a502861b288b681131df40f1400d80120032031c3b9011100861a0800b899e15f2004c00b01760084141806301420d94198834527c6018c050811301c602ec010800b044600243cc8379021e3332089c0a1068a018c1b2833127c602ec010800b044600243cc8379021e2952050ca63096a02ec010800b044600243cc8379021e0cc426380a11346139c43590d303b9018e20c806306be0d1425a8331098e02840bf88891ad5018e05d80210016088c004879906f2018c087c35511f21e940a2860104ce4dea06ac7310526014a05dc0d501760a0c00540d5822603541298331021e045c63683190aa1045e08781b301aa038c633411381aa043c0d981330662131c25a811701aa247c273886b21a6044c7b08198836703545214133994a038c6384113866202ec00581130ebe04ca089c35900160dcc869822301aa42b4949885927b21aec0898c6e822f043c06a8117148a31a40718c908333314c51e80e318b904ce06a8ac2822f11ac198410f8142323c06ac0bb0016043c08b8283096a002c09982f910b2038c666875f01a904ce25a8331098e) (ReplayFast.packedGroup 6 0xf261e48032887711d4019440b88da00ca1e6c3cd00650f1e1e3803287ab15d401943cb86c64b721ddc541095504be2b1812e871f017c23542538c72094a15ccc1505710d8623087fe85870c9c161435d887612da1a4c40b096d0cae43384b6823b12ec08e417586a605d211bc341046d0c5e25d844e846712ec11942f7877600ca0dec2f705960e3c196873310e20fcc204831709fe06f46338d030c1633e20dec31709fe49ec0de8020862f0b2c3bb8dbc837b19d4165838f065a1ccc370887107e610243bb852b06ba074417b84db02ba0c5c24e82070a7a12bc2778033073a4aec99981bd14990bde25b8777096903ae2df818101d50b3636d897e857f02dc5c042ad9ffe11648434297898a2f3a08acb3f022a2c6a12cccbb1ed1083610683e10065088601985a90419055625f84b6826b01a41f58409076d048e09193fc825f0f5412c40dd81ba360c3428ca681bb19f433f8c96815702ac1a4403399de037469882bf03120554696803306c204d41a2837f106a2b74097814f04420a5c0d48d24852f04d4697422185ee0afa097c135068a00cc09784cf001623cc0688a7682ab04d40198221057d04d615f803306c20d141bf88330fda29b41568296806700cc611412f825e32e406e82bf1a622644010412f825e0c04696412f859a008415f927b0fb1014e1bf88330e5a064c25d8307106a1f343f683cb18e900ce01982bf059a2284697403389760afc166893900a60d8c019920b0041014e06e8053057e0624572405380660afc49c813515be280c029886315c5014e45082be8067055406e82bf00662f0449c805311422efa029c12f177500ce0aa8add057e0b341bd897912720554195814f00a650ec41987ed253232e40e88d2d093e00cc697449f860e31ea029c363068a001c98c86ed000e4a640298cb886570afca1d8835093e141c195449f857e274c6968835119a0cac6fd8d2486570dec4bc8d2e85ef141c69742cd81ba34c2097c12f155d04d675387d71c850376536813501ba0d9425d90c7176904d609a8d2e81bb04d4697834705ee0374166802109a215f41418c2285ef0bdc09a8a7701ba2a0415f860b060e29bc31d8d2c85ef0bdc65c80dd15020a1c17f8a0e85ef29041aa813514ee0d1c1b284b2826b037469582f7057d03761b2872f057e0554536834506fe27041958add106620d426893610fda434c09a88cd0eae1d5486d817b218e0a5ca14816d0bea17cc06680c91a5e02cc07f80dd1ba21e7c33185c90a15072e96a83b103951276392849f0e510e0626883710fda434c9e587552526049c35d8381029d0e2698c805286571f343b242cd95ba05560c482be826b0afc86987ed090e12ec25c8d2f1a4a0ab46988135248a34b435d86c10d86053c65c84d308460e0487c815515b90ab625d8d2f090e0afc156818915b90ab615f8ecd1142308a14bc8350f9a12fc39c942907120d6414b8d310ee6245448882ad15b90a5e41a87cd28520e248eb8021016202cc942834502da270441990d3026a34b48e9814f00ba051c56e405d8e5e434c3f6834525964f2c856925926c20c0402e80ff0d7a17cc166879b052e037209ac18906ca0d14433877d026a14743b08c7327d2349209ac365068a1df425f832b16161a748308423029e0dfc419813515b90cae1b2834507120dfc3f2832a8937124c24d448b89a61ac21a7c26f14f503160628a04845708ac284832884df02dc5e1422b8456177c2ec84a10ef64fea115c48b0ef608ac92e84e70afe125494f819d0b0e086a115c77b04560d3c137869b043509be245877b04561974137939f1b1e5194391434f89161dec115865d069e12fc0c583f128250d3e245877b129a448a195c34f02dd0c8618f832104120574176422b8ef6139c245858f0cb2161c2cd819d051208ac19584bf0b82127427a44e78d1e1b94249874684570a241b9822b0b8212543a391230e360c84818448b8c861dec3958feb0d3618121c4c48b17690ab66978c23057e12fc1a2857d0016121c268814f219234c45da877302060d640f991230e9632e42ee838905f231ca110c1891a5e1ddc1a283611be220cc5368add0fda033c005817913aa00da097c673176900463398010806708c456e814f002312ec2678363068e1cb463a837f197a149c95d8833106a17143f681930f9a05ec6fb812f0256027c01980110f721e6c3ca800b044220ac406882d0cca0ab440544e58742418c1cf44e386f6492a15dc51510b905c61a282bb1ba219d42e1854d231604340b888f489c31dfc27d44c9991626ac1b18d4f27d21f3441a8ce4854332242648d950d0a35f2130c14d0dde0a848e08260836f043c1a081b689bb0c3c26e82c686530ca423b44dd868202dc11b42cb828e062a006c00d0595131e6cb8d8919d104ce09984c716f5132e2888554899319fc3408d7e898f1ce40998b670d0a2c92262c0b7150d122e05b8a6c890b072c027447f8f0238ea23cc04f121911ae2ad924288af02dc5d4404f926e013c96a4409897a391209bc137139218a4315909e88071624461436f877a0d341b78342877b0d941b0830e863b1cbc396831c870709f49f48446869f12e4692431999160be4667415382a612e422a41db890e431a0a9c34502da06dc08a8454828f051c0c481ba828f06240ed800d063206240a390eb06ea)) (q (ReplayFast.packedGroup 6 0x1f603e8a8101d2290c06f8a0511ee11dc19581bd150a29f433984cf0262287406883cb145e043499681f881d303a41838a6281d3298c541847701d22a1c0e8819a81d303a45428a830456037c50284d114c62a041a08969145e0c1417c8a1114aa0a040508a1c81d32a0c0748a8714c6037c50283710bf903a623b81d104fd01f60748a0500fa11dc08785051509043e0748a0508ee24e45178a6306022a0c0de814f0e5a159c50e810f018e20fa087c36d05a24ac2074c37d131e11da072c363056d037e0c4847680fb1054172400d83620832004c4ff03760034004822b01d2043a006c4b7036e11dc004822b063a1d7c16c847d06de05141ba84bb1bee1f8c3e68817106a0034a26834d06d60c8c0ef400d9bee1f9c40a84bb06de0f8c18782c70552077a004c75f004200343458477001212a403e84c101be043c25b8577036e053c1b7837f106a0394266896903b9039626e83e281bf06bc1ac874f0bba215c0f084a1276900361ba800d004211dc0a284b709fe1d7ca0980df01ca031c0a3814f04fa05a40b0810d021e07746cc845482d301dc07c84070132006414f816884fb0dbc0db87c70f921f2c86987cd106e0e0c1bf9343068503de266836501ed003619481bb10f612dc23b822b05aa12e400683f704fa4324074840485ab10642258447097643240748366801b0b5443d836f096e06dc9f487cd106a0dfc23b822b00190b5627f8328839b073402a8fba839f423c17b9078811b101c0104055811a01542a0853f0a7a165c0f6821504160b54783907d209e40a401784650fea20ec3e8907f07e20fbc3eb81cf20f50b5629e85410a7e0fc41f780331daa103477e41cf8ab60e3c88a8f82811b085429f80550b2e0cc202ac55309e6015202cd16b16c501560e785530a7a14ec295851f0a8214fc2c885970b2a148c0f6800500aa016410a84990a6a11943fd91a90bda41a40468f0a80b308542cb853d0a7e147c29a8541000a148c0f682d50b2a164429d81cf0aa6015429589bd0592082c1bc8eff02b2016429c4379886a29ea16ac2310a46165c29e853f0a82147c0e78553000a143449b94430aaa2d8c26f83ff0eb622e440c8379209241b477f855d05aa0f121bcc8b9103200f4019847b1e1e3bd41bc8ede8aab165c477447b89be0ffc40c875b1e2101562aa82310a5607b402a8559029e051c23d8d4f1a022bbc6b68187100111ee2278ae71aa233e4183847b1905156621d85478816353a02ac00509be24dca21844d02b2057c24c81a711723db447787f500aa4f841ff883b0eb6151c46b89b68aab1564010800503da03042908555046a50d413745559ea217342aa455989be24dca2188ef07fe188414645538b2a06ea0e7c1cf0a3e150429f853b0a7a16442ca87890f061ce427981ed000a41a44ad908a839f154c27985950b221e0c29f85530a82147c002853d0b2a07b439c81cf018215442aacf5512b63d222a9c5910b2a1e222a8c2350a4114d629a906a8a8f415c7fa90590e120b5c4074539805e42a4232440d9e463c947838ef1071e00f4206405980b601647fa453580663c3a295c7731ee5147e28f8591004114862488ba88a3f165c2a0853d0b2a101c531852114f62a0c976851e8a43113c541451f860e290a1aec6ab06b914766e5827312b9146625c8cf88a2f13cc10645158efa2c2a288cdf7285212e461c450f8a8a18f42f4450982ce009a280c3f907a2085a24cc005103600f477f438d871a1f3a248c05d17950ef61de917306610ef625e82ca86630cc483783c91e0d0cc617b80331e250c7e18f8f8e839b19042d441558926053424884b708d21ba425e81e304ba055414c849509de07341068553066208847ce918b05190cc60a682990c8608eca1f88e1063e0844041423ba44618320e6c4b709e2055425e814d0926124423486e90532057c980831f287e126424b884101261ed44478f411c75054e374899e81d3073425b847d09fe504c07483bd028e053c1a2814506fe20d419887cd16da054c35d823b05e507360e684ff03ba11dc1418008839b073423e84ff08ee224c19844ff83761b8c0c588ed261508ee0a3823b1171045e28c811689f7134c3f68959259513e676183cd1e9d139e78d83c11e0d136e7a483c11e9d131e96a8c7913c11316290860310c112ce26a901f23390f0e33786f8815712f421180ab09590e3626384b30d8233aa1bcc43505ba157436a92df1175052621b83c322220e3209ac045074201c42868134816310d488c9111078501761bc80b1106a233402e8bcf068a0c041838ba1172606241bb939715620d240a78363179a43d402940b186f206241a2942d15610176132883300ba434c05d8bc506f2051c1c08ab080bb09945e18a1d06f212e41a2894f106620d486987cd017650a40b68bc5016602c4269805d03122ac202ed0d3017613442be90ad24b201744ca86bf029112d6680832b18cd12ce36284c68957429c84b862b2165127e973895c88eb101c23a438986e60e2223dc2c9021a069223ac3d50c6d0c4e042831280170d14005447182ce059400c446d86b2215c8e3446b808a139205cc4bd0171103e17b907087730ee4207438d87720e321e1c3b908e100ce1e1803288c315e401943c1878200ca040c081006501fe03f8032889f11ec0194407880e00ca1dfc3bf0065) (q (ReplayFast.packedGroup 6 0x228400442c7931e0022102c20500110b161928008857b241400442b78a0e0022154c7d900110a8620b8008853f18ec004427f9272002213ec4e9001109a649d800884c31fe400441d183a2002212ec93700110956282800884774b5400442399c7600220f9c1f3001108ce8bb80088453134c004422189aa0022104c4bd001108063bf800883f31de400441e789ae00220f1c7730011077e3c080088313062400441dd882a00220e7c77d001107363bb8008837713d400441b789e600220d8c4f1001106be2778008833713b4004418b89d600220b8c4bf00110556680844f19f104ce099800882a7138c00441518d8203da0a1c411001104ce279819e8247023403e403d807a200a06fd0d126990376240800881b724bc49a8dba80ab16a402a85a081a3169404bc0970a7a1c92056cf6d002643a2052c3b90f624a72004c18b00120ca2041c3a7008501ee39b833906760c9c3b582c4808f4e346fb4041a17a37da006c14d059601040068415218213bc02180070336011c14781e3033e082404981b105e5019e1ac91fd2246215c333897e808f0534165800d082a001c27790c1015a011c033829124ea0764821867701bd019e02382cb001a1054021800709de43040a680ad09b20e241ac831b224611a43778856808f0534165800d082a010c0cd90c10082011c0609039052224a40f1819e808f0b2c0068043082a001c860804107120a042f78047035e0f341e08f2520fa057c2354047801a0b2c02084152182010c0a6819b07d617bc00384ef1d4642948a3813313561c341828c8a80870b2c006841521820534056865f0dd2363c392853d04161692006c14d00f6011c05282cb09b2053402186e908d2129c2528315047e01ec7c581530ff2130c166865f002602b40208083001a476c11d400d8e4e0834033800c814b053402186e9062a01ec009801502320342006c727001a478448b4083829a0b2c03d80431f16054c3fc865f01060834105829081070534165804302a61fe403d80930521010e03d814d059602b402080830126057c0228043007e036c052812301ba03441aa8677111e050c26d90bd089e0d3a0a1c3c705ee3d2c7d1813b81de01f2091c77f05220d648e3846d12a21bea06ec08300f6024c09180a501b6010c02280130082051c26c814d04c203743c14123829a1bd433c8e431b9503762f780dd0c8a19442a7935b13b103762f7835b0c8a194414488250a9e067436485bf08c5029605280db80f6020c02282cb007e010c0af80930082051c26c814d138e13d424584bf02aa1aec37b80db0336169c29d80dd00ca190c4ae40dd8c260a0c71d80c70bde073c06e8f630aa2411a06ec1130302454422780dd1b09036e06d81e703ba184c4478e3a81b717bc0e680b50265020e03d82cb09b2053404184f51f1606da041c07b029a029404140a981520f241e6908481533c641e38f0e814b05340dd40839f16083203dc3b30596054424d8041029a029414c80830152197c37492c1062a034409d815f0a2e1c7c03d40a9a72e0b2c24d814d03361e0c054835702be0342041c0a501060b2c0a8842b004e126c21484930ff205c4054815f06420342054c2990596126c020814d0a2e117418a813a8107029412e829902a201040a6809b024605846fa820d0106117418a40a58596054424d804101b61df43bf80a501360e7c11040a5829a0b2c0a8849b01b61dfc2498041094a128c26c81250856009c21481610286029405481df06b2210410782f304aa1bdc42b41df81ce0a320a1c2cb09361dfc3b9877d0946010426c814d07fe117493a82f3062a050c2b582e111d1036e0a884930082129425184d9024a053406d865f1082058206dc1510596126c0a680db0377195c0cd40db808217bc0a8839f041a026c06d845d02fe24ca06dc2cb041a01042f7814d0376036c37a8679011a05fc832800503c20ac464541bb8082051c0a6845d0bde49d40bf8aef185a0e6c6b74151876606ec0a8816582ce059401341bb859613640a684690dd20ecc020814709ea0e7c0aa81b702be026c0dd81de83c342141e0906a83bf136427a839f097e17bc0e68113135626f41b181dd095e0a1c863849083bb17bc0e689bd011a3f7c83782132111073685283c7212906ee16584d909ea01041cf81b7076648da0dbc3bd0419054616584d9029a11a437483b3008213c40039147073e0f9c013815102be145c32b816880830b2c08d83b3000e0104013816707ce1022020c2cb097a0534211811f008205820d8c3eb228e3f2c8214145828a14d20d7c13308c20a820cdc5a900aa066a0cfc4e7079a00cc839419b82d20cbc2d041818992044a0b8c1cd0c92060420141698b520154884414587920bdc782410fa3ce0832074c0e91d0e0f346da40e987920f1c6dc40df8452451a068d2b51f1e010c10782bc80fb298c06f8a0500fa13441a280e9148611dc0688a8506ae0cac541830114aa0c2c50881770ee229ec51784b912d209a40b68a81021a1dfc8eb8f8f224a28740cf823881a303a452180df140a01f40688a550466287492384bb05fe4f1c50887e302e1034603e834501be28141b180e90402290a03ec477150e01f406889911501034623b8a8700fa074454180e914860ddc1a48a8501be28143398a1d11620c2c508407d950e295403e83011505) (ReplayFast.packedGroup 6 0x3c1d3809b007e0034906943102be0f040478079036e3f8c1d3815f001e50c4006920d00d2026c01f808f00f20ef4007800d036e024a05ac375016a0c2c17f8cd6816b2cbc1808b66812710dc9069431016a2d5a03cc3c105ee0ef4061800500f23f62047c3a705ee01a4007809b007e0034906943102be0ef40ae85630036030c00280791f7e3f44046c2d303de2cb203cc2f7086e0abc03c8f470356414a03cc1ef16ad006e0db81dd01a216a2007c099001e006c0db82150e52001c03c401b8036057c04c80930646023203cc1af011e024c03c83eb0a12451a046c00d011a333c08f8d0080f306bc0ae815f04520fac4b5401b811e024c7688027001e06dc0af8099064600340ae8189003601e4046c15f077a0034046844f198d02360af83bd089e0c0467c40798b860ef45778d4f054612e40ee8d01035e06dc11485271ada0ec40338047818240e4146401b80fa100419183bd00ee0dac00d8aef1a02353c1518d6d09720774010920b0a42011c0d69350803703140aa400f82be02640498323077a0034061807900fa006c0078155011a03162278301198d02360aa80771a9e12e4107808d01f642fca14408d815e4ab485e400f877a055400783188037057c04c809306460ef403e8079001a02340aa82f7078e006c0628318823f0be464540c5889e031200dc3bd00360a1c0608f4b217a113c13740c5860e320a007c307001d01e603e811f037a08a411280c302be02640498323077a00340c480770042077c2cd865d050e0a1403c87290be20ae435d80c502b605046698d0505f2323a0adcac315ae0be4567414189a21d6446c88dd0f9a1fcc9658b6f01de144460c40c58182136c14b82bf2106031208fc1bd045208940c481411ae22bc4681811f287617c419d883282830264049815f0c4a048c03e81bd01860034047818900ee05040ad8ad726c2218c60c82811751056e0f6807713760d141bf8833106a20dc3e688cd0f9603e407d809f0166083c6e885c9000a08a425d88631c8e374410c81a70cea17143fa82c9103e2654561414180fa06246698af31a0a0be43398c8f179e011c76881ad06aa459c99f411f9ae22bc4681856124b1044e1148209084609f40af896700023a640ad40798186077c2cd89cb27a1006e00d8001073a01e42b18055021f195c19840798ac6455c00dc56300aa003400d85ab277e056432b8314803714f42a0856300aa513c16340018002012432b827c800300041de815f0419000600d854900f2006c2a4844508460124104822902c2052c0a0814d022600048b0805102ce02e425683ad07d2067434c810f0389044e00d84450a92012406181130d3221f41d886051205044e00d844502c2053402483af241a3b9413e81f906420624551826b0796044c183829c82270a4c5a3410f875e0a1c0e3401b8476097411483b3074e1144003801b06390126114804902be047c1d3800706f2043c106831d0766034e00d845080930e9c2118349047609f4104800d06f20d3c3c780e911fe072c02487831c8626d2061c1010736030c06983a706f2048c8c28d00820301f40618101074e0232080c1010ae6044c06185c3004250ec97886368203040412a80d302260e6c8c28d6f07ee50ea080c0d302260d8c1cd80c30b8607841d3808d230a04046b641e18a360e9c02a4113874e0e041d980d308060e6c06191710226057410683b100a9044e8b8818907720e6c061816106f20784089825515e5044e2f58113262614bc164438181a6100c1cd80c302be0e9c8b883808807082421183a720c1034e1cd80c30452150c2018209084609f41d987410bd63fbc2f3920106aa048406983331ded100e4a887ad02e206ea1e2c18915ad0ee60c48ad700fa030c010839b03120d149d288370f46170c57783a708e90e6e0c48229044a0e6c57881bd045208941cd8d71073608a411283e3106650ec681439b87720e6c2e183530976374438983c511950fde41983e3a1a649641e2c5f106750ee61cd81bd0b8634141b18100873706f40c48af303122b5c2e183650201030e03e839b0ca21934061872b06420574114867503760c542b68473037a12bc31f81890b860ee45788d710b7a0cec3f143b9837a4de414b8d8d08ad030e1148651037612bc1cd815d062a030c0af83b9077a0c840c485c3078a0b241f18c8d1586249463343e386420e6c0af80c307720ef40ae8651062a0f14164864d03120e9c0f081810d0219fc6a843cb879633b41838cb487970bf417c8d22878b150c89343bd88460d220f0c1e1078e103a1cdc39b07730e9c8b8865104f90ebe10b828513490e6e1068649074e0cc21c1cfa9079a3b3a1c0c20d06f3158c02a43759a1a2cfc6838303001a32b2004c5030011019e033800886df1474004436ba24a00221b3cf7300110d6e28a800886b3127c004434f88d600221a6c4c5001104d609a8008817302e40044349a38a00221a1c4b300110cee27d8008815702ac0044339898e002211ec23d0011072e0e58008865f0e04004432993c20022193c49b00110c962428008809f013c004432389ca0022190c4e100110c7623c800886371024004431589160022187c47f00110b963f8800885c3486400442d9875e0022103c20700110896112800885270a4c00440898112002216ac81100110b464bc80088597)))) (q (q (ReplayFast.packedGroup 6 0x2bbc6fd88d30f4e37c455c40a9831202a456b80b30152002403880c3047a340a061cd05016b12ec1a9872d099e1b041b884b120ee4a4c8a888d911ba1f341c587f302ea05ea059cd010153002411e834500e201f405980b501ee0d8c31280a8816b0d146b78071016635c4029c3630352014a059c18900e201f43128af3068a13341b2815112422c0405984bb289a2db41188527257620cc36586c70a5a434c426875681672c044ef8ab481530d141bf883321a61fb42678c7524fa04ac22d80a91ada4a4c6b840a9868a0dfc41a88cd0f9a1e9c419872d09764aec9198df71ba2064c247852d0166226c2d788990ba501c601c814e809f082409094368013077401c800903be013c03891a70e5101c602780391031013e0048039009e23bc321830e809f00240ef8039041a0b541048700801300e4004804f11721e3c056911f042d013e004803900e2053c0278287015210ec85e40a989b60f1c17b8f4a809f20640874009807202a400488b90552013c05a88190ac6169c04f83c905ee15040f78ee6816b22e40a7820d234e10ec6808d6f068a03dc367815d05e6333a027c039029e10ec5ae400980ca483c01c88b90f1e1c0477282210552062400480b516ba05fc467843d02c202e45b1876704820c7c02740a9807202a445c920f0f1e14cc1548655016b1f5c2658f8b074102a601c814f055202a47b6856300e6169c2658657084102a645c820d2862469c299865480e300e401fd3e1076e3db4286824d041a096c01f83428073044c1d380c31ed201c48b9803903f206241cf827f25ce1c341638763047100e61d3811301860e747b4917300e200e400685ab02fd01c605a83a70226030c038917303ba051c01c8f69040202a49798180816b02d408983a70f1e00e403891731ed237d4758917106ce045c08f90bd02720b1c1be8aab030104e676383cd1eb9047e8b88eb10f1e0d7c1634117874e0034089839d007216ac8b8917303ba051c32e83150be2049c57791971add0456007820c8227003c0ee83a7066206c40ee82d5001e195c10640c380720774000403983be0e9c14f81dd001e00e49e8859b1ed2083201cc00f074e077414f81df00720834046cf690e5500e613083a7001a48340ee83b1001e12540618147053e08a42c791730072190c16692fb061e056404694031f4a0a0c973408d8226186c0468cf882272cf4088cb1f05f22cb2045c9b701de03cc76940798c521d5a022c04500e227341d0835b0a1a044c17a406b87ca067202bc291117e0a3a027c2991172402c9bd40398c86166c03c81170511000e01c8003036e3c82001c033000500e600182f700663c2a001c03900063a6c73c853f0115000e088803900d6013c1f583f1022a034408f83b10636015c7588df522e6018402c8f5b1fc23ec484d8003033603b421c87070e422a3a08fc06b01a21e3c1f883ef11721c04056819701d6047a02bc06b01a21e3c1f883eb06363ac46fa91731eb63f8481b8fb12136401c07f818f00ae0ad44cd4115809e06dc83c404f8222013c1e49068809f044401c806b009e04e418d91730229013e0888039009e04e60568114823f40dc7d8909920ba426c7f0838f21ca0b9a027c3e507e60fd424a811100720ec4035804f022b0f24840404f844206ec29f90e922e641043648325009e0a6c3338b730cae2352088c03900d63c0c78a8dbf0a7e0e741d090410412004c7b682291c8a0a6c1f591df0cae06ea01cc06b079a3c0c6df83c71e1600e478e80d19ed208841f58cba80730f1c7858dbf0ae601ac01c800307da1f5c770878f1dda0fac03088b90e02065c21f80d71db500e63308711078e3c2c6df857300d61e3c77680d1086208247e4819700723b6c075c22107d610fa068c78f1dda1c441e38f0b1bea3b6c21c803903ba118401040c5863645ca05ac20905a9027e04f904900663bd204fc2f707923bca04dc55f00a9024e11081ba811f027c04d80930e82023c0c581b1036e03a41069171087a1944900409f836e030a04dc0930e8201a41db86510a35024e04781b7012614342a2820d00d2006c1db40938ca2023c0c581b7012608343c791711fe23f1c18e83b5002622e41db901f0a3607ac1ff8123039e06140c492e7050246145ae40938246024c00791a6812727340478727036e461400d815f029e11342a3408f831606dc2b1853b0c9201540e785e704a616e406189e4811b0c1417f8c5880bf017c7cc4079833a144c101400f801e006c032c04500d23fb2030c1af13b500a62d480970f85006e03c8069001e0e9c04d803f00520034906943102be05740c48453011a006c8088fe91e72064403080ff05a604e43ed87df0f22201c04f8f8700ca0ff412b90230ab6075a00dc18902be057400783bd074e0034a18920d00f20234229801b016a113c21c8b5d03fa07bc825904d0ac644f200dc3bd28624834034808d045206f4166808f03fa07bc82585630722006c82481230b1e190c0ce80eb0d91023e1579431011e2c8459f82c9065619d45b484bb0125023e034809b0052023c38282af031e01dc21c8433018a283408a8aa506220cac0888823104e2d148af889b2726450a062d20d0126073ca3740938886024c95d8b7c812736345af408f8e0a0abc5978b191652203c59d84330656514a046cfbd1f8a02347e7407980d2) (q (ReplayFast.packedGroup 6 0xbe0a18000805309a400a401b801e005404c801b005200c40a78459002a0f5c1e983d902be2d7400481890e560884112802f007641bc0218aa9015204c443b8b34808718b43159079248241ea01dc01507b20f4c014801b07ae057c193802f16ba1ca42b68095006214a413680231faa4d3c6e5913901ce0dba00dc029002a0f5c1e983d902be006c017d0731fc600ec0a4401b83da00bc13681f70036413a017c1ed03ee006c7ea40298062053c22c801500521c5c38283d9214e15b40ba8b910e2a480c8524029829e11bc00a83d7064e0f4c0af809906922d5a011c55705a6037c8d1401b911e0dba00ac029005e008c00a8031003641cc0ee807502be40fc7f180ff055e489c3ce87fb02fd006e014802f004600541f7801b01a6469c179872925a201c41e0907e805f008c00a8031005201a4004801b02be0c9c1a4814f234e407c394840b087611642558d7c8053008c00a801b1031008e00a800f223d005600a801f8662007c011908907923c6a011c3cd078e3c4a00fc0ad04fa45ca00ac0150062008c015819f000e018401480d10f1e22e4075801f005e0f347788f2501ae3b72017d0a5207e035c7f1402b9b8e0f34751402980c21c02011c015033e00c40148459029e08a48e083f922e23ac40018f69005211640cf870d1bea008a014cf27079a429a011c029079a3c947788edd004601b2014d0a5207e3d7c7f1823500d90056014801307d63e841f8802b005e3e2c7d3807d002a03b4a198f4c805f001c6e380c51e0d00ae01480131f4207741bc81af00860fac1148563002a00c41c38033005e371c38d81b302c250cc79382d702323b2c03e849d01122672014d0e9005200cc015822908a60fc476a81dd06f2158c0038031005e14f438d85a5238208fc4cf81ed008e082c77e40479e4e1c1402f855d054e1f740928edc805f00cc01581dd06f2001c6e383eb035e451c392402b87e23b540ee8379006222e477e83ef029e116479383930e3607b4097840c805307740188f0707e23e9c1f7907b005222e47b6814f209e4f8422c819104be3d3483f802b01da0e4c1a881ed05a604ac06c402983ba0fac1108e81000e0c6c1d981af0da6009c02380071d02451c78383790462058483f8705000e00c409280290e4a0a9c16082d703da0c348148823005e068a018c031200a050c02d90090062401471b8e3907820f347fe81351dc5016e0878031200a050c7718e371c7200cc7fe9173015a00d6104941e806300c47fe818f201200c47fe803507a63b8c004826901ba0fe40b88ff303fe016c80687e10a8a3cd43df80f3201e18ac052405ba012002407a4035806a0f1c8044031806200d60048035004100c601890090426057c7e040319dc600c41df83870802062c79a807d01e23e0c7f391b31fe63f0429b820d1f2a488c4248ff90f6e016c0f88062831f100411081bb162614fc1198ee300963cd40c5c0f300f900d63128123006a4034314900f00fa0f6477180f107fa3e0a01ac123080208840dd817104a617ac42d82510496488c1e883d91e6a3fcc7fc8ffd006a3b8a0c2cf111dbe0b7477a40598ac601620c0cfb30a9212b465d83a282ff0abc27b833703da31da06dc8a303da3b9406d87430f8105d600489c4811726dc0458f2901e23b220a0c10b0031036e06d81e5125a07c4731413984120a6a08fc22105c9045e59e81a5154d044e0048020821f003c40c40f58c5a008205fc009017e0832077c0730312055a04dc1e30135034e0a188b8819710fc6fa40c3937e0dfa059c79316c102a60048aa916f21e4c5a14071829e00241c683d500e10276110839f01a60e8204dc16901364b42038cccf0d9e35ba01cc2210959002e4be80ef01e23b2a004c09d0016077c004829f016602a42cc8413007208143948feb0cea15b40388de90c2a0fe42a481610c0a2174124865d1dca170c9529378813b02cc0058009082609fc493828880e3002400584130b320f840ae815f00ee077c394856d0d76081406e8495016602a4193818900e201f401c81d52272006404e80c30a964e4430983fd1e820a240658813031e02bc07a81fd03de3f4c7fb904b20423e5a07ac0f5021e2db458b80cf1559043e55280cf1621030e00581df0012104c2cc87290ada3fac06e80b30c0a217442d80e1051102ce00580090b320264209820d050a077c9e885491fd6062414f860506b20e92054c009001616640ef8413007202a404c93d1041a1ca46f4816104920a7c28040a980e201f4005822b0166340c05480b7179a2d7c061930f050630ba061c0a906c6002400585990456077c3f6883319ca0bfc6468cd12662086c7f582ba8167002c1158d0301520d8c004800b0456077c038807d01ba12bca1487e30f9a1fb441a930f256233940638239040a184c4c98bfe81530624005822b15e1002e0c48009082602a412a80b315e202cc0048413015209546b680c3016602a40f38009082607e4150825504fe01c403e800b08de30e2061c0710166002405481e703f20a8420982551a4611bc68740b3815202cc680800903ce07e4150807108de33e2059c07101660d1c02980710166133c00480a903ce07e4150827f00fa353c61692531d9a2f2c3f787cd270a4fa40868c8b06aa0a1c5ae82ff199e0a941a640b3801202a40f381f9054209fc0c48ae7078a) (ReplayFast.packedGroup 6 0xf3402c8f5e80cf0054093807d00c22e445e7818915e626fc0ed80e480c300241464049828601f4060903924fa4ac494c8127018e01241658e430c42021442d87c50756016c9198d5080b7114409e8348809301f46698067055500c601883e28077049c35d845927ee053a010c07d001200840178731007609540c48d0515ae016c68093611832012467c8069195601b40388c6706ae021c030407188de4fa448c814e80db01a4655804919f201f4017803b04aa3414004802103122b5c9b08c190ee20764633896d119101a6024803b005e062456b82551a0a016c9b1814f074e0552030c3570e62035414c819927860fe405f404980fa00bc01d818915ae095468280090042016c680936118320dc419780490fc6053c8e9936311ba32ac3f9927d024e01845d480c1055640e4033c10d052224a40b04061805e01f401d82551a0a0024010805b1a02062456b8049029e4d8c655817718ce4d8460c828106122cf202dc02f0076015e110822480770184655805b029e062456b84cf00fa015c59e840102860204327803b183101860308d0500b6053c0c4936315ad018602d814f03122b5c2678057167a100403e806106f630640a180810c9d0186017800905a20a4202dc14300ae2cf4017800d1956016c19582fb18cd016e00680751955015e0178057028e2b5c02f8d0509a2016a02fc22102e21cc400481e3058a0b2c081828d22d6019a02dc0090286015c0a38ad7001a32ac1b48221080201f401781710e6200844d6872f00b60cac16c8c6719f214641a5829527d21f8c3f387ed10521f2c40a817d02f60334064812702520ec40448ba90182115c0d0821d01f601fc3ca879f1056212c20d841f08d2142c1f583ef0bea37748a3405b8286015c0a38ad7001a32ac1b48d010d8642b446e87f302f6049c0184057829e062456b84cf029e00240a18401005e05c402b8d0500b634040e7832b18ce017c65593ab19f207041708b0b27b610940f5870280bf00bc0e7817100be1a1c92e80890bba163410d405f80fa00bc1958c670696073c1b8840102e2002422b86b3018e033c60c837303b2074c3f787cd27d205ac67c810d0b96143c585405b86e201f40178171001200848e9936126c6237460c8cab0fe606dc0e9405780fa00bc00482cb1832033c1b686b308ae07cc0ca8cab013600bc0c48ad700ae33e49d5846f0969015e01781e306ba319c17e8ce71a0100be030814300fa340c25d835300da017c017844d0cea391c46890c302de02bc1048449094622140388061001200844318ba9041a026400c80950146204a017c02f029e01b402f84310012008403e8d0310c62ea402d8d0106a612ec0c48ad7099e015c65582fd06d201ec633811d012e2cf202bc02f029e017c104808d03122b5c2678061072e0e5402b8d0503ce340c03e811b00d2028c042831309061094310831717ce3062051c00901ce0a3a046c14300c100be030805f00b600ba038c06d00c2017c02d807100020f6c1de407180e232ac036805f08620024010807d1a06218c5d4805b1a020d4c25d814f011a062456b82fd06d2133c633811d012f06b49d4408d80e232ac59e807b80b601d61818d0080e301b402f805b00ae34140f3800903120ddc49e8ad726e6053c2678069048e4fd42d1406d80be016c6808d03021a048498a867f18cd01a60c48ad700c20024010807d1a06218c5d4805b1a0222c404c828118ce306487e836d05b5018602f80090042016c68080571a0a0de403040638876053a030c3d5041210ec0a78001084606dc1f58ea30881017e02d815500fa340c25d835300b6340467c90e711a2430c0b780af0c16319c91f810d001200844318ba900ae34140f3805f0776018465583771162400a030c18915ae340c02d8d0119f2439c46587ed00c1017e0c48ad70012008403e8d0310c62ea467c860b18ce0d5402d8d0121ce232c3f6923f021a017c90f8cab00c34a640e4405f80fa340c25d835300b6340467c90e711a2430c0b780af0c16319c91f810d001200844318ba90f5a22ac004805b0f5a01f468184bb06a6340467c90e711a2430c0b780af0042218c5d4860b18ce0d5402b8d050e662cf48e381b9227e449c147837b21e2054c23882731145016e1e2807d1a0612ec1a980571a0a074465581bd029e4a643f788cd0e7619d41b484cf02624b7408680090042218c5d481cd0e561c9404b82070dbe1694904854d18cd015e03e8d0306a612ec39680090042062456b886326c22ea460c805700b60a4c0a7936319560dcc0318c6700be1f8c465816d05661cea02fc37109a21fb486988af25964f2c3aa9259014616d43d4826280b7015c03e818915ae002401093611832340c4318ba906a612ec67c860b18ce016c0db806319564d8c0a783a700c21ad402f406380f60e22030c00f07c626c40b0405f86aa0dc426883530976049c0ae8159232e4f2c10682db265a17c43f7873d0ac640d42e1822e80b701f4681818919f2182c6338057001200844318ba915ae0dc4268805b00fa0024010936118320e9c06e814f092e4d8c1c48caa80b70d4c25d801502ba0b6c3eb8d1a80af340c0c48ad71a0202d40a783a705260552005c057001625f40798ed480af002c7954047a2e60232021c1cd1bb22d8c00a403b87e2077445c837307de015a018c1b70029))) (q (ReplayFast.packedGroup 6 0x3cca002c0210226004c005801700060564086871d0e3e00642b180f900ae003400f80870a820014011920d0dad008e08b8b5e803f05140f682110416126400282b1101e0614019809f10fe41b2001c71f011e000c00c8563028a03e40e6805702c22d8c006801f0422082c4d38005056203b41408bf7191e035c561401f81f2021c90693bf0a821b9c0884019a2e6410411d8088802f002c0d880130226005c00380f9011e007c074820d00321c9c3eb81611f160274065806f27c2008a00cc20d01d203e42a4801902460934441802387e613e41c1802b1365007e07c800f02ba057c022814f1172469c02183c10559006625188cf0242117c0b040178016004c0108019036205740ac8017074e01cc1f081cd00ae007c39f80c105be45b405e80a702ae008c01c8049087a1c9c17482e30485008e39b82c30752020c10f80470a920a0400d856901b62c7a00fc1b102ba056400b83a7029e0f8409381cd004603bc083801f074a379c1fd4023836205740ac8017074e053c03983e1039a015c09f802702ce008c25184a5009203941ca87270d760ba417184a1045a0cf492a833f018e31d407b8af2804701cc09f8027029e0f84093801f07f2379c39382eb2072192c03d401f80ae008c1944017874e01cc1f08127039a015c00b8767072e012c028839900920ea40a7801f007901261b0842f0cd201c201ec21f007a01ac01c401f86660cb4066828b003e058c95f828105de1aec059834501ee2ab201ec05701c6008e33a8345018626fc41a88e5119a391c578401f8102261c03040198016004c02b802100320f840b081cd074e053c0868de9068a1c9c35d80f715e606946b8401b84e209cc041401981320194010800f001602940d880130046006404c807b0446053c238809502be073401e801f00360fcc13b8039066a0b0c1768443068a0dfc0ad88330fda4f6494c8cd2807b0ea400c809900f6088c0a78471012a073402b84a5007a1f1421380c701c2039c13a8049020a042498c833d067e31d40ad403d894a128c04c807b029e11c40e6861904ee00f4024807105e60324221842f26320d140ad837f18ea20cc41a813b21a61f346fb925b0a6100f6348942480333d0444787c50031008e009809900f6002c0528231001e053c238809502be07340d88057004610c4292942506921a849c790b7094600f444780de807b001402185330079008e010800f08e202540528091013201dc0d88023094a01ec11183a900ea1f1406380e704e209d4075810910d21f2c19e8837067e060a03ac4a5094601ec4638277009201c417980c9085e187c98c854b0a660442024c66d24a221a438140439ff6419c7eb904908b20914836871920d5008e04c807b08e202540af81b1003e008c00c8e7100360fcc01c402388e202540af801f0046006604c815f241a3d0489c808307ce0062011c15f012a11c400f801b07e600e47148e890046397a00fc0e711060cd4085401b82be020c45e83e70281002e009800b002a007c021801b07c1010e01081130026002c00f80150126047c02b8207008641bc0e4801b08423c4c38d808d2129010e25789bf068a0e9c1bf814f106a1f340218c75027650a2021c9bf068a0dfc41a8af315e22b9c26680f70d8e1b2c29385c5083a01d42c0401f802a024c00f85931f1608ca00fc11f1f16379c395400b80260084089815d02b2007c03c800b00860f4423387288087047c1fc812700ae053c021872b1fd604dc2a48de70d6e187c02592ad00c1010e049811f07f2007c02b859f040e164c02482331e263f7c002804b010207ec15792ad163d002e049811f07f2007c24b80570202151403f80430fc21d9c005824f25ce06641e884fc80f3004c010815d003e0564093809300ae044c1f08207074e053c0248f131fbe41bc0168148809312bc4df834506fe20cc3f690d324fa02c45798527099a01e2004c0090091002e005807c81970884065412384420962090c22103010476004837880ab002402a411b8012048a081c47500f902ae11080aa81f70aac03e40f9880e01f207ac00902d1028600480a080eb01d403e408b811601f2079c57d00f903c6863807c81db00240f440eb81f201f2072c2211975037e11087e881b3380403e40d7a6c201f2069d30f00f90346431807c819f002486040cd9b3601f2064c2211f650316064807c817f033403e40b7816e01f205cc0cf00f9020e11083fe80b303ec03e40478012188a021c0090bd500ae076807c804b00243c14013836e00840a1801502ba05640128013008e04cc0398fa0802706dc0a18015000e06bc009802b00b204ca015c1b70286004c00a80070fae025c3924013894e02e401580131f4100960db8143002a05740218159035e020c05f80470f1e16ec3fe81390476009433a8c8f18ae323456192471c8d02fe0a18015000e45ac6e380331d01010e0a181bd008502d603e8d6f26c230b2018c7ed2796049c1d3803081632bc49e58d70815b50a46fb848702f62bc2054c1270029029604c808081470d7c0d6807a8137088419a812c804714a4011405b8412016a011c1f70045025e1e780d0811b02c4019404f884a013a044c3d10159021e00485a481030024148407f841245ba03dc009051d01d6246838480e30024133406d88ae01f2034cde3002a001c0ae81af1d96) (q (ReplayFast.packedGroup 5 0x10c41348025005e1d441b180f3121e1fb408985212876034441a8c2f0f9a0022007c037176600bc001836300a60174005cd51097203c2003c013023900160108005000e05c40f180dd000e00140f18913001600440a7400b86c602a493e40078006001c005843b006d002e00380050e66002c5c882231c861ebc310837b0226003c06381b4801f004c00180f502360f5400e81b703623a1ca11400b8006004c0038913000a1ccc005800f0036049c00b80b902260f5400a801d0762015200ec11b019e3ea200bc363002d006e1b181790172005e617800303523092007c0010e660fbc01a9145031900060098000801705cc973801d001602ac1d981648017004c973839f023a0fc408a40078386000c002891302860d141b192b1018e02140038e430c42020c3e283ab07ce014c237805b1aa1001e001891301a60d140298c2e800b004c0018017004a243c3f690d3000a4f2c9498127006e0e9c00a40058006001400b8d53000e0e9c2378036800f000c2278d52800b004c00b890f0fda00941b18173041209a40148007024e05e493e80c7006e024c006800f029600140ac83390016036404b4017802e00660018301060e243c1978cd302ee323a00bc00306020c1c1858345287620cc41a87cd002e354c6698c8f16c212e440283de802f000c0a88031029d004e382800280170fac18d816704f203f41de4005824e056493e83bd029d000e0c48003000a333c010800b287620cc41a87ed2532053c0188d6f002235b415b81871a9d004602f8254800b000c5778021000a0b3c0018113002635b41a3942d106600440a79397006235ba009c0050006044c0108357057a35bc05a80d501421482002c2cf0006008408980050016322c1a0942d106620d43f690d30f9a4fa46a780131ada07cc6b793cb007642b2009c011056e053a005c00315dd00160018aef000600841b1852119164eb441a87cd217a010411b8d6d185a0b2c0508d6e80070084009800b002e000c00281590e3a1c7c2cf81b107a2113400c814d027e007c25184a7013601ec00d8f6a803f164c2c5821f0b3e038c4c183e500720ccc19682ef003601ea00cc0210026002c00b8003000a01cc38e871f0b26162c10f81b1074e1d9c0ab8165020e10b401c83e5130500160e6871d0e3e0f640b0810d0b3e06c402b83450186008c41a87cd0baa0eac1e881610b3e015c002920d003240e403d4019821a114408c804d03ea4e146a8400587560e9c0b0859f05e606fc6e5894705e21e8481c8983066611441f2809a8007005c087800b022603e400b871d002600840018159000a053c01f88ef0116116476f8f790056) (ReplayFast.packedGroup 4 0x6240028ad7000a000c0048733000e053c089800f001a0344183805d158600041c4800a8003000c0028007022600440008009029e003c00683071586034402e84bb068a252455c837f0a4e4aec0d4827b106a170c33a8ae7021a1f34113804f089a37dc1ca80af07ba0674051856d24390046001814f028610ea007c00302e2078c06e843a801b0014578400b860200145674009800a2b5c0028af304ca000c41990d30176053c003c3a7000600140068301159d000600180070002018a003c003000a06242278ae6800b00140048013023605cc003800b06c60d1448787ed001e078c1bf8835106e14843e687cb016e05ac05693ff00b1003e3a88066801701b408d80c1001e078c017400782360304003800b00da003a005c0070016019a007c0691eb1001e00380210017004c00183710e5e046c1a2890f28761fb48698193106a20dc089852125964f2c92c90ad0f9a1f2c3d180b701f6031405f80ff0be617d435e8059020600b424440078006046c060829702260f540db80071e9d00261d38005001203040a18255029e0294007800b00320082007c0030026053c3609387018e022c04080610dfa15b41e18afe8017000c2378d52801300240a18001005e0d8c00981130a420344005400980262ecc01b84cf001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37257 : (runProg 6 (evenMask 217) (s37257,get4 s37257 0) p37257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h38 h44 h64 h72 h76 h80 h88 h92 h96 h99 h102 h103 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s37257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7373,(R u1 Z3 1)⟩,⟨(R u28 Z1009 28),(R Z4771 u72 72),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2030,Z5520,Z2030,Z2030⟩,⟨(R Z2812 u39 39),(R Z6166 u64 64),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z160,Z3774,Z7803,Z160⟩,⟨(R u88 Z1228 88),(R (R (R Z4872 u38 38) u72 72) u102 102),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z5616,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z2962,(R Z6566 u64 64),Z2962,Z2962⟩⟩,⟨⟨(R u65 Z434 65),(R Z4034 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1420 28),Z5310,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u49 Z2496 49),(R (R (R Z5722 u38 38) u96 96) u102 102),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3050,Z6842,Z3050,Z3050⟩⟩,⟨⟨(R u80 Z756 80),Z4442,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5422 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,Z5849,Z2652,Z2652⟩,⟨Z3307,Z7065,Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,Z7525,(R u65 Z28 65)⟩,⟨Z1065,(R Z4808 u72 72),Z1065,Z1065⟩,⟨(R u45 Z2096 45),(R Z5541 u96 96),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2833 103),(R Z6232 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z200 1),Z3821,(R Z7839 u64 64),(R u1 Z200 1)⟩,⟨(R u93 Z1293 93),(R Z4903 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2321 109),Z5645,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2986,Z6668,Z2986,Z2986⟩⟩,⟨⟨(R u76 Z501 76),Z4241,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1485 93),Z5345,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),(R Z5747 u96 96),(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,⟨(R Z3099 u108 108),(R Z6877 u64 64),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z901,Z4499,Z901,Z901⟩,⟨(R (R Z1761 u97 97) u102 102),(R (R Z5445 u38 38) u102 102),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2675,Z5960,Z2675,Z2675⟩,⟨Z3328,Z7129,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,Z7559,(R u65 Z63 65)⟩,⟨(R u88 Z1122 88),(R Z4828 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2179,Z5576,Z2179,Z2179⟩,⟨Z2871,Z6364,Z2871,Z2871⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z3855,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1353,(R Z5236 u96 96),Z1353,Z1353⟩,⟨(R u109 Z2361 109),Z5669,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3005,Z6718,Z3005,Z3005⟩⟩,⟨⟨(R u76 Z542 76),Z4302,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1501 29),(R Z5368 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),Z5785,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3195,Z6957,Z3195,Z3195⟩⟩,⟨⟨Z931,(R (R Z4553 u38 38) u102 102),Z931,Z931⟩,⟨(R u44 Z1832 44),Z5472,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2731,Z6016,Z2731,Z2731⟩,⟨Z3384,(R Z7187 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3733,Z7625,(R u1 Z102 1)⟩,⟨(R Z1169 u24 24),(R (R Z4849 u72 72) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2231,Z5596,Z2231,Z2231⟩,⟨(R u49 Z2895 49),Z6426,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z3939 u38 38) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1401,Z5274,Z1401,Z1401⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5698,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3031,Z6774,Z3031,Z3031⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4375,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u29 Z1555 29),(R (R Z5389 u38 38) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2603 113),(R (R Z5808 u38 38) u102 102),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3246,Z7029,Z3246,Z3246⟩⟩,⟨⟨Z980,(R (R Z4615 u38 38) u102 102),Z980,Z980⟩,⟨(R Z1870 u108 108),Z5498,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2773,Z6096,Z2773,Z2773⟩,⟨Z3430,Z7278,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z7387 u64 64),(R u1 Z9 1)⟩,⟨(R u88 Z1021 88),(R Z4786 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2050,Z5525,Z2050,Z2050⟩,⟨Z2818,Z6180,Z2818,Z2818⟩⟩,⟨⟨(R Z165 u12 12),Z3795,(R Z7807 u64 64),(R Z165 u12 12)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R Z4883 u72 72),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨(R u45 Z2300 45),(R (R Z5621 u38 38) u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2969,Z6608,Z2969,Z2969⟩⟩,⟨⟨(R u65 Z452 65),Z4190,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1428 28),(R (R Z5318 u38 38) u102 102),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u49 Z2502 49),(R Z5733 u96 96),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u28 Z3056 28),Z6857,(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4458,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1732,Z5427,Z1732,Z1732⟩,⟨Z2661,Z5857,Z2661,Z2661⟩,⟨(R Z3315 u96 96),Z7087,(R Z3315 u96 96),(R Z3315 u96 96)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7530 u64 64),Z35⟩,⟨(R u93 Z1082 93),(R Z4813 u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z2121 109),(R (R Z5554 u38 38) u102 102),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,Z6264,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z232 65),Z3826,Z7844,(R u65 Z232 65)⟩,⟨(R u28 Z1309 28),Z5204,(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u109 Z2325 109),(R Z5653 u96 96),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2990,Z6676,Z2990,Z2990⟩⟩,⟨⟨Z524,Z4254,Z524,Z524⟩,⟨(R u93 Z1489 93),(R Z5352 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),(R (R Z5756 u38 38) u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6899,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨Z907,Z4510,Z907,Z907⟩,⟨(R u103 (R u99 Z1797 99) 103),(R (R (R Z5455 u38 38) u96 96) u102 102),(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨Z2679,Z5974,Z2679,Z2679⟩,⟨Z3340,Z7146,Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7589,(R u65 Z67 65)⟩,⟨(R u88 Z1133 88),(R Z4834 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z2184 u108 108),Z5581,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2877,Z6378,Z2877,Z2877⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨(R Z1357 u92 92),Z5244,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2385 45),(R (R Z5674 u38 38) u102 102),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3012,Z6729,Z3012,Z3012⟩⟩,⟨⟨(R u76 Z546 76),Z4318,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),(R (R Z5373 u38 38) u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2556 113),(R (R Z5796 u38 38) u102 102),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3206,Z6993,Z3206,Z3206⟩⟩,⟨⟨Z936,(R (R Z4594 u38 38) u102 102),Z936,Z936⟩,⟨(R u44 Z1836 44),(R (R Z5477 u38 38) u102 102),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2745,(R Z6028 u64 64),Z2745,Z2745⟩,⟨Z3393,Z7209,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3756,Z7743,(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1173 u24 24),(R (R Z4856 u72 72) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2238 u108 108),(R Z5601 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2927 113),Z6436,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u103 Z346 103),(R Z3994 u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1405,(R (R Z5279 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2469,Z5702,Z2469,Z2469⟩,⟨Z3035,Z6798,Z3035,Z3035⟩⟩,⟨⟨(R u14 Z689 14),(R (R Z4386 u38 38) u102 102),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u29 Z1565 29),Z5401,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 (R u99 Z2613 99) 113),(R (R Z5812 u38 38) u102 102),(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,⟨Z3260,Z7040,Z3260,Z3260⟩⟩,⟨⟨Z986,Z4662,Z986,Z986⟩,⟨(R u109 Z1917 109),Z5502,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2783 u102 102),Z6108,(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3456,Z7310,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,Z7491,(R u1 Z18 1)⟩,⟨(R u88 Z1028 88),(R (R (R Z4790 u38 38) u72 72) u102 102),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u103 Z2061 103),Z5529,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2822,Z6210,Z2822,Z2822⟩⟩,⟨⟨(R u76 Z176 76),Z3810,Z7813,(R u76 Z176 76)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R Z4887 u72 72),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨(R u109 Z2313 109),Z5634,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2975,Z6620,Z2975,Z2975⟩⟩,⟨⟨(R u14 Z466 14),Z4206,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u28 (R Z1439 u12 12) 28),(R Z5329 u96 96),(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u113 Z2508 113),(R Z5737 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u44 Z3066 44),Z6861,(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4470 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5432 u96 96),Z1736,Z1736⟩,⟨Z2667,Z5866,Z2667,Z2667⟩,⟨Z3319,(R Z7094 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7543,(R u1 Z39 1)⟩,⟨Z1095,(R Z4819 u72 72),Z1095,Z1095⟩,⟨Z2136,(R (R Z5558 u38 38) u102 102),Z2136,Z2136⟩,⟨(R Z2863 u24 24),Z6280,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u14 Z249 14),Z3843,(R Z7848 u64 64),(R u14 Z249 14)⟩,⟨(R u28 Z1322 28),(R (R Z5213 u38 38) u102 102),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u45 Z2330 45),(R Z5659 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2994,Z6684,Z2994,Z2994⟩⟩,⟨⟨Z531,(R Z4270 u96 96),Z531,Z531⟩,⟨(R u93 Z1493 93),Z5357,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),(R (R Z5760 u38 38) u102 102),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6911,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z922,(R (R (R Z4519 u38 38) u96 96) u102 102),Z922,Z922⟩,⟨(R u103 (R u99 Z1808 99) 103),(R Z5461 u96 96),(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u49 Z2688 49),Z5990,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3353,Z7158,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,Z7606,(R u65 Z71 65)⟩,⟨(R u88 Z1137 88),(R (R Z4838 u72 72) u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z2188 u108 108),Z5586,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u88 Z2881 88),Z6388,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨Z314,Z3878,Z314,Z314⟩,⟨(R u28 Z1362 28),Z5253,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2398 45),(R (R Z5678 u38 38) u102 102),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3021,Z6742,Z3021,Z3021⟩⟩,⟨⟨Z554,(R (R Z4334 u38 38) u102 102),Z554,Z554⟩,⟨(R u29 Z1509 29),Z5379,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2575,(R (R Z5800 u38 38) u102 102),Z2575,Z2575⟩,⟨Z3211,Z7011,Z3211,Z3211⟩⟩,⟨⟨Z957,(R (R Z4599 u38 38) u102 102),Z957,Z957⟩,⟨(R u99 Z1847 99),Z5488,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R Z2755 u38 38),Z6070,(R Z2755 u38 38),(R Z2755 u38 38)⟩,⟨Z3413,Z7219,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,Z7756,(R u65 Z128 65)⟩,⟨(R u88 Z1180 88),(R Z4863 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u44 Z2247 44),(R Z5606 u96 96),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u113 Z2939 113),Z6540,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z360,(R (R Z4006 u72 72) u96 96),Z360,Z360⟩,⟨(R Z1409 u92 92),(R (R Z5283 u38 38) u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u80 Z2477 80),(R Z5710 u96 96),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3042,(R Z6805 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4406,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1569 29),Z5410,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 (R u99 Z2617 99) 113),(R (R Z5816 u38 38) u102 102),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,⟨Z3292,Z7051,Z3292,Z3292⟩⟩,⟨⟨Z992,Z4686,Z992,Z992⟩,⟨(R u103 (R u99 Z2010 99) 103),Z5507,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,⟨Z2787,Z6130,Z2787,Z2787⟩,⟨Z3464,Z7318,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,Z7498,(R u65 Z22 65)⟩,⟨Z1042,(R Z4798 u72 72),Z1042,Z1042⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R (R Z5533 u38 38) u96 96) u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u103 Z2829 103),Z6220,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z187 76),Z3816,Z7833,(R u76 Z187 76)⟩,⟨(R u93 Z1281 93),(R Z4896 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2317 109),Z5638,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2982,Z6654,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4219 u38 38) u102 102),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1474 29),Z5340,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2514 113),(R Z5743 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3079,Z6871,Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4486,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,Z5441,Z1754,Z1754⟩,⟨Z2671,Z5935,Z2671,Z2671⟩,⟨Z3324,Z7102,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7553,(R u1 Z43 1)⟩,⟨(R Z1117 u24 24),(R Z4824 u72 72),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u44 Z2152 44),Z5570,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2867,(R Z6292 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R Z270 u38 38),Z3850,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1342,(R (R Z5226 u38 38) u102 102),Z1342,Z1342⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z5663 u38 38) u102 102),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z2998,(R Z6700 u64 64),Z2998,Z2998⟩⟩,⟨⟨(R Z536 u12 12),Z4286,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1497 93),Z5361,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2548,Z5776,Z2548,Z2548⟩,⟨Z3158,Z6949,Z3158,Z3158⟩⟩,⟨⟨Z927,(R Z4538 u96 96),Z927,Z927⟩,⟨Z1818,Z5467,Z1818,Z1818⟩,⟨(R u113 Z2713 113),Z6006,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3372,Z7168,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3726,Z7610,(R u1 Z90 1)⟩,⟨Z1160,(R Z4844 u72 72),Z1160,Z1160⟩,⟨(R u44 Z2199 44),Z5591,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u88 Z2885 88),(R Z6400 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z325 u39 39),Z3882,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1375,(R Z5262 u96 96),Z1375,Z1375⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5691,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3026,Z6751,Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4362,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z5385 u38 38) u102 102),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2586 49),(R (R Z5804 u38 38) u102 102),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3237,(R Z7015 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z967,(R (R Z4607 u38 38) u102 102),Z967,Z967⟩,⟨(R u99 Z1854 99),Z5493,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2762,Z6082,Z2762,Z2762⟩,⟨Z3422,Z7266,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z147,Z3767,(R Z7762 u64 64),Z147⟩,⟨(R u88 Z1184 88),(R Z4867 u72 72),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u44 Z2254 44),Z5612,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2952,Z6552,Z2952,Z2952⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z4014 u38 38) u72 72) u102 102),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u28 Z1414 28),Z5299,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2491 49),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3046,Z6813,Z3046,Z3046⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z4426 u96 96),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),Z5414,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2647,Z5845,Z2647,Z2647⟩,⟨Z3298,Z7060,Z3298,Z3298⟩⟩,⟨⟨Z999,Z4718,Z999,Z999⟩,⟨(R u103 (R u99 Z2020 99) 103),Z5515,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,⟨Z2802,Z6148,Z2802,Z2802⟩,⟨Z3493,(R Z7331 u64 64),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7374,(R u1 Z4 1)⟩,⟨(R u88 Z1016 88),(R Z4774 u72 72),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2047,(R Z5521 u96 96),Z2047,Z2047⟩,⟨Z2815,(R Z6168 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z162 u12 12),Z3783,Z7804,(R Z162 u12 12)⟩,⟨(R u88 Z1231 88),(R (R (R Z4873 u38 38) u72 72) u102 102),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u44 (R Z2267 u12 12) 44),(R (R Z5618 u38 38) u102 102),(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z2964,(R Z6567 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z441 65),(R Z4038 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u28 Z1422 28),Z5314,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u49 Z2497 49),(R (R (R Z5723 u38 38) u96 96) u102 102),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3051,Z6843,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z757 80),Z4446,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5424,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2653,Z5851,Z2653,Z2653⟩,⟨(R Z3312 u96 96),(R Z7067 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,Z7527,(R u65 Z29 65)⟩,⟨(R u93 Z1070 93),(R Z4810 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z2110 109),(R (R Z5542 u38 38) u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2835,Z6240,Z2835,Z2835⟩⟩,⟨⟨(R u1 Z206 1),Z3823,Z7840,(R u1 Z206 1)⟩,⟨(R u93 Z1299 93),Z5196,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2322 109),Z5646,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2987,(R Z6670 u64 64),Z2987,Z2987⟩⟩,⟨⟨Z505,Z4242,Z505,Z505⟩,⟨(R u93 Z1486 93),Z5347,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2522,(R Z5750 u96 96),Z2522,Z2522⟩,⟨(R Z3100 u92 92),(R Z6880 u64 64),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z904,Z4502,Z904,Z904⟩,⟨(R Z1762 u97 97),Z5447,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2676,Z5962,Z2676,Z2676⟩,⟨Z3335,Z7131,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7560 u64 64),(R u65 Z64 65)⟩,⟨(R u88 Z1124 88),(R (R (R Z4829 u38 38) u72 72) u102 102),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2180,Z5578,Z2180,Z2180⟩,⟨(R u88 Z2873 88),Z6370,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3856,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1354 u92 92),(R (R Z5238 u38 38) u102 102),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2381 u78 78) u102 102),Z5670,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨Z3006,Z6723,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z543 76),Z4306,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1502 29),(R Z5369 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),Z5786,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3200,(R Z6958 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z932,(R (R Z4554 u38 38) u102 102),Z932,Z932⟩,⟨(R u44 Z1833 44),(R (R Z5474 u38 38) u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2734,Z6020,Z2734,Z2734⟩,⟨Z3385,Z7202,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3735,(R Z7626 u64 64),(R Z113 u35 35)⟩,⟨(R Z1170 u24 24),(R (R (R (R Z4850 u38 38) u72 72) u96 96) u102 102),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u99 Z2232 99),Z5597,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u49 Z2908 49),Z6428,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z343,(R Z3982 u72 72),Z343,Z343⟩,⟨Z1402,Z5275,Z1402,Z1402⟩,⟨(R u109 Z2424 109),Z5699,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3032,(R Z6778 u64 64),Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4378 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z5397,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u99 Z2604 99) 113),(R (R Z5809 u38 38) u102 102),(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,⟨Z3255,(R Z7035 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z983,(R (R Z4617 u38 38) u102 102),Z983,Z983⟩,⟨(R (R Z1894 u38 38) u39 39),Z5499,(R (R Z1894 u38 38) u39 39),(R (R Z1894 u38 38) u39 39)⟩,⟨Z2775,(R Z6098 u64 64),Z2775,Z2775⟩,⟨Z3451,(R Z7282 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3519,Z7390,(R u1 Z10 1)⟩,⟨(R u88 Z1022 88),(R Z4787 u72 72),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z2052 u38 38) u39 39),Z5526,(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,⟨(R u103 Z2819 103),Z6184,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z166 u12 12),Z3797,Z7809,(R Z166 u12 12)⟩,⟨(R u88 (R Z1250 u72 72) 88),(R Z4884 u72 72),(R u88 (R Z1250 u72 72) 88),(R u88 (R Z1250 u72 72) 88)⟩,⟨(R u45 Z2304 45),(R (R Z5622 u38 38) u102 102),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2970,Z6610,Z2970,Z2970⟩⟩,⟨⟨Z455,Z4194,Z455,Z455⟩,⟨(R u28 Z1431 28),Z5322,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u49 Z2505 49),(R Z5734 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u44 Z3060 44),Z6858,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),Z4459,(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96),(R (R u80 (R (R Z827 u72 72) u78 78) 80) u96 96)⟩,⟨(R Z1733 u38 38),Z5428,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2662,Z5859,Z2662,Z2662⟩,⟨(R Z3316 u96 96),Z7089,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7540,(R u1 Z36 1)⟩,⟨(R u93 Z1083 93),(R Z4814 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z2122 109),(R (R Z5555 u38 38) u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,Z6270,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z233 65),Z3829,(R Z7845 u64 64),(R u65 Z233 65)⟩,⟨Z1315,Z5205,Z1315,Z1315⟩,⟨(R u109 Z2326 109),(R (R (R Z5654 u38 38) u96 96) u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2991,Z6678,Z2991,Z2991⟩⟩,⟨⟨Z525,Z4258,Z525,Z525⟩,⟨(R u93 Z1490 93),Z5353,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),(R (R Z5757 u38 38) u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6900 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z908,(R Z4514 u96 96),Z908,Z908⟩,⟨(R u103 (R u99 Z1798 99) 103),(R Z5457 u96 96),(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨Z2680,Z5976,Z2680,Z2680⟩,⟨Z3347,Z7148,Z3347,Z3347⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3661,Z7591,(R u65 Z68 65)⟩,⟨(R u88 Z1134 88),(R Z4835 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z2185 u108 108),Z5582,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2878,Z6380,Z2878,Z2878⟩⟩,⟨⟨Z303,Z3873,Z303,Z303⟩,⟨Z1358,Z5245,Z1358,Z1358⟩,⟨(R u45 Z2386 45),(R (R Z5675 u38 38) u102 102),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3016,(R Z6730 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u76 Z547 76),Z4322,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5375,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2557 113),(R (R Z5797 u38 38) u102 102),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3207,Z6995,Z3207,Z3207⟩⟩,⟨⟨Z941,(R (R Z4595 u38 38) u102 102),Z941,Z941⟩,⟨Z1837,(R (R Z5478 u38 38) u102 102),Z1837,Z1837⟩,⟨Z2747,Z6030,Z2747,Z2747⟩,⟨Z3395,Z7211,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7745,(R u65 Z125 65)⟩,⟨(R u88 Z1175 88),(R (R Z4857 u72 72) u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u44 Z2243 44),(R Z5603 u96 96),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u113 Z2928 113),Z6440,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z347 u72 72),(R Z3997 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1406,(R (R Z5280 u38 38) u102 102),Z1406,Z1406⟩,⟨(R u80 Z2471 80),Z5704,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3037,Z6800,Z3037,Z3037⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R Z4387 u38 38) u102 102),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1566 29),Z5403,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2614 113),(R (R Z5813 u38 38) u102 102),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3261,Z7043,Z3261,Z3261⟩⟩,⟨⟨Z988,Z4666,Z988,Z988⟩,⟨(R u103 (R u99 Z2004 99) 103),Z5503,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,⟨(R Z2784 u102 102),Z6116,(R Z2784 u102 102),(R Z2784 u102 102)⟩,⟨Z3458,Z7312,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,Z7493,(R u65 Z19 65)⟩,⟨Z1031,(R Z4792 u72 72),Z1031,Z1031⟩,⟨(R u103 Z2062 103),Z5530,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2823 103),Z6212,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z181 76),Z3811,(R Z7814 u64 64),(R u76 Z181 76)⟩,⟨Z1254,(R Z4888 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2314 109),Z5635,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2976,Z6624,Z2976,Z2976⟩⟩,⟨⟨(R u14 Z476 14),(R Z4210 u96 96),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R u29 Z1469 29),Z5330,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2510 113),(R Z5739 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u28 Z3067 28),(R Z6862 u64 64),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4474,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1737 u38 38),(R (R Z5434 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2668,Z5868,Z2668,Z2668⟩,⟨Z3320,Z7097,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,Z7544,(R u1 Z40 1)⟩,⟨Z1105,(R Z4821 u72 72),Z1105,Z1105⟩,⟨(R u44 Z2149 44),Z5567,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R (R Z2864 u24 24) u64 64),Z6284,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z258 14),Z3845,(R Z7851 u64 64),(R u14 Z258 14)⟩,⟨(R u28 Z1323 28),Z5217,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u45 Z2332 45),(R Z5660 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2995,(R Z6688 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R Z533 u12 12),Z4274,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1494 93),Z5358,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),Z5772,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6924,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z923,(R Z4526 u96 96),Z923,Z923⟩,⟨(R u103 (R u99 Z1809 99) 103),(R Z5462 u96 96),(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u49 Z2693 49),Z5992,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3355,Z7161,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z87,Z3689,Z7607,Z87⟩,⟨Z1140,(R Z4839 u72 72),Z1140,Z1140⟩,⟨Z2189,(R Z5587 u96 96),Z2189,Z2189⟩,⟨(R u88 Z2882 88),Z6392,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨Z321,Z3879,Z321,Z321⟩,⟨(R u28 Z1368 28),Z5255,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u109 Z2409 109),(R (R Z5679 u38 38) u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3022,Z6746,Z3022,Z3022⟩⟩,⟨⟨Z555,Z4346,Z555,Z555⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5380,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2576 49),(R (R Z5801 u38 38) u102 102),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3233 u64 64),Z7012,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z959,(R (R Z4602 u38 38) u102 102),Z959,Z959⟩,⟨(R u99 Z1848 99),Z5489,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2757 u38 38),Z6072,(R Z2757 u38 38),(R Z2757 u38 38)⟩,⟨Z3417,Z7221,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3763,(R Z7758 u64 64),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u88 Z1181 88),(R Z4864 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u44 Z2248 44),(R (R Z5608 u38 38) u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨Z366,(R Z4009 u72 72),Z366,Z366⟩,⟨(R Z1410 u92 92),(R (R Z5284 u38 38) u102 102),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u80 Z2481 80),(R Z5713 u96 96),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3043,Z6808,Z3043,Z3043⟩⟩,⟨⟨Z724,Z4414,Z724,Z724⟩,⟨(R u93 Z1590 93),Z5411,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,Z5841,Z2628,Z2628⟩,⟨Z3293,Z7054,Z3293,Z3293⟩⟩,⟨⟨Z993,Z4702,Z993,Z993⟩,⟨(R u103 (R u99 Z2015 99) 103),Z5508,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,⟨Z2789,Z6138,Z2789,Z2789⟩,⟨Z3465,(R Z7319 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,Z7499,(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),(R Z4800 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2083,(R Z5536 u96 96),Z2083,Z2083⟩,⟨(R u103 Z2830 103),Z6224,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z190 u72 72),Z3817,Z7834,(R Z190 u72 72)⟩,⟨(R u93 Z1286 93),(R Z4897 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2318 109),Z5641,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2983,Z6656,Z2983,Z2983⟩⟩,⟨⟨(R u76 Z489 76),Z4226,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1477 29),(R Z5341 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2515 113),(R Z5744 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3080,(R Z6873 u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4490,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1758,Z5442,Z1758,Z1758⟩,⟨Z2672,Z5954,Z2672,Z2672⟩,⟨Z3325,Z7103,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7554,(R u1 Z44 1)⟩,⟨(R Z1118 u24 24),(R Z4825 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2156,Z5571,Z2156,Z2156⟩,⟨Z2868,Z6350,Z2868,Z2868⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3852,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1343,Z5229,Z1343,Z1343⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5665,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨(R Z537 u12 12),Z4297,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1498 93),Z5362,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2549 113),Z5777,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3181 u64 64),Z6951,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z928,(R Z4542 u96 96),Z928,Z928⟩,⟨(R u44 Z1829 44),Z5469,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2714 113),Z6008,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3373,Z7174,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3729,(R Z7611 u64 64),(R u1 Z91 1)⟩,⟨Z1161,(R Z4845 u72 72),Z1161,Z1161⟩,⟨Z2205,Z5593,Z2205,Z2205⟩,⟨(R u88 Z2886 88),Z6412,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z326 u39 39),Z3884,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1376,(R Z5265 u96 96),Z1376,Z1376⟩,⟨(R u109 Z2420 109),Z5692,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3028,Z6759,Z3028,Z3028⟩⟩,⟨⟨(R u76 Z593 76),Z4366,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5386 u38 38) u102 102),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u49 Z2588 49),(R (R Z5805 u38 38) u102 102),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3242,Z7022,Z3242,Z3242⟩⟩,⟨⟨Z969,(R (R Z4610 u38 38) u102 102),Z969,Z969⟩,⟨Z1856,Z5494,Z1856,Z1856⟩,⟨Z2764,Z6084,Z2764,Z2764⟩,⟨Z3424,Z7267,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z148,Z3769,(R Z7765 u64 64),Z148⟩,⟨Z1186,(R (R (R Z4869 u38 38) u72 72) u102 102),Z1186,Z1186⟩,⟨(R u44 Z2256 44),Z5613,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2953,Z6556,Z2953,Z2953⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z4015 u38 38) u72 72) u102 102),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u28 Z1415 28),Z5302,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u49 Z2492 49),(R (R (R Z5719 u38 38) u96 96) u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3047,Z6815,Z3047,Z3047⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4430,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),Z5415,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2649,Z5846,Z2649,Z2649⟩,⟨Z3301,Z7062,Z3301,Z3301⟩⟩,⟨⟨(R u28 Z1003 28),Z4722,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z5516,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,⟨Z2805,Z6150,Z2805,Z2805⟩,⟨Z3495,Z7354,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R Z7376 u64 64),(R u1 Z5 1)⟩,⟨Z1018,(R (R (R Z4775 u38 38) u72 72) u102 102),Z1018,Z1018⟩,⟨Z2048,Z5522,Z2048,Z2048⟩,⟨(R u103 Z2816 103),Z6172,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z163 u12 12),Z3793,Z7805,(R Z163 u12 12)⟩,⟨(R u88 Z1234 88),(R (R (R Z4874 u38 38) u72 72) u102 102),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u44 (R Z2268 u12 12) 44),(R (R Z5619 u38 38) u102 102),(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z2965,(R Z6568 u64 64),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R Z4042 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1424 28),Z5315,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u49 Z2499 49),(R (R (R Z5724 u38 38) u96 96) u102 102),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3052,Z6845,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z758 80),Z4450,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5425,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2654,Z5852,Z2654,Z2654⟩,⟨(R Z3313 u96 96),Z7082,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,Z7528,(R u65 Z31 65)⟩,⟨(R u93 Z1076 93),(R Z4811 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z2115 109),(R (R Z5552 u38 38) u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,Z6244,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z221 65),Z3824,(R Z7841 u64 64),(R u65 Z221 65)⟩,⟨Z1304,(R Z5197 u96 96),Z1304,Z1304⟩,⟨(R u109 Z2323 109),Z5648,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2988,(R Z6672 u64 64),Z2988,Z2988⟩⟩,⟨⟨(R Z510 u78 78),Z4246,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1487 93),Z5349,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2523 49),(R (R Z5754 u38 38) u102 102),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R (R Z3101 u92 92) u108 108),(R Z6882 u64 64),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z905,Z4503,Z905,Z905⟩,⟨(R (R Z1763 u97 97) u102 102),Z5449,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨Z2677,Z5964,Z2677,Z2677⟩,⟨Z3337,Z7133,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7563 u64 64),(R u65 Z65 65)⟩,⟨(R u88 Z1125 88),(R Z4831 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2182,Z5579,Z2182,Z2182⟩,⟨(R u88 Z2875 88),Z6371,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z3857,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1355 u92 92),Z5240,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2382,Z5671,Z2382,Z2382⟩,⟨Z3009,Z6725,Z3009,Z3009⟩⟩,⟨⟨(R u76 Z544 76),Z4310,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5371 u96 96),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2554 113),Z5787,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3201,Z6961,Z3201,Z3201⟩⟩,⟨⟨Z933,(R (R Z4555 u38 38) u102 102),Z933,Z933⟩,⟨Z1834,(R (R Z5475 u38 38) u102 102),Z1834,Z1834⟩,⟨Z2736,Z6024,Z2736,Z2736⟩,⟨Z3386,Z7205,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3739,(R Z7631 u64 64),(R u65 Z115 65)⟩,⟨(R Z1171 u24 24),(R (R Z4852 u72 72) u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u99 Z2233 99),(R Z5598 u96 96),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u49 Z2913 49),Z6430,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u103 Z344 103),(R Z3986 u72 72),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1403,Z5276,Z1403,Z1403⟩,⟨Z2435,Z5700,Z2435,Z2435⟩,⟨Z3033,Z6793,Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4381,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z5399,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2605 113),(R (R Z5810 u38 38) u102 102),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3258,Z7037,Z3258,Z3258⟩⟩,⟨⟨Z984,(R (R Z4618 u38 38) u102 102),Z984,Z984⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5500,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2778,(R Z6100 u64 64),Z2778,Z2778⟩,⟨Z3452,Z7285,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3524,(R Z7391 u64 64),(R u1 Z11 1)⟩,⟨Z1025,(R (R Z4788 u72 72) u96 96),Z1025,Z1025⟩,⟨(R (R Z2053 u38 38) u39 39),Z5527,(R (R Z2053 u38 38) u39 39),(R (R Z2053 u38 38) u39 39)⟩,⟨Z2820,Z6196,Z2820,Z2820⟩⟩,⟨⟨(R Z167 u12 12),Z3799,Z7810,(R Z167 u12 12)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z4885 u72 72),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u45 Z2309 45),(R (R Z5623 u38 38) u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2972,Z6612,Z2972,Z2972⟩⟩,⟨⟨Z459,Z4198,Z459,Z459⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5324,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u113 Z2506 113),(R Z5735 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u28 Z3061 28),Z6859,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z830,Z4462,Z830,Z830⟩,⟨(R Z1734 u38 38),Z5429,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2663,Z5861,Z2663,Z2663⟩,⟨Z3317,Z7092,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3594,Z7541,(R u1 Z37 1)⟩,⟨(R u93 Z1088 93),(R Z4816 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z2128 109),(R (R Z5556 u38 38) u102 102),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,Z6272,Z2852,Z2852⟩⟩,⟨⟨Z244,Z3830,Z7846,Z244⟩,⟨Z1317,Z5207,Z1317,Z1317⟩,⟨(R u109 Z2328 109),(R Z5656 u96 96),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2992,Z6680,Z2992,Z2992⟩⟩,⟨⟨Z529,Z4262,Z529,Z529⟩,⟨(R u93 Z1491 93),(R (R Z5354 u38 38) u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2527 49),(R (R Z5758 u38 38) u102 102),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6903,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z920,(R (R (R Z4517 u38 38) u96 96) u102 102),Z920,Z920⟩,⟨(R u99 Z1799 99),(R Z5459 u96 96),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u49 Z2682 49),Z5978,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3351,Z7150,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3665,Z7594,(R u65 Z69 65)⟩,⟨(R u88 Z1135 88),(R Z4836 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z2186 u108 108),Z5583,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u88 Z2879 88),Z6382,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z305,Z3874,Z305,Z305⟩,⟨(R Z1359 u92 92),(R Z5247 u96 96),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2394 45),(R (R Z5676 u38 38) u102 102),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3017,Z6735,Z3017,Z3017⟩⟩,⟨⟨(R u76 Z548 76),(R Z4326 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1507 29),Z5376,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2558 113),(R (R Z5798 u38 38) u102 102),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3208,(R Z7000 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z942,(R (R Z4597 u38 38) u102 102),Z942,Z942⟩,⟨(R u44 Z1838 44),(R (R Z5479 u38 38) u102 102),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2749,Z6036,Z2749,Z2749⟩,⟨Z3397,Z7213,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7746,(R u65 Z126 65)⟩,⟨(R u88 Z1177 88),(R (R (R Z4859 u38 38) u72 72) u102 102),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u44 Z2244 44),(R Z5604 u96 96),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u113 Z2933 113),Z6444,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z354,(R Z3998 u72 72),Z354,Z354⟩,⟨(R Z1407 u92 92),(R (R Z5281 u38 38) u102 102),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2475,Z5705,Z2475,Z2475⟩,⟨Z3038,Z6801,Z3038,Z3038⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4394,(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1567 29),Z5404,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R (R Z5814 u38 38) u102 102),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,⟨Z3263,Z7045,Z3263,Z3263⟩⟩,⟨⟨Z989,Z4670,Z989,Z989⟩,⟨(R u103 (R u99 Z2008 99) 103),Z5504,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,⟨(R Z2785 u102 102),Z6118,(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3460,Z7314,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,Z7495,(R u65 Z20 65)⟩,⟨(R u88 Z1034 88),(R Z4795 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u103 Z2064 103),Z5531,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2827 103),Z6214,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z182 76),Z3813,(R Z7816 u64 64),(R u76 Z182 76)⟩,⟨(R u29 Z1255 29),(R Z4891 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2315 109),Z5636,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2978,(R Z6626 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z478 14),Z4214,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u29 Z1470 29),Z5335,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2511 113),(R Z5740 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u44 (R u28 Z3068 28) 44),Z6869,(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4478 u38 38) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1752,Z5436,Z1752,Z1752⟩,⟨Z2669,Z5869,Z2669,Z2669⟩,⟨Z3321,Z7099,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R Z7545 u64 64),(R u1 Z41 1)⟩,⟨Z1114,(R Z4822 u72 72),Z1114,Z1114⟩,⟨(R u44 Z2150 44),Z5568,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6288,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z259,Z3847,(R Z7852 u64 64),Z259⟩,⟨Z1327,Z5219,Z1327,Z1327⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5661 u96 96),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z2996,Z6692,Z2996,Z2996⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4277 u38 38) u102 102),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1495 93),Z5359,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),Z5773,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6931 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z924,(R Z4530 u96 96),Z924,Z924⟩,⟨(R u103 (R u99 Z1810 99) 103),(R (R Z5464 u38 38) u102 102),(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u49 Z2694 49),Z5998,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3357,(R Z7162 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3691,Z7608,Z88⟩,⟨Z1146,(R (R (R Z4840 u38 38) u72 72) u102 102),Z1146,Z1146⟩,⟨(R u44 Z2192 44),Z5588,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2883,Z6396,Z2883,Z2883⟩⟩,⟨⟨(R Z322 u39 39),Z3880,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u28 Z1369 28),Z5257,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5689,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3023,(R Z6747 u64 64),Z3023,Z3023⟩⟩,⟨⟨Z557,Z4350,Z557,Z557⟩,⟨(R u93 Z1531 93),Z5381,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2577 49),(R (R Z5802 u38 38) u102 102),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3234 u64 64),Z7013,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z960,(R (R Z4603 u38 38) u102 102),Z960,Z960⟩,⟨(R u99 Z1850 99),Z5490,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R Z2758 u38 38),Z6078,(R Z2758 u38 38),(R Z2758 u38 38)⟩,⟨Z3418,(R Z7226 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3764,Z7760,(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1182 88),(R Z4865 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u44 Z2250 44),Z5610,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4010 u72 72),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1411 u92 92),Z5295,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2482 u108 108),(R Z5714 u96 96),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3044,Z6810,Z3044,Z3044⟩⟩,⟨⟨Z741,Z4418,Z741,Z741⟩,⟨(R u93 Z1591 93),Z5412,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2645,Z5842,Z2645,Z2645⟩,⟨Z3295,Z7055,Z3295,Z3295⟩⟩,⟨⟨(R u28 Z997 28),Z4710,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u103 (R u99 Z2016 99) 103),Z5509,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,⟨Z2792,Z6140,Z2792,Z2792⟩,⟨Z3488,Z7324,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R Z7500 u64 64),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),(R (R (R Z4804 u38 38) u72 72) u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u45 Z2084 45),(R Z5537 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,Z6228,Z2831,Z2831⟩⟩,⟨⟨Z194,Z3818,Z7835,Z194⟩,⟨(R u93 Z1287 93),(R Z4899 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2319 109),Z5643,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2984,Z6660,Z2984,Z2984⟩⟩,⟨⟨(R u76 Z499 76),Z4230,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5342,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2517 113),(R Z5745 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3083,Z6875,Z3083,Z3083⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4494,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1759 u97 97) u102 102),(R Z5443 u96 96),(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2673,Z5956,Z2673,Z2673⟩,⟨Z3326,Z7105,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,Z7555,(R u1 Z45 1)⟩,⟨(R Z1119 u24 24),(R Z4826 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z2170,Z5573,Z2170,Z2170⟩,⟨Z2869,Z6352,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z3853,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1350,Z5230,Z1350,Z1350⟩,⟨(R u109 Z2356 109),Z5666,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3000,(R Z6708 u64 64),Z3000,Z3000⟩⟩,⟨⟨(R u76 Z539 76),Z4298,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2550 113),Z5778,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3182 u64 64),Z6953,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z929,(R Z4546 u96 96),Z929,Z929⟩,⟨Z1830,Z5470,Z1830,Z1830⟩,⟨(R u113 Z2719 113),Z6010,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3375,Z7178,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3730,Z7618,(R u1 Z99 1)⟩,⟨Z1165,(R Z4846 u72 72),Z1165,Z1165⟩,⟨(R u99 Z2229 99),Z5594,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z2887,Z6418,Z2887,Z2887⟩⟩,⟨⟨Z340,Z3885,Z340,Z340⟩,⟨Z1380,(R (R Z5268 u38 38) u102 102),Z1380,Z1380⟩,⟨(R u109 Z2421 109),Z5694,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3029,(R Z6763 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4370,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1553,(R (R Z5387 u38 38) u102 102),Z1553,Z1553⟩,⟨(R u49 Z2590 49),(R (R Z5806 u38 38) u102 102),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3243,Z7024,Z3243,Z3243⟩⟩,⟨⟨Z970,(R (R Z4611 u38 38) u102 102),Z970,Z970⟩,⟨Z1857,Z5495,Z1857,Z1857⟩,⟨Z2769,Z6086,Z2769,Z2769⟩,⟨Z3427,Z7268,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z153,Z3771,(R Z7767 u64 64),Z153⟩,⟨Z1193,(R (R (R Z4870 u38 38) u72 72) u102 102),Z1193,Z1193⟩,⟨(R u44 Z2259 44),Z5614,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2958,Z6560,Z2958,Z2958⟩⟩,⟨⟨Z406,(R Z4022 u72 72),Z406,Z406⟩,⟨(R u28 Z1417 28),Z5305,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u49 Z2493 49),(R (R (R Z5720 u38 38) u96 96) u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3048,(R Z6817 u64 64),Z3048,Z3048⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4434 u38 38) u102 102),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),Z5417,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2650,Z5847,Z2650,Z2650⟩,⟨Z3302,Z7063,Z3302,Z3302⟩⟩,⟨⟨(R u28 Z1004 28),Z4726,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u103 (R u99 Z2022 99) 103),Z5517,(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,⟨Z2809,Z6152,Z2809,Z2809⟩,⟨Z3496,(R Z7361 u64 64),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7383,(R u1 Z6 1)⟩,⟨Z1019,(R Z4785 u72 72),Z1019,Z1019⟩,⟨Z2049,(R (R Z5523 u38 38) u102 102),Z2049,Z2049⟩,⟨Z2817,Z6178,Z2817,Z2817⟩⟩,⟨⟨Z164,Z3794,Z7806,Z164⟩,⟨(R u88 Z1240 88),(R (R (R Z4875 u38 38) u72 72) u102 102),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u45 Z2297 45),(R (R Z5620 u38 38) u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2968,Z6606,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z447 65),(R Z4046 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1426 28),(R Z5316 u96 96),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u49 Z2500 49),(R Z5732 u96 96),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u44 Z3055 44),(R Z6847 u64 64),(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨Z776,Z4454,Z776,Z776⟩,⟨Z1712,Z5426,Z1712,Z1712⟩,⟨Z2659,Z5855,Z2659,Z2659⟩,⟨(R Z3314 u96 96),Z7085,(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3586,Z7529,(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1077 93),(R Z4812 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z2116 109),(R (R Z5553 u38 38) u102 102),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,Z6256,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z227 65),Z3825,(R Z7842 u64 64),(R u65 Z227 65)⟩,⟨Z1307,(R (R Z5199 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u109 Z2324 109),Z5651,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2989,Z6674,Z2989,Z2989⟩⟩,⟨⟨Z512,Z4250,Z512,Z512⟩,⟨(R u93 Z1488 93),Z5350,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2524 49),(R (R Z5755 u38 38) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3102 u92 92) u108 108),(R Z6883 u64 64),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z906,Z4506,Z906,Z906⟩,⟨(R u103 (R u99 Z1796 99) 103),Z5451,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨Z2678,Z5968,Z2678,Z2678⟩,⟨Z3339,(R Z7136 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R Z7565 u64 64),(R u65 Z66 65)⟩,⟨(R u88 Z1132 88),(R Z4833 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2183 u108 108),Z5580,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u88 Z2876 88),Z6372,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨(R Z1356 u92 92),Z5243,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2383 45),(R (R Z5673 u38 38) u102 102),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3011,Z6728,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z545 76),Z4314,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u29 Z1504 29),(R Z5372 u96 96),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2555 113),Z5788,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3205,Z6963,Z3205,Z3205⟩⟩,⟨⟨Z934,Z4579,Z934,Z934⟩,⟨(R u44 Z1835 44),(R (R Z5476 u38 38) u102 102),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2743,(R Z6026 u64 64),Z2743,Z2743⟩,⟨Z3392,Z7207,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,Z7742,(R u65 Z117 65)⟩,⟨(R Z1172 u24 24),(R (R Z4854 u72 72) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u99 Z2235 99),(R (R (R Z5599 u38 38) u96 96) u102 102),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u113 Z2921 113),Z6432,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u103 Z345 103),(R Z3989 u72 72),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1404,(R (R Z5278 u38 38) u102 102),Z1404,Z1404⟩,⟨(R (R Z2459 u16 16) u64 64),Z5701,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3034,Z6796,Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4382,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1564 29),Z5400,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2612 113),(R (R Z5811 u38 38) u102 102),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3259,Z7039,Z3259,Z3259⟩⟩,⟨⟨Z985,(R (R Z4619 u38 38) u102 102),Z985,Z985⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5501,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2781 u102 102),Z6106,(R Z2781 u102 102),(R Z2781 u102 102)⟩,⟨Z3455,Z7307,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3525,(R Z7394 u64 64),(R u1 Z14 1)⟩,⟨(R u88 Z1027 88),(R Z4789 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2055 u39 39),Z5528,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2821 103),Z6204,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u76 Z175 76),Z3800,(R Z7811 u64 64),(R u76 Z175 76)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u96 96),(R Z4886 u72 72),(R (R u88 (R Z1252 u72 72) 88) u96 96),(R (R u88 (R Z1252 u72 72) 88) u96 96)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5624 u38 38) u102 102),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2973,Z6616,Z2973,Z2973⟩⟩,⟨⟨(R u14 Z465 14),Z4202,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u28 (R Z1438 u12 12) 28),Z5328,(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u113 Z2507 113),(R Z5736 u96 96),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u44 (R u28 Z3062 28) 44),Z6860,(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4466,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1735 u38 38),Z5430,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,Z5864,Z2665,Z2665⟩,⟨Z3318,Z7093,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3595,Z7542,(R u1 Z38 1)⟩,⟨Z1091,(R (R (R Z4817 u38 38) u72 72) u102 102),Z1091,Z1091⟩,⟨(R Z2133 u97 97),(R (R Z5557 u38 38) u102 102),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2862 u24 24) u64 64),Z6274,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨Z247,Z3842,(R Z7847 u64 64),Z247⟩,⟨(R u28 Z1321 28),Z5212,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2329,(R Z5658 u96 96),Z2329,Z2329⟩,⟨Z2993,Z6682,Z2993,Z2993⟩⟩,⟨⟨Z530,Z4266,Z530,Z530⟩,⟨(R u93 Z1492 93),Z5356,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R (R Z5759 u38 38) u102 102),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6909,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z921,(R (R (R Z4518 u38 38) u96 96) u102 102),Z921,Z921⟩,⟨(R u99 Z1800 99),(R Z5460 u96 96),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R u49 Z2687 49),Z5980,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3352,(R Z7151 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R Z7596 u64 64),(R u65 Z70 65)⟩,⟨(R u88 Z1136 88),(R Z4837 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2187,Z5584,Z2187,Z2187⟩,⟨Z2880,Z6384,Z2880,Z2880⟩⟩,⟨⟨Z308,Z3875,Z308,Z308⟩,⟨Z1360,(R (R Z5249 u38 38) u102 102),Z1360,Z1360⟩,⟨(R u45 Z2395 45),(R (R Z5677 u38 38) u102 102),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3018,Z6740,Z3018,Z3018⟩⟩,⟨⟨Z550,(R (R Z4333 u38 38) u102 102),Z550,Z550⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5378,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2574,(R (R Z5799 u38 38) u102 102),Z2574,Z2574⟩,⟨Z3209,Z7010,Z3209,Z3209⟩⟩,⟨⟨Z955,(R (R Z4598 u38 38) u102 102),Z955,Z955⟩,⟨(R u99 Z1845 99),(R (R Z5480 u38 38) u102 102),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2752,Z6052,Z2752,Z2752⟩,⟨Z3412,Z7217,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3761,(R Z7747 u64 64),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u88 Z1179 88),(R Z4861 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u44 Z2245 44),(R Z5605 u96 96),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u113 Z2934 113),(R Z6448 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z357,(R Z4002 u72 72),Z357,Z357⟩,⟨(R Z1408 u92 92),(R (R Z5282 u38 38) u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u80 Z2476 80),(R (R (R Z5708 u38 38) u96 96) u102 102),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3041,Z6803,Z3041,Z3041⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4402,(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1568 29),Z5409,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2616 113),(R (R Z5815 u38 38) u102 102),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3291,Z7049,Z3291,Z3291⟩⟩,⟨⟨(R u28 Z991 28),Z4682,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z5506,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,⟨(R Z2786 u102 102),Z6120,(R Z2786 u102 102),(R Z2786 u102 102)⟩,⟨Z3462,Z7316,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7496,(R u65 Z21 65)⟩,⟨(R Z1039 u92 92),(R Z4796 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2073,(R Z5532 u96 96),Z2073,Z2073⟩,⟨Z2828,Z6216,Z2828,Z2828⟩⟩,⟨⟨Z183,Z3814,(R Z7817 u64 64),Z183⟩,⟨Z1278,(R Z4895 u72 72),Z1278,Z1278⟩,⟨(R u109 Z2316 109),Z5637,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2979,(R Z6628 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4218 u38 38) u102 102),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1473 29),Z5339,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2512 113),(R Z5742 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u44 (R u28 Z3072 28) 44),Z6870,(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4479 u38 38) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,Z5438,Z1753,Z1753⟩,⟨Z2670,Z5870,Z2670,Z2670⟩,⟨Z3323,Z7101,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z7552,(R u1 Z42 1)⟩,⟨(R Z1116 u24 24),(R Z4823 u72 72),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z2151 44),Z5569,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6290 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z3849,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1341,Z5223,Z1341,Z1341⟩,⟨(R u45 Z2335 45),(R Z5662 u96 96),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2997,Z6696,Z2997,Z2997⟩⟩,⟨⟨(R Z535 u12 12),(R (R Z4278 u38 38) u102 102),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u93 Z1496 93),Z5360,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),Z5775,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6946,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z926,(R Z4534 u96 96),Z926,Z926⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5466,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2708 113),Z6000,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3359,Z7165,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3725,Z7609,(R u1 Z89 1)⟩,⟨Z1148,(R Z4842 u72 72),Z1148,Z1148⟩,⟨(R u44 Z2193 44),(R (R Z5589 u38 38) u102 102),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u88 Z2884 88),(R Z6398 u64 64),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R Z323 u39 39),Z3881,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u28 Z1370 28),(R (R (R Z5259 u38 38) u96 96) u102 102),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u109 Z2411 109),Z5690,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3024,Z6750,Z3024,Z3024⟩⟩,⟨⟨Z564,Z4358,Z564,Z564⟩,⟨(R u93 Z1533 93),(R (R Z5383 u38 38) u102 102),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2579 49),(R (R Z5803 u38 38) u102 102),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R Z3235 u64 64),Z7014,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z962,(R (R Z4606 u38 38) u102 102),Z962,Z962⟩,⟨(R u99 Z1851 99),Z5491,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R Z2760 u38 38),Z6080,(R Z2760 u38 38),(R Z2760 u38 38)⟩,⟨Z3420,Z7249,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7761,Z141⟩,⟨(R u88 Z1183 88),(R Z4866 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u44 Z2253 44),Z5611,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2947,Z6550,Z2947,Z2947⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4013 u38 38) u72 72) u102 102),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1412,Z5296,Z1412,Z1412⟩,⟨(R u49 Z2490 49),(R Z5715 u96 96),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3045,Z6812,Z3045,Z3045⟩⟩,⟨⟨Z742,Z4422,Z742,Z742⟩,⟨(R u93 Z1592 93),Z5413,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2646,Z5843,Z2646,Z2646⟩,⟨Z3296,Z7058,Z3296,Z3296⟩⟩,⟨⟨(R u28 Z998 28),Z4714,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u103 Z2019 103),(R (R Z5512 u38 38) u102 102),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2796,Z6146,Z2796,Z2796⟩,⟨Z3489,Z7326,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3560,Z7523,(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),(R Z4806 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u45 Z2089 45),(R Z5540 u96 96),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2832 103),(R Z6230 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z195 1),Z3820,(R Z7836 u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1292 93),(R Z4901 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2320 109),Z5644,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2985,Z6664,Z2985,Z2985⟩⟩,⟨⟨(R u76 Z500 76),Z4238,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1484 93),(R (R Z5343 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2519 113),(R Z5746 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3089,Z6876,Z3089,Z3089⟩⟩,⟨⟨Z883,Z4498,Z883,Z883⟩,⟨(R (R Z1760 u97 97) u102 102),Z5444,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2674,Z5958,Z2674,Z2674⟩,⟨Z3327,(R Z7106 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7556 u64 64),(R u65 Z62 65)⟩,⟨(R Z1121 u24 24),(R (R Z4827 u72 72) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z2171,Z5574,Z2171,Z2171⟩,⟨(R u88 Z2870 88),Z6362,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3854,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1351,Z5235,Z1351,Z1351⟩,⟨(R u109 Z2358 109),Z5668,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3004,(R Z6712 u64 64),Z3004,Z3004⟩⟩,⟨⟨(R u76 Z541 76),Z4299,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1500,(R Z5366 u96 96),Z1500,Z1500⟩,⟨(R u113 Z2551 113),Z5783,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3183,Z6956,Z3183,Z3183⟩⟩,⟨⟨Z930,(R Z4550 u96 96),Z930,Z930⟩,⟨Z1831,Z5471,Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z6012,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3382,Z7180,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3732,(R Z7622 u64 64),(R u1 Z100 1)⟩,⟨Z1167,(R Z4847 u72 72),Z1167,Z1167⟩,⟨(R u99 Z2230 99),Z5595,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z2893,Z6420,Z2893,Z2893⟩⟩,⟨⟨(R u103 Z341 103),Z3886,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1400,Z5273,Z1400,Z1400⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5697,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3030,Z6771,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4374,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1554 29),(R (R Z5388 u38 38) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2602 113),(R (R Z5807 u38 38) u102 102),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3244,(R Z7026 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z979,(R (R Z4614 u38 38) u102 102),Z979,Z979⟩,⟨Z1860,Z5496,Z1860,Z1860⟩,⟨Z2771,Z6092,Z2771,Z2771⟩,⟨Z3428,(R Z7271 u64 64),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z154,Z3773,(R Z7768 u64 64),Z154⟩,⟨Z1200,(R (R (R Z4871 u38 38) u72 72) u102 102),Z1200,Z1200⟩,⟨(R u44 (R Z2265 u12 12) 44),Z5615,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨Z2959,Z6564,Z2959,Z2959⟩⟩,⟨⟨(R u1 Z408 1),(R Z4030 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 Z1418 28),Z5306,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2494 49),(R (R (R Z5721 u38 38) u96 96) u102 102),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3049,Z6840,Z3049,Z3049⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4435 u38 38) u102 102),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5418,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨Z2651,Z5848,Z2651,Z2651⟩,⟨Z3304,Z7064,Z3304,Z3304⟩⟩,⟨⟨Z1005,Z4730,Z1005,Z1005⟩,⟨(R u103 Z2027 103),Z5519,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2810 u39 39),Z6164,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3498,Z7371,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37257 ok37257)
