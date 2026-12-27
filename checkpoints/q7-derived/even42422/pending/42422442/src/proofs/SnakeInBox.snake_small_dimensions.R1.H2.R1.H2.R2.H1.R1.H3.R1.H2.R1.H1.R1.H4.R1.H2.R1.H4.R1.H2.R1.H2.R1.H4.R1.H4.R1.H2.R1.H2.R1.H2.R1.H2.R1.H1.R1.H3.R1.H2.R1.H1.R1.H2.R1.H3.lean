import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s31009 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 972878680488017976) (lf 57349)) (node (lf 6510092305) (lf 8264916047727113371672) (lf 6510092305) (lf 6510092305)) (node (lf 614467) (lf 698139315632504846) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 6789041407241773760524) (lf 1990885) (lf 1990885))) (node (node (lf 4899086345) (lf 13087408144) (lf 1153049061244076102) (lf 4899086345)) (node (lf 103915460010125) (lf 11543740460) (lf 103915460010125) (lf 103915460010125)) (node (lf 119310502109321) (lf 91269867634726) (lf 119310502109321) (lf 119310502109321)) (node (lf 13429788191944845590604) (lf 9003074034455920082956) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 783705509597364358) (lf 17047249022) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002839869819446395028) (lf 7527091331768779194412) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1089988771729391762) (lf 129752774836304) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1112522164304265398) (lf 6789140491931134230550) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145171) (lf 6715317483540607893520) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 9371954905720602493000) (lf 516147) (lf 516147)) (node (lf 778333) (lf 8559955857719852957704) (lf 778333) (lf 778333)) (node (lf 3260685) (lf 9076689887159191650340) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3359063) (lf 9003074058645175894072) (lf 1335435)) (node (lf 1026915284114751620) (lf 95667980976156) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571875973) (lf 747682760227078164) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 6125057699778824273932) (lf 7047258181) (lf 7047258181))) (node (node (lf 1138699) (lf 963877532842246168) (lf 1108019656671526992) (lf 1138699)) (node (lf 16040452239) (lf 12080283700) (lf 16040452239) (lf 16040452239)) (node (lf 44535388921925) (lf 891813891691561016) (lf 44535388921925) (lf 44535388921925)) (node (lf 1958063) (lf 6789149494732342476814) (lf 1958063) (lf 1958063))) (node (node (lf 79724123619464) (lf 864791194952532022) (lf 79724123619464) (lf 79724123619464)) (node (lf 135802102669491) (lf 9371765740242601426990) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426915254295) (lf 140754334449752) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 8560172038198548529174) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1677893641) (lf 9664364560) (lf 1677893641) (lf 1677893641)) (node (lf 1466523) (lf 738675560167014408) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 747672310303211528) (lf 1827019) (lf 1827019)) (node (lf 3473693) (lf 8781695104366632828964) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3228003) (lf 1098986069003206724) (lf 13221568645)) (node (lf 7046897703) (lf 9371720694350722990108) (lf 7046897703) (lf 7046897703)) (node (lf 15503777927) (lf 1130531059885998102) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 8707610877302113878028) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 11543273516) (lf 9076861061328427384936) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 117660629778496) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 107762542051396) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 6125057704176870785044) (lf 16577896691) (lf 16577896691))) (node (node (lf 83417800140907063963435012) (lf 918844280247222339) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 8265042163909842763828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191327264458147414166) (lf 1130538762238869612) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457101795695841518534718) (lf 7231871364596804927524) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 119309428007061) (lf 8265006115321614434320) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 1130531058946473992) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 7969876220142187741192) (lf 6241820701) (lf 6241820701)) (node (lf 3457325) (lf 1153029267886997542) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3441021) (lf 9076897070334237114436) (lf 4764917767)) (node (lf 59926403915789) (lf 9371864809538799108124) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333745221) (lf 137999715794980) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 9002893890470824935436) (lf 16577781959) (lf 16577781959))) (node (node (lf 7526974222789667537028) (lf 13691805772) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 15033172052) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130856783495310) (lf 138001997496390) (lf 130856783495310) (lf 130856783495310)) (node (lf 16443654324) (lf 7969876226739257507860) (lf 16443654324) (lf 16443654324))) (node (node (lf 810733705035423876) (lf 123151745450051) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 3825639449) (lf 8265042170506912530496) (lf 3825639449) (lf 3825639449)) (node (lf 48933972287513) (lf 8559919828922833928200) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195139) (lf 9002839860469435924516) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 7379400274593406222360) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 1130504670935449612) (lf 12819292335) (lf 12819292335)) (node (lf 2089183) (lf 1107960283043332104) (lf 2089183) (lf 2089183)) (node (lf 3375425) (lf 9076861025044543668262) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3391821) (lf 1098979471933440056) (lf 155659)) (node (lf 303139) (lf 864774696976515096) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1130504671069667342) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 6124985642184786214924) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499207) (lf 79170474893328) (lf 1062968266563715152) (lf 110510650499207)) (node (lf 61026049810471) (lf 105564793733166) (lf 61026049810471) (lf 61026049810471)) (node (lf 972888033719779464) (lf 1044926383417786406) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906676941) (lf 6051207674188580175886) (lf 15906676941) (lf 15906676941))) (node (node (lf 44531361898509) (lf 918841537910636588) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339772698647) (lf 8265042159511796252716) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135043605) (lf 135250333057104) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913337) (lf 7969732112650693017622) (lf 7986913337) (lf 7986913337))) (node (node (lf 963870386017198226) (lf 702640712344371216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 352283) (lf 1008918475039309900) (lf 352283) (lf 352283)) (node (lf 778323) (lf 7969669054559328321544) (lf 778323) (lf 778323)) (node (lf 3244303) (lf 1062939679261327396) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3277145) (lf 1153055657374416952) (lf 1089541)) (node (lf 3691372583) (lf 109961632350236) (lf 3691372583) (lf 3691372583)) (node (lf 1026930679425286276) (lf 137998642053140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 738667310071709708) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 13087506460) (lf 8781695132953935151192) (lf 9597722763)) (node (lf 12953444525) (lf 139650057355316) (lf 12953444525) (lf 12953444525)) (node (lf 59928820162573) (lf 138001057972280) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960233) (lf 1153022669206519822) (lf 16040960233) (lf 16040960233))) (node (node (lf 14161191059) (lf 900827140743299136) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 918829987132964910) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 1130534363923857512) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056435) (lf 1153030366324899862) (lf 2056435) (lf 2056435))) (node (node (lf 3825410057) (lf 139647641436176) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150015983770) (lf 1130504670667014152) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056403) (lf 9002758780282980319240) (lf 2056403) (lf 2056403)) (node (lf 3211553) (lf 9076861023945032040484) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 8707836088069808390212) (lf 11074183301)) (node (lf 7046733833) (lf 8264952078723155656732) (lf 7046733833) (lf 7046733833)) (node (lf 48933166964805) (lf 140754333909014) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 7305739392490930634764) (lf 7986864231) (lf 7986864231))) (node (node (lf 86321394720907) (lf 12080930868) (lf 1153056760107286632) (lf 86321394720907)) (node (lf 12282388627) (lf 112163608428616) (lf 12282388627) (lf 12282388627)) (node (lf 1062962225558880396) (lf 1130522266879852612) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 738671708118220820) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 963880284506996808) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772813337) (lf 9371864822732938641460) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798001593970114710) (lf 140753863868443) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099734106334) (lf 8560036937906308562980) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 972878684850667668) (lf 8265042144118633463824) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12684992669) (lf 1098963530357309448) (lf 12684992669) (lf 12684992669)) (node (lf 15101305037) (lf 9076680864566774104072) (lf 15101305037) (lf 15101305037)) (node (lf 3457327) (lf 1153030367398641702) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3359103) (lf 1044943972181082182) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 963856090486456348) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852041) (lf 1062939682415673380) (lf 48933703852041) (lf 48933703852041)) (node (lf 860233) (lf 1044912086343876620) (lf 860233) (lf 860233))) (node (node (lf 7527046286980976582788) (lf 14362001443) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 134702591025331) (lf 14362312790) (lf 134702591025331) (lf 134702591025331)) (node (lf 53331750395921) (lf 1044943975603830854) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 1153029266679037972) (lf 2023543) (lf 2023543))) (node (node (lf 47832446984211) (lf 117656066375747) (lf 47832446984211) (lf 47832446984211)) (node (lf 466969) (lf 105561438453824) (lf 466969) (lf 466969)) (node (lf 6510288921) (lf 1152998479547695112) (lf 6510288921) (lf 6510288921)) (node (lf 3326211) (lf 882795692287361060) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873428) (lf 95667712540696) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 1130512367516958732) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 8781623031379431981064) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506497) (lf 7305793459875714990136) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 8707836081472738623544) (lf 1204357)) (node (lf 1400995) (lf 900803493995544600) (lf 1400995) (lf 1400995)) (node (lf 46734412128261) (lf 972862741193359374) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 8559955859918876213260) (lf 1925315) (lf 1925315))) (node (node (lf 110511187370117) (lf 734172511369134104) (lf 140751984590928) (lf 110511187370117)) (node (lf 11142328842320922066958) (lf 117659421818926) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044953874296242312) (lf 1130534359494672422) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1957999) (lf 7305649321597894688782) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 864790095440904244) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 9371864818334892130348) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974708232082422267924) (lf 1044953871208480856) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7852597337) (lf 7969741119849947774998) (lf 7852597337) (lf 7852597337))) (node (node (lf 1253401) (lf 9371648630159615164432) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 9371954913417183887446) (lf 1548459) (lf 1548459)) (node (lf 614427) (lf 6789140484234552836104) (lf 614427) (lf 614427)) (node (lf 3195157) (lf 140748494864420) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 8560181070686570725444) (lf 4630585349)) (node (lf 1035927981531652258) (lf 123155772080156) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027664485213765386246) (lf 1130531059751780372) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241445) (lf 8781388846397831544844) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 918820090991370268) (lf 8781713147352444665944) (lf 13624270987)) (node (lf 1581231) (lf 12214501430) (lf 1581231) (lf 1581231)) (node (lf 100344827885064449117683724) (lf 1062950677531951160) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958121) (lf 9002983963562884136974) (lf 1958121) (lf 1958121))) (node (node (lf 1220629) (lf 105558753960000) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 7084369478396991160372) (lf 135801968418967) (lf 135801968418967)) (node (lf 122610110881991) (lf 1130538761970434152) (lf 122610110881991) (lf 122610110881991)) (node (lf 14020088513050675216444) (lf 9002983967960930648086) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 84122774184073) (lf 7084360451406527102992) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 891787497707888648) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956932425629850) (lf 828737103596027912) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3227943) (lf 828753596270444582) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1153040265016705092) (lf 1006706695)) (node (lf 3154485291) (lf 7527136358968959959068) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 828752501791981604) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 8707691942095406694412) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720901) (lf 12885426211) (lf 1153056760912593012) (lf 86321394720901)) (node (lf 31339638579237) (lf 13422788680) (lf 31339638579237) (lf 31339638579237)) (node (lf 13624729743) (lf 1130533261996294212) (lf 13624729743) (lf 13624729743)) (node (lf 68727329415221) (lf 9002749779680795328532) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516339658901) (lf 112161125466188) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825655833) (lf 7896071254737473241142) (lf 3825655833) (lf 3825655833)) (node (lf 48934106603545) (lf 5460866824533992112136) (lf 48934106603545) (lf 48934106603545)) (node (lf 9408965512754617893054) (lf 1153012775078117412) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 221203) (lf 918813497142902800) (lf 221203) (lf 221203)) (node (lf 4362592303) (lf 140747891343368) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 8560181037701221892104) (lf 6510338135) (lf 6510338135)) (node (lf 3522869) (lf 8560262118987189125158) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13355835527) (lf 3473791) (lf 140750776565830) (lf 13355835527)) (node (lf 11611234445) (lf 98967589650476) (lf 11611234445) (lf 11611234445)) (node (lf 99135754527527676485861384) (lf 1107975678689460260) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449976939) (lf 8707836057283482812428) (lf 7449976939) (lf 7449976939))) (node (node (lf 9961448974183116652550) (lf 15033720928) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702859493557) (lf 17046683772) (lf 134702859493557) (lf 134702859493557)) (node (lf 1513254010118275088) (lf 1130534361642156102) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 69826975031351) (lf 1098959680724140052) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84023517546404981246148614) (lf 5756068777307456864272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288703129) (lf 9371954901322555981888) (lf 106115288703129) (lf 106115288703129)) (node (lf 119311441666201) (lf 1152999579059339272) (lf 119311441666201) (lf 119311441666201)) (node (lf 3178761) (lf 9002893903664964468772) (lf 3178761) (lf 3178761))) (node (node (lf 4362313753) (lf 109961363914776) (lf 4362313753) (lf 4362313753)) (node (lf 17248559295) (lf 1044920335097200652) (lf 17248559295) (lf 17248559295)) (node (lf 123709958095064) (lf 9003056017858387312648) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195205) (lf 8707746009480191049784) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 8707908139066776682552) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1008889885857841176) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681115941660810297348) (lf 1130534357884059662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 6789077436038792790028) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900799099506311300) (lf 13087473688) (lf 140753058463824) (lf 900799099506311300)) (node (lf 11745452175) (lf 100067638165556) (lf 11745452175) (lf 11745452175)) (node (lf 13758980235) (lf 140748629696550) (lf 13758980235) (lf 13758980235)) (node (lf 1958123) (lf 8707601871202370748430) (lf 1958123) (lf 1958123))) (node (node (lf 79724190736521) (lf 98966985932852) (lf 79724190736521) (lf 79724190736521)) (node (lf 93696104703966975552176150) (lf 1008900882853265452) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106587159) (lf 1130534362850115672) (lf 48934106587159) (lf 48934106587159)) (node (lf 1693418338862825528) (lf 8707691947592964833302) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1677910025) (lf 100065222246416) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 698136016694919176) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 8707601867903835865096) (lf 1810635) (lf 1810635)) (node (lf 3277079) (lf 9002983975657512042532) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 1153030369411907652) (lf 4630814725)) (node (lf 3825524773) (lf 6715389547731715719196) (lf 3825524773) (lf 3825524773)) (node (lf 15503794375) (lf 738675561106538518) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 6789149493632830849036) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 1008895937198424092) (lf 1153052360986968152) (lf 24740957921293)) (node (lf 1417361) (lf 139650191573046) (lf 1417361) (lf 1417361)) (node (lf 130305886871749) (lf 140754334187576) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105581) (lf 7969669061156398088212) (lf 2105581) (lf 2105581))) (node (node (lf 46731190542357) (lf 105564056027200) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 864790090139303988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 1099008059235991579) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544902529118) (lf 9076861016248450646038) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 119307280507017) (lf 810727106085814288) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 972852292208517128) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 9002839845076273135624) (lf 8389402717) (lf 8389402717)) (node (lf 3457321) (lf 1153022670817132582) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 1153049061109858372) (lf 1543626759)) (node (lf 15771984011) (lf 864776898684125212) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 1130512369127571492) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 882782498147827724) (lf 15638257831) (lf 15638257831))) (node (node (lf 95118293049477) (lf 13422362659) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 123158993305676) (lf 64325255864341) (lf 64325255864341)) (node (lf 130856783528134) (lf 1107993270875504708) (lf 130856783528134) (lf 130856783528134)) (node (lf 68727329300533) (lf 7969822183543728963604) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 702645114753925252) (lf 112161125793868) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953542169) (lf 918834385179476022) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 6789032397843495747592) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 7969822192339821985828) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 1143993478646038544) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 738675560435449868) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 972852292208951304) (lf 1843423) (lf 1843423)) (node (lf 3440955) (lf 1153040263003439142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 878287698908119056) (lf 1153040265150922822) (lf 1122313)) (node (lf 11611185293) (lf 112161729380396) (lf 11611185293) (lf 11611185293)) (node (lf 128107668906183) (lf 1130504672680280102) (lf 128107668906183) (lf 128107668906183)) (node (lf 9224444023324234301610) (lf 1153040261258608652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956871) (lf 1015875) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 7527082324569524437036) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 140754334302278) (lf 5839167571) (lf 5839167571)) (node (lf 140204310192311) (lf 8707908119275567382548) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 118207768879251) (lf 684626313834856464) (lf 118207768879251) (lf 118207768879251)) (node (lf 105565532897432) (lf 963880277192114248) (lf 105565532897432) (lf 105565532897432)) (node (lf 123159866687640) (lf 6789068426640514777096) (lf 123159866687640) (lf 123159866687640)) (node (lf 3326217) (lf 7969885242734605287460) (lf 3326217) (lf 3326217))) (node (node (lf 6510092317) (lf 123155503644696) (lf 6510092317) (lf 6510092317)) (node (lf 17248559289) (lf 1107970729880502284) (lf 17248559289) (lf 17248559289)) (node (lf 843877) (lf 1153051256106614792) (lf 843877) (lf 843877)) (node (lf 3162439) (lf 7969885253729721565240) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 1044936275599687736) (lf 90117)) (node (lf 1297071878934036496) (lf 7084360455804573614104) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 680003) (lf 738675560569667598) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 1152999579327774732) (lf 1876163) (lf 1876163))) (node (node (lf 4899151881) (lf 878296495001272336) (lf 9076861042636729712710) (lf 4899151881)) (node (lf 130303739076749) (lf 139649520484396) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595131529) (lf 137999850012710) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429720636300764741676) (lf 9076861010750892507148) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1187857) (lf 864785697394393132) (lf 1187857) (lf 1187857)) (node (lf 9002857884217955877012) (lf 8264961094718503436332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 138004547862608) (lf 64327403610181) (lf 64327403610181)) (node (lf 1144050110474928310) (lf 7231862349700968775702) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782145159) (lf 7084252365015470014480) (lf 118209782145159) (lf 118209782145159)) (node (lf 516139) (lf 1008918473160163404) (lf 516139) (lf 516139)) (node (lf 761939) (lf 8707529810309797806088) (lf 761939) (lf 761939)) (node (lf 3326221) (lf 1153030367264423972) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3408215) (lf 9076861034940148318264) (lf 1597579)) (node (lf 1026919682161262724) (lf 98966515908636) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1026932878649893058) (lf 882790749048438804) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7852630117) (lf 6789140486433576091660) (lf 7852630117) (lf 7852630117))) (node (node (lf 1006739467) (lf 83571205759000) (lf 140753863868496) (lf 1006739467)) (node (lf 96218744414351) (lf 117659824472116) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 1130512370469748792) (lf 59928551710789) (lf 59928551710789)) (node (lf 17114718443) (lf 1153012773601722382) (lf 17114718443) (lf 17114718443))) (node (node (lf 1204243) (lf 1144014371850010678) (lf 1204243) (lf 1204243)) (node (lf 105015777091751) (lf 8265006131814288850990) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426780905495) (lf 1062977065811017832) (lf 65426780905495) (lf 65426780905495)) (node (lf 1024123) (lf 8707745990788493377558) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 117657408552976) (lf 3825410069) (lf 3825410069)) (node (lf 2056371) (lf 747682759421771784) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 7969741112153366380552) (lf 2056415) (lf 2056415)) (node (lf 3490077) (lf 9003056033251550101540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 1107993268392165444) (lf 10000375941)) (node (lf 7046750217) (lf 6715398554930970476572) (lf 7046750217) (lf 7046750217)) (node (lf 8486466154191170060422) (lf 1062934734277804054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 9076545758776975998988) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000833945388945089052676) (lf 13087637548) (lf 1153051262549065832) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (node (lf 130306960629901) (lf 138001863278660) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 6789140490831622602772) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980732527781374738436) (lf 109956800512067) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 918833285667848244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 140754334613612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304358953199) (lf 7305658340891777351716) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 119309428007049) (lf 864770301614358544) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559197) (lf 1062934733338279944) (lf 12953559197) (lf 12953559197)) (node (lf 8389369933) (lf 8560172030501967134728) (lf 8389369933) (lf 8389369933)) (node (lf 3506477) (lf 891803991053746214) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4765048839) (lf 3473789) (lf 1153055658179723332) (lf 4765048839)) (node (lf 59927477723149) (lf 963856087936303132) (lf 59927477723149) (lf 59927477723149)) (node (lf 48933166948361) (lf 972867689868099620) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 1153029266142167052) (lf 16577781927) (lf 16577781927))) (node (node (lf 7527046280383705464964) (lf 1335380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593222676) (lf 1015892) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1071978770662473870) (lf 972886377069330459) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 134706416615604) (lf 8560172037099036901396) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 10939760724) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 8265060184905422045248) (lf 4362543129) (lf 4362543129)) (node (lf 5973385241) (lf 8707493781512778776584) (lf 5973385241) (lf 5973385241)) (node (lf 3219847) (lf 9076626836764408348708) (lf 3219847) (lf 3219847))) (node (node (lf 103914386137229) (lf 702645110390882328) (lf 103914386137229) (lf 103914386137229)) (node (lf 17114325175) (lf 882790748511567884) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 140746615816200) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 1153051258119880742) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 1107986671322398776) (lf 77978150488493595035746308)) (node (lf 319523) (lf 8265006119719660945432) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 882790748645785614) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 7231790286609372577804) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370119) (lf 1008913528579162128) (lf 1071975465952673872) (lf 110511187370119)) (node (lf 61026049777679) (lf 109962840309806) (lf 61026049777679) (lf 61026049777679)) (node (lf 1044945627757707400) (lf 1130531060959739942) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676909) (lf 6125057700878335901710) (lf 15906676909) (lf 15906676909))) (node (node (lf 1140973577) (lf 94568939749420) (lf 1140973577) (lf 1140973577)) (node (lf 65424767508519) (lf 918828887621337132) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632900) (lf 138005219033168) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986815065) (lf 8560027923010472411158) (lf 7986815065) (lf 7986815065))) (node (node (lf 7896026202252887867526) (lf 7895909104260166680592) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 1008923970718318676) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778315) (lf 8707538817509052563464) (lf 778315) (lf 778315)) (node (lf 3260687) (lf 1071946878650286116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 872488965) (lf 3359067) (lf 1153056756886061112) (lf 872488965)) (node (lf 3691307015) (lf 112160655638556) (lf 3691307015) (lf 3691307015)) (node (lf 1026932878448541828) (lf 972862741596012564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 7969732107153134878732) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 864780749122306076) (lf 9003056061838852423768) (lf 11476770955)) (node (lf 11745468561) (lf 105565330604086) (lf 11745468561) (lf 11745468561)) (node (lf 59928551661581) (lf 1130522266074546232) (lf 59928551661581) (lf 59928551661581)) (node (lf 17248936173) (lf 8707745986390446866446) (lf 17248936173) (lf 17248936173))) (node (node (lf 12013723795) (lf 918839888039215168) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8265060175009817395246) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 1099005862830047336) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056427) (lf 1062931982679932950) (lf 2056427) (lf 2056427))) (node (node (lf 5972893705) (lf 6420241635954756255760) (lf 5972893705) (lf 5972893705)) (node (lf 1548349) (lf 882780298318929928) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 1153012773199069192) (lf 1728667) (lf 1728667)) (node (lf 3277089) (lf 1153051257985663012) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 8781623064364780814404) (lf 13221666949)) (node (lf 7046897673) (lf 7527091322972686172188) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 747687708499165220) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 828739302619283468) (lf 7449927751) (lf 7449927751))) (node (node (lf 95117487743115) (lf 12080144436) (lf 9076870070726705397868) (lf 95117487743115)) (node (lf 16308953267) (lf 13422461000) (lf 16308953267) (lf 16308953267)) (node (lf 1062970472097464460) (lf 1044942876092203076) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224480056519836713138) (lf 7969732111551181389844) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 99516071190675) (lf 109959484866627) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825655861) (lf 1008905279020630068) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 140754334679156) (lf 1777753) (lf 1777753)) (node (lf 9445881521099734106302) (lf 8707610890496253411364) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 972878684850667656) (lf 918813494458548240) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 864795044384964764) (lf 1130537656016338952) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101304989) (lf 1153029265873731592) (lf 15101304989) (lf 15101304989)) (node (lf 3375413) (lf 972868784883367974) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355786375) (lf 3383707) (lf 1062958370958999622) (lf 13355786375)) (node (lf 90673421238057828838834188) (lf 9371909845535072895004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57729796874249) (lf 1071946881670430756) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1062926485121794060) (lf 15638257865) (lf 15638257865))) (node (node (lf 1171471) (lf 14362632278) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 139652339056726) (lf 99517816152213) (lf 99517816152213)) (node (lf 53331750363153) (lf 1130531063107223622) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800663) (lf 891794095449096212) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632912558071889926) (lf 1144031964036055126) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288719541) (lf 8265105220901695832128) (lf 106115288719541) (lf 106115288719541)) (node (lf 103971162662587912732344344) (lf 6051171642093026263048) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3449251) (lf 7969876235535350530084) (lf 3449251) (lf 3449251))) (node (node (lf 990895282651873420) (lf 98966247473176) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 85221547048972) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345490649) (lf 9002983960264349253640) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522881) (lf 882806687403638840) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 8781623057767711047736) (lf 1335429)) (node (lf 1466531) (lf 7896107267041817853976) (lf 1466531) (lf 1466531)) (node (lf 97926681115943860034904130) (lf 1044920335231418382) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925283) (lf 9002677717688710758412) (lf 1925283) (lf 1925283))) (node (node (lf 110511187435657) (lf 702645109250031640) (lf 1062977062656868432) (lf 110511187435657)) (node (lf 11142328850567594852366) (lf 123156980039726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1663051) (lf 1098969578946330662) (lf 1663051) (lf 1663051)) (node (lf 69826438324271) (lf 738668409583337486) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361882121) (lf 900827139937992756) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 963864884029325356) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726246480931749908) (lf 1130531064315183192) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852597305) (lf 1153012774138593302) (lf 7852597305) (lf 7852597305))) (node (node (lf 1677910037) (lf 94567664025616) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 1144037459111149664) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 738665111048454152) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3277077) (lf 8560262117887677497380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 8707755023276515573828) (lf 1409392645)) (node (lf 1035923583015338118) (lf 10469998620) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736542807803314182) (lf 1062934734143586324) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16443613413) (lf 9002749775282748817420) (lf 16443613413) (lf 16443613413))) (node (node (lf 7453250302387237781643) (lf 85767544659996) (lf 9003074076237361938520) (lf 7453250302387237781643)) (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (node (lf 100344827939109294114947084) (lf 1130533261190987832) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2105583) (lf 9076861011850404134926) (lf 2105583) (lf 2105583))) (node (node (lf 46730922074131) (lf 1008911876090232867) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642742935) (lf 7527091336166825705524) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 140753058881640) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050138345532) (lf 8707908120375079010326) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101715094462613) (lf 7527082309176361648144) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 1130512367248523272) (lf 8389140541) (lf 8389140541)) (node (lf 1810525) (lf 7969822176946659196936) (lf 1810525) (lf 1810525)) (node (lf 3309863) (lf 7969822193439333613606) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3449251) (lf 8707908145663846449220) (lf 1543577607)) (node (lf 11745468587) (lf 864776895999770652) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 1130504672546062372) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 9002839847275296391180) (lf 16040927463) (lf 16040927463))) (node (node (lf 95117487743109) (lf 12886237248) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579221) (lf 139651399532616) (lf 31339638579221) (lf 31339638579221)) (node (lf 14966907023) (lf 1130534361507938372) (lf 14966907023) (lf 14966907023)) (node (lf 8389566549) (lf 9076536755975767752724) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190661) (lf 112155823800387) (lf 99516071190661) (lf 99516071190661)) (node (lf 466999) (lf 8265006136212335362102) (lf 466999) (lf 466999)) (node (lf 6510288983) (lf 5534653800828964536328) (lf 6510288983) (lf 6510288983)) (node (lf 17249067233) (lf 7231952429390097743908) (lf 17249067233) (lf 17249067233))) (node (node (lf 1286299) (lf 9371864802941729341456) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 140754333794312) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 8707754990291166740488) (lf 8523620447) (lf 8523620447)) (node (lf 3359031) (lf 8707836071577133973542) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3506559) (lf 8560262136579375169606) (lf 11208417415)) (node (lf 15906218155) (lf 100067101294636) (lf 15906218155) (lf 15906218155)) (node (lf 119310502125765) (lf 140748495478820) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040960235) (lf 8781623033578455236620) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215997189231337482) (lf 15033172035) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 101716973625493) (lf 7527055302971760164908) (lf 101716973625493) (lf 101716973625493)) (node (lf 1513262256791060496) (lf 1130537660177088582) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 140204310421687) (lf 140747421122580) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256777044238889312262) (lf 83572547584016) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 105565532897460) (lf 1144019866925105216) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622395033) (lf 5534689829625983565832) (lf 123709622395033) (lf 123709622395033)) (node (lf 3211529) (lf 9076680879959936892964) (lf 3211529) (lf 3211529))) (node (node (lf 6509797401) (lf 112160387203096) (lf 6509797401) (lf 6509797401)) (node (lf 12953559225) (lf 1130531059214909452) (lf 12953559225) (lf 12953559225)) (node (lf 140752589668572) (lf 9076842994153359736840) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227973) (lf 9002893914660080746552) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 9003056044246666379320) (lf 1335431)) (node (lf 125906229502117) (lf 9371909843336049639448) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 1098963530759962638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 7231799293808627335180) (lf 1876069) (lf 1876069))) (node (node (lf 900803497552822404) (lf 900803493190197272) (lf 1099008059235991632) (lf 900803497552822404)) (node (lf 12819226791) (lf 105565196386356) (lf 12819226791) (lf 12819226791)) (node (lf 1925323) (lf 140754334040102) (lf 1925323) (lf 1925323)) (node (lf 1958119) (lf 9002749776382260445198) (lf 1958119) (lf 1958119))) (node (node (lf 9731956877) (lf 1008905279020490804) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 8264952088618760306734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775720983) (lf 1098997066737025112) (lf 52232775720983) (lf 52232775720983)) (node (lf 1693418338862694456) (lf 8781478923887937257494) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 5972893719) (lf 105562780467216) (lf 5972893719) (lf 5972893719)) (node (lf 1564827) (lf 1130481580922486792) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 9002749773083725561864) (lf 2056413) (lf 2056413)) (node (lf 3375389) (lf 9076770951952484466724) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 972885277557784644) (lf 9463472261)) (node (lf 2617548809) (lf 7084324429206577840156) (lf 2617548809) (lf 2617548809)) (node (lf 13490512007) (lf 747682760361295894) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 7231871351402665394188) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 85770229014556) (lf 9076897081329353392216) (lf 42333143965709)) (node (lf 1581201) (lf 109964048269376) (lf 1581201) (lf 1581201)) (node (lf 112713566560397) (lf 891820483057057819) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105577) (lf 8559964871516177481748) (lf 2105577) (lf 2105577))) (node (node (lf 46732801155093) (lf 105561438314560) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 8265006135112823734324) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 1099008061853302892) (lf 135804116164807) (lf 135804116164807)) (node (lf 14093884496544902529086) (lf 1153051257046138902) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 119309428007063) (lf 7527091316375616405520) (lf 119309428007063) (lf 119309428007063)) (node (lf 4094009373) (lf 972862740790706184) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 1153022668803866632) (lf 6510321693) (lf 6510321693)) (node (lf 3375405) (lf 7305793449980110340134) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3375485) (lf 8781713136357328388164) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 9371810766343270563868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852101) (lf 90165322481691) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 7969876222341210996748) (lf 16577847527) (lf 16577847527))) (node (node (lf 112710479093893) (lf 13422362691) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 13691224140) (lf 64324987297813) (lf 64324987297813)) (node (lf 122059348295822) (lf 1130538759554515012) (lf 122059348295822) (lf 122059348295822)) (node (lf 68727329169461) (lf 9002839851673342902292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733705035423890) (lf 112158508154947) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4362543157) (lf 8265105215404137693238) (lf 4362543157) (lf 4362543157)) (node (lf 6510288981) (lf 7231754255613330292744) (lf 6510288981) (lf 6510288981)) (node (lf 141304291655872) (lf 8560118002699601379364) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 1946329101) (lf 85772107743256) (lf 1946329101) (lf 1946329101)) (node (lf 12953575607) (lf 747682759690207244) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1044909887320621064) (lf 17114603743) (lf 17114603743)) (node (lf 3473723) (lf 8707908129171172032550) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1140924421) (lf 9663963152) (lf 8707908146763358076998) (lf 1140924421)) (node (lf 15906218149) (lf 11543412780) (lf 15906218149) (lf 15906218149)) (node (lf 119310502125705) (lf 882796796832153638) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613))) (node (node (lf 11745239183) (lf 1597564) (lf 11745239183) (lf 11745239183)) (node (lf 6936804533563976614036) (lf 8264952087519248678956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309215443) (lf 138003205521488) (lf 16309215443) (lf 16309215443)) (node (lf 1144050111280365782) (lf 1153049057888632852) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 100615582834823) (lf 85771570872336) (lf 100615582834823) (lf 100615582834823)) (node (lf 105565532881048) (lf 1008916274136907848) (lf 105565532881048) (lf 105565532881048)) (node (lf 119311374549144) (lf 7305577260705321746440) (lf 119311374549144) (lf 119311374549144)) (node (lf 3178765) (lf 8560181053094384680996) (lf 3178765) (lf 3178765))) (node (node (lf 4362280977) (lf 10201563160) (lf 4362280977) (lf 4362280977)) (node (lf 1153027620231151800) (lf 1130538755796418572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 106994141370981130044981282) (lf 1153052355618258952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 8560181064089500958776) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 1062950674377605176) (lf 155653)) (node (lf 1297089471120080912) (lf 7084369463003828371480) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 1614019) (lf 747682759824424974) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 5534689831825006821388) (lf 1876131) (lf 1876131))) (node (node (lf 79791760533807327459983364) (lf 810727102260609040) (lf 1153055658313941062) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 98967723868206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107668906121) (lf 972868789379727398) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726093) (lf 1153055654421626892) (lf 15906726093) (lf 15906726093))) (node (node (lf 9346855575561) (lf 864785690951942188) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424645268) (lf 8265006130714777223212) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 138004682096720) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986913385) (lf 7305649325995941199894) (lf 7986913385) (lf 7986913385))) (node (node (lf 819738705199775878) (lf 7379400270195359711248) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 516123) (lf 112158508220492) (lf 516123) (lf 516123)) (node (lf 761931) (lf 1153002877594271752) (lf 761931) (lf 761931)) (node (lf 3162383) (lf 972867685371740196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3424599) (lf 1153051259327840312) (lf 1335443)) (node (lf 8412526040113556504708) (lf 100066027552796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 891797948303196180) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315693637) (lf 7231862344203410636812) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 10940022812) (lf 140753998102608) (lf 2885804043)) (node (lf 131403384938639) (lf 123157382692916) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928820162629) (lf 101160438923291) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 828740402130911246) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 900825489529700416) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091735) (lf 9371810776238875213870) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 1130533264412213352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 1153029266813255702) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 123154966773776) (lf 5972893717) (lf 5972893717)) (node (lf 2056363) (lf 1130494775062216712) (lf 2056363) (lf 2056363)) (node (lf 1826971) (lf 8560036922513145774088) (lf 1826971) (lf 1826971)) (node (lf 3522845) (lf 9076843009546522525732) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074117765) (lf 3244397) (lf 140750642348100) (lf 11074117765)) (node (lf 3825508361) (lf 7527055294175667142684) (lf 3825508361) (lf 3825508361)) (node (lf 1646665) (lf 1107970730551590934) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 1153012773467504652) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 11678277678) (lf 9076897090125446414440) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 12885917760) (lf 12148170899) (lf 12148170899)) (node (lf 1062970472097464516) (lf 972885277557686299) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662515) (lf 7231862348601457147924) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840614172431630340) (lf 109964249694280) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 8265060178308352278580) (lf 1515577) (lf 1515577)) (node (lf 9076770979996205891734) (lf 1108019659154571380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304358953151) (lf 747687703466000420) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 828746454143238280) (lf 900799095949033488) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12685058221) (lf 1130533257969762312) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 8707745983091911983112) (lf 6241755165) (lf 6241755165)) (node (lf 3359023) (lf 7969885243834116915238) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3506557) (lf 1153056757691367492) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 1008892084881096732) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259970569) (lf 1044925283906158628) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 8560181039900245147660) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046286980976582794) (lf 688195) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101716973740197) (lf 17046683732) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750395977) (lf 972886381565771846) (lf 53331750395977) (lf 53331750395977)) (node (lf 134706416615604) (lf 8707745989688981749780) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 47830433718291) (lf 8322187331) (lf 47830433718291) (lf 47830433718291)) (node (lf 532537) (lf 918839885421969472) (lf 532537) (lf 532537)) (node (lf 6510288969) (lf 9002641686692668473352) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 1153022670682914852) (lf 3227907) (lf 3227907))) (node (node (lf 846763051944411276) (lf 702645113075236888) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 1130511268005314572) (lf 17114325167) (lf 17114325167)) (node (lf 6510338129) (lf 8560262102494514708488) (lf 6510338129) (lf 6510338129)) (node (lf 3440961) (lf 9076897053841562697766) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 140749837041720) (lf 1106053)) (node (lf 1351843) (lf 864774699660869656) (lf 1351843) (lf 1351843)) (node (lf 1613893) (lf 1130511268139532302) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 666609716033650700) (lf 1892515) (lf 1892515))) (node (node (lf 84122371432581) (lf 107212048400400) (lf 1098997064119550032) (lf 84122371432581)) (node (lf 11142112669538808283150) (lf 112161863598126) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8560262138234951729288) (lf 1062940781927301158) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 6789140487533087719438) (lf 15906480301) (lf 15906480301))) (node (node (lf 44531361898505) (lf 864786796906020910) (lf 44531361898505) (lf 44531361898505)) (node (lf 65424767508503) (lf 8265060173910305767468) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762089264516544363790356) (lf 17181139024) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986815033) (lf 9076536757075279380502) (lf 7986815033) (lf 7986815033))) (node (node (lf 963870386017198214) (lf 8264843985735028801552) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1564861) (lf 123153624596564) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 1153003977105915912) (lf 680011) (lf 680011)) (node (lf 3326223) (lf 1098968476817162276) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 891820483728162884) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 10469670940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 1130522263658627092) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 8560027917512914272268) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 864776894858919964) (lf 9076843038133824847960) (lf 13624254603)) (node (lf 1433773) (lf 109963377180726) (lf 1433773) (lf 1433773)) (node (lf 100344827939109294114947140) (lf 1044936279022436408) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1958125) (lf 1044913185855504398) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 918839882200670272) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 9371909855430677545006) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 1130537662458789992) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020088513050675347548) (lf 140747555340310) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5973155865) (lf 6641602564839673528336) (lf 5973155865) (lf 5973155865)) (node (lf 4362575925) (lf 882790748243132424) (lf 4362575925) (lf 4362575925)) (node (lf 2056395) (lf 7231952413996934955016) (lf 2056395) (lf 2056395)) (node (lf 3309861) (lf 1153052357497307172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3252619) (lf 9002983993249698086980) (lf 13221798021)) (node (lf 1333122668064718884) (lf 7896026204447548293148) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 40136939708425) (lf 747687706351681572) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 7969822179145682452492) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293049483) (lf 13087703092) (lf 9076897092324469669996) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 117661166649416) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1062970472097415308) (lf 1130531062973005892) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 8560027921910960783380) (lf 2007157) (lf 2007157))) (node (node (lf 99516339626131) (lf 1144024269602144328) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362543159) (lf 1144013269855010868) (lf 4362543159) (lf 4362543159)) (node (lf 53332287348821) (lf 140754334695542) (lf 53332287348821) (lf 53332287348821)) (node (lf 9445881521099733975230) (lf 9002758795676143108132) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 972878684850651272) (lf 7896125277042280857616) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1564735) (lf 1107970729612066824) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 891787498379329544) (lf 14832738461) (lf 14832738461)) (node (lf 3391797) (lf 1044926379995037734) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10134610055) (lf 3408255) (lf 1098987168514834502) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 9371954881531346681884) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57730333745161) (lf 1098968476816801819) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638241481) (lf 1098955282677628940) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961448974183116652550) (lf 14362001475) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 15033401440) (lf 103916265447589) (lf 103916265447589)) (node (lf 1513262256791060552) (lf 1062958374113345606) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 8523800631) (lf 8560181044298291658772) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777027746147745798) (lf 123153624596547) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107974297) (lf 9371909865326282195008) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509769) (lf 6789041405042750504968) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 8560172045895129923620) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 100065759117336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 137998105182220) (lf 12953575609) (lf 12953575609)) (node (lf 141302345474265) (lf 1153040260990173192) (lf 141302345474265) (lf 141302345474265)) (node (lf 3547567) (lf 7969876246530466807864) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 9002983986652628320312) (lf 1597573)) (node (lf 1351717) (lf 918817892505059352) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1130531059349127182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 6051207673089068548108) (lf 1990851) (lf 1990851))) (node (node (lf 684626317392527492) (lf 10939990040) (lf 1099005860212703312) (lf 684626317392527492)) (node (lf 11142328850567594819598) (lf 11677958190) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1679563) (lf 1130537658029604902) (lf 1679563) (lf 1679563)) (node (lf 69826438291503) (lf 7969732108252646506510) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435957261) (lf 918833290969448500) (lf 5435957261) (lf 5435957261)) (node (lf 93694038668630720082395158) (lf 1008900880974118956) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400518164) (lf 1062968269717995608) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7852466233) (lf 7231952421693516349462) (lf 7852466233) (lf 7852466233))) (node (node (lf 13745439023113) (lf 95667175669776) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 698134917183275016) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 7969732104954111623176) (lf 1827037) (lf 1827037)) (node (lf 3162391) (lf 8707836070477622345764) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 9002902928456405270596) (lf 4630618117)) (node (lf 1035927981061849222) (lf 139648446742556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821732469624815622) (lf 1107970730417373204) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 9076536751577721241612) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 107212853379100) (lf 9076861052532334362712) (lf 1155085)) (node (lf 12953428113) (lf 123157516910646) (lf 12953428113) (lf 12953428113)) (node (lf 100344827939107644646129676) (lf 1130534360702631992) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17248919785) (lf 6051207677487115059220) (lf 17248919785) (lf 17248919785))) (node (node (lf 46731190509587) (lf 1008911880586788928) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802505322663) (lf 819754093865517108) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 140754334580840) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852565098911132447113276) (lf 9076843001849941131286) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 119307280507029) (lf 810727103401459728) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 85221278613512) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 8560117987306438590472) (lf 6510321749) (lf 6510321749)) (node (lf 3326247) (lf 8560118003799113007142) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3539321) (lf 9003056050843736145988) (lf 2617319431)) (node (lf 11611234443) (lf 7896071240443822080028) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745223) (lf 882795697320525860) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 9076626823570268815372) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339638464533) (lf 13690896460) (lf 31339638464533) (lf 31339638464533)) (node (lf 16040648847) (lf 1098986071620747332) (lf 16040648847) (lf 16040648847)) (node (lf 8389566517) (lf 1153011674492731412) (lf 8389566517) (lf 8389566517))) (node (node (lf 99516339626117) (lf 112163272949836) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655833) (lf 9371810780636921724982) (lf 3825655833) (lf 3825655833)) (node (lf 53332287348761) (lf 6051162634893771505672) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249067201) (lf 7305739405685070168100) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269907) (lf 79173159387152) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 1130481581190922252) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 9076689871766028861448) (lf 8523604055) (lf 8523604055)) (node (lf 3506487) (lf 8781623047872106397734) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 8781623065464292442182) (lf 13355901063)) (node (lf 95119232770189) (lf 105564659515436) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595147973) (lf 140754334023716) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 9002983962463372509196) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997189231337478) (lf 15033983072) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 134702591025317) (lf 8264925065921484406828) (lf 134702591025317) (lf 134702591025317)) (node (lf 1513262256791027728) (lf 1130538759688732742) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 135805995245751) (lf 8781623037976501747732) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777044238822162438) (lf 6346364587667236257808) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864792845495992472) (lf 918844280784126024) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123159866687688) (lf 6051198663690790535176) (lf 123159866687688) (lf 123159866687688)) (node (lf 3227913) (lf 1153029267752779812) (lf 3227913) (lf 3227913))) (node (node (lf 4362313745) (lf 10201235480) (lf 4362313745) (lf 4362313745)) (node (lf 141300197728441) (lf 1062934733606715404) (lf 141300197728441) (lf 141300197728441)) (node (lf 140752589668568) (lf 1153049057083326472) (lf 140752589668568) (lf 140752589668568)) (node (lf 3260741) (lf 1153029269094957112) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 9076843020541638803512) (lf 1597575)) (node (lf 810742502000967812) (lf 9371954879332323426328) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840344261) (lf 140754333843470) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315726437) (lf 7969669056758351577100) (lf 7315726437) (lf 7315726437))) (node (node (lf 900803498022609030) (lf 918817891968114712) (lf 1108015258624950352) (lf 900803498022609030)) (node (lf 11745419407) (lf 109963242962996) (lf 11745419407) (lf 11745419407)) (node (lf 1663115) (lf 882806692436803640) (lf 1663115) (lf 1663115)) (node (lf 2089199) (lf 9076536752677232869390) (lf 2089199) (lf 2089199))) (node (node (lf 9731956873) (lf 98966986260532) (lf 9731956873) (lf 9731956873)) (node (lf 101717107957927) (lf 7084369475098456277038) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 1130537661385048152) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872483031964266987576) (lf 1153022669743390742) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 31337759301641) (lf 109960827043856) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 698139315229851656) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 1153011673687425032) (lf 1810587) (lf 1810587)) (node (lf 3391773) (lf 1153040262869221412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10000343173) (lf 3539297) (lf 1044942872669454404) (lf 10000343173)) (node (lf 7046750245) (lf 7895981168451274506268) (lf 7046750245) (lf 7046750245)) (node (lf 15503909063) (lf 972862741730230294) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 747674509326467084) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 107212853706780) (lf 1153055659521900632) (lf 42334217707533)) (node (lf 105564794618000) (lf 112163071557696) (lf 105564794618000) (lf 105564794618000)) (node (lf 130306960629957) (lf 891820488761327684) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753462198504) (lf 8707538824106122330132) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 46731190509573) (lf 918844280247222307) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651925142) (lf 864790092823658548) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 1130537662727225452) (lf 135804116066455) (lf 135804116066455)) (node (lf 14093884496544902398014) (lf 9076897045045469675542) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101715094446217) (lf 819734305340571664) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 1130522262853320712) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 7305793433487435923464) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 882796791798988838) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3391869) (lf 9076861041537218084932) (lf 4764852231)) (node (lf 1417261) (lf 7527172387765978988572) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 90170356006948) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 8560172032700990390284) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552966797) (lf 13691543628) (lf 112711552966797) (lf 112711552966797)) (node (lf 93089501971846011145191444) (lf 139651667968076) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130855441318030) (lf 140750642962500) (lf 130855441318030) (lf 130855441318030)) (node (lf 16443654372) (lf 7305793440084505690132) (lf 16443654372) (lf 16443654372))) (node (node (lf 810731505810817156) (lf 117653516222499) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 9371954895824997842998) (lf 3825639449) (lf 3825639449)) (node (lf 53332287332377) (lf 7305541231908302716936) (lf 53332287332377) (lf 53332287332377)) (node (lf 3162371) (lf 8707691955289546227748) (lf 3162371) (lf 3162371))) (node (node (lf 4093878293) (lf 6346382606463792283672) (lf 4093878293) (lf 4093878293)) (node (lf 12953575599) (lf 1130494775330652172) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 1062924286098538504) (lf 1827031) (lf 1827031)) (node (lf 3506491) (lf 9003056034351061729318) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1677860873) (lf 10939924496) (lf 9003056051943247773766) (lf 1677860873)) (node (lf 12684992653) (lf 117659287601196) (lf 12684992653) (lf 12684992653)) (node (lf 128106595147913) (lf 1130511269750145062) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 9003056020057410568204) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 11745222795) (lf 17046986878) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759972) (lf 810742499248603180) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 127553751547984) (lf 14430134419) (lf 14430134419)) (node (lf 1144050111280365750) (lf 9076861015148939018260) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118207768879239) (lf 6420169578360718196752) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 8265105225299742343240) (lf 516157) (lf 516157)) (node (lf 1008925627905540248) (lf 666607517010395144) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195149) (lf 8707755005684329529380) (lf 3195149) (lf 3195149))) (node (node (lf 6509764625) (lf 139648178307096) (lf 6509764625) (lf 6509764625)) (node (lf 565315) (lf 140747891376140) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 1153055654153191432) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 9002902921859335503928) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 1071957873766563896) (lf 155655)) (node (lf 1297089473536000016) (lf 7527136356769936703512) (lf 1297089473536000016) (lf 1297089473536000016)) (node (lf 1630403) (lf 1130494775464869902) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 6051198665889813790732) (lf 1925351) (lf 1925351))) (node (node (lf 84122371432583) (lf 918841536031588368) (lf 1044953867785797712) (lf 84122371432583)) (node (lf 1433647) (lf 100067235512366) (lf 1433647) (lf 1433647)) (node (lf 1044953874296258756) (lf 1130522264866586662) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726061) (lf 6051198666989325418510) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973581) (lf 918828892922937388) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 64327403610133) (lf 138005084799056) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986913369) (lf 738672807629848598) (lf 7986913369) (lf 7986913369))) (node (node (lf 963853893275631750) (lf 7526974222785304559632) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 417835) (lf 1144026463994544204) (lf 417835) (lf 417835)) (node (lf 761883) (lf 6789077433839769534472) (lf 761883) (lf 761883)) (node (lf 3211535) (lf 1044925280483409956) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 9076897063737167347768) (lf 7158066364012550996100)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 85222083919892) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 7305649320498383061004) (lf 7852564549) (lf 7852564549))) (node (node (lf 5033287691) (lf 10469531676) (lf 8707908156658962727000) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 12080611380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388872717) (lf 101165472284728) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718383) (lf 8560117990604973473806) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 900825483422752832) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 7527172397661583638574) (lf 135802505339063) (lf 135802505339063)) (node (lf 103366625961301253300994070) (lf 1071984265065775208) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2089211) (lf 8560181045397803286550) (lf 2089211) (lf 2089211))) (node (node (lf 48929945329673) (lf 9664692240) (lf 48929945329673) (lf 48929945329673)) (node (lf 2056347) (lf 828747552714588168) (lf 2056347) (lf 2056347)) (node (lf 1728715) (lf 8707610875103090622472) (lf 1728715) (lf 1728715)) (node (lf 3178785) (lf 1153049058962374692) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221601413) (lf 3309933) (lf 8560262135479863541828) (lf 13221601413)) (node (lf 7046897701) (lf 7084360458003596869660) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453701) (lf 140747891458070) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 7231952416195958210572) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136398098436) (lf 13087653934) (lf 1153055660595642472) (lf 81000834017453136398098436)) (node (lf 16308936883) (lf 139650862661696) (lf 16308936883) (lf 16308936883)) (node (lf 990904631520952460) (lf 972885282054144068) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 7305649324896429572116) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980840616371656237060) (lf 963880282359513160) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825655861) (lf 918833288352202804) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 1130538762775740532) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204310388927) (lf 7969741127546529169444) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972861642219094152) (lf 7896107262643771342864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058205) (lf 1130534357481406472) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 9002893888271801679880) (lf 8389369885) (lf 8389369885)) (node (lf 3408175) (lf 8560181054193896308774) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3539325) (lf 972886377069412422) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 85770229153820) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57730333810761) (lf 1130531060825522212) (lf 57730333810761) (lf 57730333810761)) (node (lf 1908841) (lf 972854491232206860) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980775231620) (lf 1597524) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 123159664394326) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535388905489) (lf 1130522267014070342) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443539636) (lf 9002893894868871446548) (lf 16443539636) (lf 16443539636))) (node (node (lf 47832447000599) (lf 139648916504660) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543129) (lf 1008911876090396736) (lf 4362543129) (lf 4362543129)) (node (lf 53332287234073) (lf 9076428662987640897544) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 7305793448880598712356) (lf 3260675) (lf 3260675))) (node (node (lf 990878240020267148) (lf 94568200896536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1144019871287656622) (lf 891789696731144204) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 6510288977) (lf 8707836055084459556872) (lf 6510288977) (lf 6510288977)) (node (lf 3473729) (lf 1153055656166457382) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 8560262128882793775160) (lf 1138821)) (node (lf 1368227) (lf 7527172385566955733016) (lf 1368227) (lf 1368227)) (node (lf 46734412161093) (lf 137998239399950) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 7969660049559096819724) (lf 1990891) (lf 1990891))) (node (node (lf 110510650499205) (lf 1143993478645571600) (lf 1108004263508508752) (lf 110510650499205)) (node (lf 11142328850567594852390) (lf 11677630510) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044953874296258696) (lf 1130533259983028262) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1067481769849749676) (lf 7231862345302922264590) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 5435957263) (lf 819754099167117364) (lf 5435957263) (lf 5435957263)) (node (lf 30239992635415) (lf 918828890305691692) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400632852) (lf 17181925456) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7986683961) (lf 1153011674626949142) (lf 7986683961) (lf 7986683961))) (node (node (lf 963870385950048390) (lf 702640715028725776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548467) (lf 1008923972597448790) (lf 1548467) (lf 1548467)) (node (lf 679963) (lf 6125057697579801018376) (lf 679963) (lf 679963)) (node (lf 3178773) (lf 1107975676206120996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 7969885260326791331908) (lf 2483101701)) (node (lf 819750800901554310) (lf 117658213859356) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736550504451858498) (lf 1044920335634071572) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 8707601870102859120652) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 900805692213452828) (lf 1153049062452035672) (lf 11476787339)) (node (lf 12953444497) (lf 112162400469046) (lf 12953444497) (lf 12953444497)) (node (lf 100344237589254090412032012) (lf 1130531062167699512) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17248936169) (lf 8781623034677966864398) (lf 17248936169) (lf 17248936169))) (node (node (lf 7748434236364146507923) (lf 105564055699520) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 1008901982364893230) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441748119) (lf 1108013062084804712) (lf 119311441748119) (lf 119311441748119)) (node (lf 14020088513050675347516) (lf 8560262110191096102934) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 48932092846089) (lf 9371720687753653223440) (lf 48932092846089) (lf 48932092846089)) (node (lf 4362575917) (lf 1130511267736879112) (lf 4362575917) (lf 4362575917)) (node (lf 1663131) (lf 7305739390291907379208) (lf 1663131) (lf 1663131)) (node (lf 3162407) (lf 1153055656032239652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3408249) (lf 9076770969544670511172) (lf 1105927)) (node (lf 1333122668064702472) (lf 9371765730346996776988) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 48933703852103) (lf 1130494776941264932) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798663) (lf 8560117989505461846028) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479093899) (lf 12215148598) (lf 1153056760375722092) (lf 112710479093899)) (node (lf 1482805) (lf 123158724870216) (lf 1482805) (lf 1482805)) (node (lf 16040681671) (lf 1062957274601717828) (lf 16040681671) (lf 16040681671)) (node (lf 8389566579) (lf 8781388850795878055956) (lf 8389566579) (lf 8389566579))) (node (node (lf 86321931657349) (lf 112155823800355) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362543159) (lf 1008905280899776564) (lf 4362543159) (lf 4362543159)) (node (lf 5973401685) (lf 5239505895649074839560) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099197104318) (lf 9076545771971115532324) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 237595) (lf 8265060158517142978576) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 1130538755527983112) (lf 4362592311) (lf 4362592311)) (node (lf 123160135041180) (lf 7969885227341442498568) (lf 123160135041180) (lf 123160135041180)) (node (lf 3424565) (lf 140748629082150) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3441023) (lf 1107994367903793222) (lf 11208351879)) (node (lf 11611234469) (lf 95669054717996) (lf 11611234469) (lf 11611234469)) (node (lf 99135164195684672269221896) (lf 1130537657895387172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 128108541542600) (lf 140746884251660) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1215980696489771014) (lf 14362894422) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 103916265447573) (lf 139653010145376) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396644407632368042000) (lf 1130533262130511942) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986667575) (lf 1044916484390387732) (lf 7986667575) (lf 7986667575))) (node (node (lf 10256777044238889312274) (lf 139648916504700) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 106115288719513) (lf 1008911877969543232) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622509721) (lf 8559928836122088685576) (lf 123709622509721) (lf 123709622509721)) (node (lf 3547567) (lf 8707745998485074772004) (lf 3547567) (lf 3547567))) (node (node (lf 1946361873) (lf 105563317338136) (lf 1946361873) (lf 1946361873)) (node (lf 141300197744825) (lf 972862741059141644) (lf 141300197744825) (lf 141300197744825)) (node (lf 1153045214564942040) (lf 8707908112678497615880) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178821) (lf 8560172056890246201400) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 9076770962947600744504) (lf 1138823)) (node (lf 3557138469) (lf 963853888913047576) (lf 3557138469) (lf 3557138469)) (node (lf 97926681079912863791333380) (lf 1062934733740933134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 6124994649384040972300) (lf 1990819) (lf 1990819))) (node (node (lf 7379382255801213173892) (lf 10201096216) (lf 1108013059601662032) (lf 7379382255801213173892)) (node (lf 11745452199) (lf 139649654702126) (lf 11745452199) (lf 11745452199)) (node (lf 15772262603) (lf 1130538757541249062) (lf 15772262603) (lf 15772262603)) (node (lf 17114718443) (lf 8560027918612425900046) (lf 17114718443) (lf 17114718443))) (node (node (lf 5435957257) (lf 918833285130903604) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730989123407855654) (lf 8265105209906579554348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 1130533263338471512) (lf 1761367) (lf 1761367)) (node (lf 7047159865) (lf 828744800177422358) (lf 7047159865) (lf 7047159865))) (node (node (lf 48929945346069) (lf 98965710602256) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564851) (lf 1130480481410842632) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 8560027915313891016712) (lf 1810643) (lf 1810643)) (node (lf 3211543) (lf 8781623046772594769956) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 9076689904751377694788) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 6420241642551826022428) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430052551) (lf 140754333892628) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 1153011673955860492) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 963856087936163868) (lf 9003083083436616695896) (lf 42333143932939)) (node (lf 1581229) (lf 12214829110) (lf 1581229) (lf 1581229)) (node (lf 100344827939109294114897932) (lf 1130537659237564472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941737) (lf 6789077440436839301140) (lf 1941737) (lf 1941737))) (node (node (lf 29139004497941) (lf 1008911876090257472) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 8264961099116549947444) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 1071986464089030764) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089087) (lf 1153049058022850582) (lf 2089087) (lf 2089087))) (node (node (lf 101715094462601) (lf 8264952072126085890064) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 137997836746760) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 8707691939896383438856) (lf 6510321741) (lf 6510321741)) (node (lf 3375401) (lf 9076626837863919976486) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4764803079) (lf 3187075) (lf 9076843027138708570180) (lf 4764803079)) (node (lf 11745452171) (lf 8265006121918684200988) (lf 11745452171) (lf 11745452171)) (node (lf 48933166964745) (lf 891802896575283236) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 1153022669072302092) (lf 15638257863) (lf 15638257863))) (node (node (lf 112710479126669) (lf 13087801408) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864357) (lf 117661435084876) (lf 64325255864357) (lf 64325255864357)) (node (lf 16040845455) (lf 1130537660042870852) (lf 16040845455) (lf 16040845455)) (node (lf 7852433461) (lf 7231871355800711905300) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641530511650192507012) (lf 1008918473160097859) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543157) (lf 8265042165009354391606) (lf 4362543157) (lf 4362543157)) (node (lf 5973401673) (lf 6124949611188743929864) (lf 5973401673) (lf 5973401673)) (node (lf 141304358772929) (lf 828752496758816804) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1269899) (lf 8265105194513416765456) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 1130484879725854732) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 1153030365385375752) (lf 15101321431) (lf 15101321431)) (node (lf 3359035) (lf 9076770953051996094502) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 702640711203520528) (lf 9002983994349209714758) (lf 13356032135)) (node (lf 12684992677) (lf 109962706092076) (lf 12684992677) (lf 12684992677)) (node (lf 110514274869385) (lf 828753601303609382) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 9076770938758344933388) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956875) (lf 1335420) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025301) (lf 7084360466799689891884) (lf 134702591025301) (lf 134702591025301)) (node (lf 12396644407632368042000) (lf 140750777180230) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 140204310323383) (lf 9002983966861419020308) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 100615582834835) (lf 6641512492847125954576) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717040857240) (lf 918844283468480584) (lf 101717040857240) (lf 101717040857240)) (node (lf 1008925627905540248) (lf 6124985639985762959368) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260681) (lf 891802891542118436) (lf 3260681) (lf 3260681))) (node (node (lf 6509797393) (lf 117657945423896) (lf 6509797393) (lf 6509797393)) (node (lf 17248559293) (lf 1130534357749841932) (lf 17248559293) (lf 17248559293)) (node (lf 140752589652184) (lf 9076861008551869251592) (lf 140752589652184) (lf 140752589652184)) (node (lf 3293509) (lf 891813886658396216) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1153049060304551992) (lf 1204363)) (node (lf 1026919682631049378) (lf 94568469331996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342661) (lf 738675560972320788) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852597349) (lf 1153003977374351372) (lf 7852597349) (lf 7852597349))) (node (node (lf 900803498022609028) (lf 83568521404440) (lf 140753326932048) (lf 900803498022609028)) (node (lf 16040452263) (lf 112162266251316) (lf 16040452263) (lf 16040452263)) (node (lf 1679437) (lf 1130511270958104632) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 1153011674090078222) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731940489) (lf 1144013272338382900) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 8264961095818015064110) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1130538760896692312) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 7969876227838769135638) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 48929945346057) (lf 112159850332176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 698140414741495816) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 6789149491433807593480) (lf 1827027) (lf 1827027)) (node (lf 3440925) (lf 8707908128071660404772) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11074084997) (lf 3162467) (lf 1062957271447371844) (lf 11074084997)) (node (lf 3825524745) (lf 774704906136551452) (lf 3825524745) (lf 3825524745)) (node (lf 14430036103) (lf 1044920335768289302) (lf 14430036103) (lf 14430036103)) (node (lf 9003074085041038983332) (lf 7969741114352389636108) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 11544059948) (lf 1153056759033544792) (lf 42334217805837)) (node (lf 1466419) (lf 12885590080) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 1130512371275055172) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 1153003977911222292) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 918844286085726280) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076626847213796245654) (lf 900818887158333492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798002144061571270) (lf 1108015261108060268) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884496544365527102) (lf 6789149506826970382372) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 119307280490633) (lf 9371765723749927010320) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 1044920334828765192) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 882780299124572168) (lf 8389369941) (lf 8389369941)) (node (lf 3440941) (lf 8707745999584586399782) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617434119) (lf 3416479) (lf 1153051260133146692) (lf 2617434119)) (node (lf 59926403964965) (lf 8265042150715703230492) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120437257) (lf 90168208523300) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 8707745985290935238668) (lf 16040911015) (lf 16040911015))) (node (node (lf 6346382602072256233604) (lf 13690830915) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337380) (lf 14362001492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 130856783528078) (lf 140754334285892) (lf 130856783528078) (lf 130856783528078)) (node (lf 134706416615604) (lf 882786896194338836) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 810733704834072708) (lf 123156241842260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 466997) (lf 7527172407557188288576) (lf 466997) (lf 466997)) (node (lf 5973385289) (lf 630578719991365640) (lf 5973385289) (lf 5973385289)) (node (lf 3187075) (lf 8781478931584518651940) (lf 3187075) (lf 3187075))) (node (node (lf 6241361941) (lf 7084252369413516525592) (lf 6241361941) (lf 6241361941)) (node (lf 17114341567) (lf 828747552983023628) (lf 17114341567) (lf 17114341567)) (node (lf 17114587351) (lf 1098953083654373384) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 1153049059096592422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 9664225296) (lf 9076843028238220197958) (lf 40133852274697)) (node (lf 15906218125) (lf 123156845821996) (lf 15906218125) (lf 15906218125)) (node (lf 128107668906181) (lf 1130512369261789222) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792233005) (lf 1153049057351761932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 17046683715) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 7084369473998944649260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309182611) (lf 138004279394384) (lf 16309182611) (lf 16309182611)) (node (lf 1144050111280234678) (lf 6125057705276382412822) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 118209782161559) (lf 6641530507245635469328) (lf 118209782161559) (lf 118209782161559)) (node (lf 499739) (lf 1008916276016054344) (lf 499739) (lf 499739)) (node (lf 123159866572952) (lf 7969660047360073564168) (lf 123159866572952) (lf 123159866572952)) (node (lf 3244301) (lf 9002902910864219226148) (lf 3244301) (lf 3244301))) (node (node (lf 6510092313) (lf 7084324427007554584600) (lf 6510092313) (lf 6510092313)) (node (lf 581699) (lf 140754333827084) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 6051171644292049518604) (lf 1925349) (lf 1925349)) (node (lf 3260743) (lf 1153030368606601272) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p31009 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc1738307064e0ea413882bd050e08b42cf87b4a413003400c920385ee05723d7cf6900d63ddc22580691e8a019c7838fc307fa3e2402782411eae480c71492050f5e3e3c189870523d2148c7c68f910ffe0fe4424837b0f320bdc0ba81251d911ebe027806b1eee01a47e180671e0e112c9028f4518c231743d7920787f23e423d7c20b07fa040c027800d002e0dec1bc830705860c9c8cb83c7075209c407182bd093e0a1c20b87af045948160c881c3037a3e14764851f024a47b2901c3fd0956480620b875f8ebe1fba260c27f01c6127c2608f690062105a8ffc00d002e18747c4862104fe3da426080e28a6714cc29785b0a3fb183c36e516b87fa189c28184188b3f1f7c40190ba8a8f101c23b916a8a8b15142cf8546a3f71b0431c8618a3f3141420c51f787fa0184225852323eb47a48f58170a3e715fc21b8578a3e318e48b650dd880a43728f7c7170e223d5c17b8f8ca3db0ffc21a816d23d7474c3ff51e98c9e148c21a51e78372019c04d43418cc201ac221433f867e0e5c1a051e5807604648d551e380b205b28f0c62d0cdd477e02c80a300151ec63d891dd909a1e228edc6150c12476629b8442830b00440068184a3af00340c351d58c2e182414e806f0465474e4248798860b121404e4301860a0e3c18051d18bba10dc29f511780ee445a8e7c5d90be547362f0869d0e912bde57e8b3d077a2bda57ec3b3075a0ebc57e51cb8b3616541f1874c831b00ec04a801701c506260c680190311472610680450439471e1b4836514051b9e24a84da8dc31b9c30086e0a38b007c06790e0a3871c8c2e180bd096e19fc8e0c269237f218c3e0c84b0f812da636a86d716d102c627084d901620402149c251052546f631e8224a37702a406f51b98d8218e436f51b78bee455a8dac32706420ea28d9c89503f6234a8d8c127030d4366149872521b146be8d79095210e1c548014fc38c8a191c7e151afa35e42343899000a35f1c5c3889008a35b02a408051ab8152038a8d4c7270eb51c0e36086e28dff1bfc3048702846f083c3318236a34f17248ab519f8b2a467a8d2c5d90be2467e2cc84d88bef10142e4842a82c305848cf45f58bee16542fa51a38b96455a8d0c4050c7210aa8cfc9f9233b07bc518519ba336467410089eea33b27e48cdc1fd03f62b0a8ccc1d303d5465e8cb81fb03ea276a8cbc9ef03de289a8cac1d703a603823afc75f0ff242ea8c9c01b0c31464632890bb87fe10ca211c4050845405e85d87130e22405a85dd0270e2e42ea8c7c1bd06f546361ff80630869462e20280410855462616183a8a30f045c0888e68a30b043c6b751838372453a8c0c7090e0e403a8bfc04b02b104b6096852f0a0145f62ec84da937345f44dc86d3136945f636a86d713a945ee42c8772a2f3457c40751778ff245d642b877090d321a44358816a2e711ac2288bb2a2e3142c8b7c8611037214c40d516d880a12048b5c041085145a630c87290d8e16c2362c6c50db91eb642b875c843308243d68218a2cf0f441f5516590c2214638d876b8ed621428b1c5b90e5945861fe8416885f0ffc217515f90ae1fe2397c7230e5d3ade0d0819903523ada8aec06500d6136a396c7230e59456e03b84daa2ab1b743949154a2b30ff4310845d082d28660d285051431455e2ec85f0a2ab1b0c2d840e9824e0562072c0e5001e03a22c2c7270bbe1be43a644b7877a19fc39944b18962161425b51538b6a15642f4515187be1d3a0b0c1fd03ee276a0adc15b0022058204fc20d007e18ec17a8222813b027c006809ca29f019c04e514d809610923b1c7630ec1452e86b8832a2930f943a851478c5e108a8a2c20f065208d28a1c3e30e9545061078659046544fe19b829aa27b1984360832d0e0144ee16583a8a2730b0c19d513780960572847d08f2002400c385900aa11f423c843870f212d423e38b870d211d44d6093818a8ea31c9c3a85133880a08340268026a26318d425e842aa25f21643c8512d8c7a0134213512b90621fda14dc6c10e0102ce0eb80b2852f0a6c14b83a89053212441451298b92449e24a84c6a24b198c11a5123824e06123d1c5cb0f45443e0e9910ea243083c3328236a23f1fcc3bfc84d0efd44360e9910ca23b1fd488dc8490f25211642688448fa31b0436e476f8ede1f4288cc8590fe1445e3328234a22b211442687f2904321ac41047bd90be1ef2889c85d1069209e41d8826a2231dac41247d5904e20ec3ea510f8b9a44361e181ea8f5b1fdc41887ac81bb173406e474b8e4e1d2a885c6d507721cc2884c7cf10a62182883c5fd0df944163b68864a207435c42d50fb876e43ea153c39f054d440606d81eaa1ff084410983a88f5f1ebc42b87eea1fb12642d850df8e46437a87dc7230b8e1b54398479d90be1e7287cd0eb07d543de3f187cd90be1f3287ac409081616c2879c54f09f2143a878c4f90a5143be1618253078a0ea2876c72306b61b541f5872f21d721743f150e9945227c454e90e7878e43960a881e8a1c707d44ce50e183d6079c1e3815ca1bf171c39850dd8c7210a286dc8570f5d21d643a83eb0fd71dbc3f5483f8ebe20fc2fd50d98e7e21c43e4c84b0f911f1643587c490bb217c42e50d790d621a286ac86910d61f8206ec1d301ba1e8e1e481ea8edb1db43d141e983a607a2869c49b09b1) (ReplayFast.packedGroup 6 0x6ac03d8f871eee19141ff8d9308b20b9c28b84350ffa21343c487f910ae1dc43fd88590fe2090c7a2824b1eae4514039806f009e15147498085256e000c904c28701e145167c38d9304863d14107824b1eae44d42a28329228901ee9048ec91f0e364c1218f4504963d5c0e0807b1e0e0ca4039912280f7364c0cc8f871eee19141ff8d9308b20b9c28b84350ffe21243cc87f910ae1dc43fd88590fe2090c7a2807b00de013c7498085000a478a03dcf871eee19141ff8d9308b20b9c28b84350ffe21243cc87fd109a1e241218f45041e4864001800500f605c4183822f050e0a740788e92a433364c7c38f770c8a0ffc22c82e70a2e10d43fc88570ee2090c7a280850206489c107829d0466197c93d404f9f0e364c121804f1e8948266c9802d1f0e090c7a2820f04963d5c9328f07065201cc117829d1d2606847bb8f870c8a0ffc6c9845905ce145c9598434809f0034037804f24710b9e7c38d931eee11641218f45041e092c7ab82e7065201cc0d9822f1d920a74260802d1d261fe442b87712412064493452099f0e364c1218f4504963d5c450c32903110b9e7c38d931eee116432283ff04863d1478388a100de3a4c1738f85033e147c21a87f910ae042c3b891ed000a0212173cd931e0e06647c38f0724ca3b246c9824b1eae22840e092091f1a00641218f4518c2317495a913705ce0bbc14b9219256f083c195866304614ad66c98f8704963d5c78392651d9207041218f45114201bc7498f7708b2199c7b4848b0062284c95a85231f1d22867838f871b26090c7a2824b1eae44d47c788a125531c2c7c248a19b26066445051ff892a13628e2c20f046a08cc18e82969143364c7c3824b1eae499476481c11eee0ffc22c82431e8a44d47c791e90ffe21243cc8523041e199c62e88a11426122c02591ff046608bc2fe8307085605c4091802702b217348e251ff9f0e364c12191ff1e8949967c38d931eee090c7a2802d032a4aa40378e9324ca4ad47c752659f0e364c1218f4500de3a4c006819508b20ffc8f485230ff6499442c81050fe2013c71452b59f0e364c22c82431e8a083c1258f570656198c11884c125671fe442b877124d14aa66c98195024a3e1c7bb845907fe090c7a2820f04963d5c89a8f8f23d2148c3ff88490f3205c418392a9046944d61079134a56314dc2bd52af906a206642f8818a3f30ff431091f8a5370ffc94d52ada5323e12094c1290b6147fe14e91fea557142433ac3fd083109ce33a8272a28b4514954c22f0cbe0a7426e52a787f20de28ffc29f09b91d0e3a186fa89830a7c911404f8206364c7c3801723fe130402747b59f0e1c4c3da52a58c661f42951cf872543191485d529fa53e3e1a94cd2991f0d4a461079290a53f1c2c7c7529d81fa009a94dc51f08694a6638b8f56a52f06ec2bd52958e263e32949c0552526083c7a248258a4a164c412885310594a4e02a80531e8a3c1c948c329222d4a3e3868f8ea4331c147c751758d8218e490c51358cc644d23c2d1750f094a363539148a51707042bd5289824a065c0b8527d837a49f28ecc07523b14a1e26985b0a50b101c03a853d0885138624a85b089bb13742d084e0a50703c4940c8570f0948fe0dd923ea4ff06fc93ec03d01353f0e3178fc2885310140238428a4f7177405852798ea649de2ed85f2a4eb00240b55273846649c607d809ca4df1114337526d90d61f5c1c547778f3221243bb4145824a065c2828037028949ae8b68f68a4d3042c04252678d821bea926d24d244149960169263a4c602122fcc5f92175498e3bc87df100610c61ff8430a3eb148c18691f4a4c3447492b525f841e445a3d8c7b101e149760d8809aa4b700f404a525983263b2292bc035024a14140ed8142a4ab002407652539d9238a462e81db13c2079c2e5857ea4a31014214524f80c6047c08e8e291d26028c14590bb249b03c4925d1dd0ff949262d385a10a7d491e31687d0a42b1fc442c80632429491601b8505024a10640b887ef2487215c3ca524185de0dea91fc539065a062291ec2ef05ce0ea291dc49509bd48e674981051c5148de3388682a46b447420c523386420c9c1385231845a0a1c8d6522f856246b2916c2cf05de0bc47648f8d0a1204940a251d98cae101c23c91d8a4570a748a052298c161834013522782163a4a912c4bf097616c2911cf8b2443192c85d4273853209cc057825aa43f182436e521d80ae167a90bc32f066a0ea27c3d2171f0d486e32b8475242545ee8bd8084a4330bdc37152178d763e42903d20706f148563fd9190a26b0cac11a41b3836644d27e1c4051f85484e317866ea2f745ec3f85211806245aa7e1c04b1f85483e32c9144a41b083c11a4fc388fe10a22cfc3ff0c9e147421a427d853e4502027c1030b3e013c222827d1b2601ac7bb84551f0a47c4906427d8216116474980711eed013e2cf8103009e09f46c9806b00ce01a47bb8f071e8a3f0c1ff82411eae481404e84811f0a066c28f843523da1ffc09288491d921e640b9830723de0dda906cf8d0e263d5c905c1c30139167e2cf8d9304fb042c749806f04863d12138c27d04e20ea23dac29b1f191ebe88c87fa8b3f3da4081804f18c2317403580691eee3f0c7a2844b04161ebc01b80351d9238a41208f57037a48247c687051f1e3e441fc837b06f2)) (q (ReplayFast.packedGroup 6 0x1423d82ef1d260bc608e920a85df013c02f8005016e3e3c189820b009e070c002847b00d6482c93e809b023e3b2401480411c5204947b483fd02d6477c3b1879685d33e1c7ab82e90ff108d62038235009d0ba67838f451eae3e1c02f8005009e0a8e05b928e846b145c29083411f1d07ae1fe804f1f0e00a401e803b1d9238a409291f923be1eb43f74133806e47e205bc47b080e14d41a04005809e3e1c7bb80b7000a11542258f85224a3da2002c0b7000a06447c383371eae04cc7c2870b1f1e3e440d9c32d254d04ce19b8f57016e3e1c7bb8645009e48fc7c782351f223d1419a83371eae3e1c0028191016e48fc7c787051f1a013c7c883f906f60bc41bc831f064a08d47a2820b03663b248928f69006e0bbc0338f7707fe02540f5803b0d663a4c7148f8b2442028c3fd8859026508d605b83371eae013c7c387051f1a3e4403380050322318462e820f06520de41bb822f046a0fbc1fa82e90cbe0a8a19bc369000909ce7c38717066e3e1205bc0051e0e02dc92c41eb800a06447c38f770c8a0ffc6308c5d075243fc1398f89228a480205bc00503223ddc0278f8718ba00f41738f85016e11142258f69080a47c47c684250afe1c4c2e48f571f22482c93e83dd023e00640f5815885cf3e1c38b91ef1eae0b9c7c840b7809e00f400281911f0e3ddc32280b71e8a3e4419a804f012a0194296c6b309b902de027803d000a064403480b70ffa02544268103023e04743c48d92816f3ddc3da80b71ead13862ca84198b32136a099c0370fe21d8420c81330015105e1f090ee87e720ec3ee43dd87ea490205bc04f065e3e3c00281911f0e3ddc32283ff086a47a428b88a11e0d00167bb804f1f0e199c05b80051f0a115438b870b0e223d5c7c78f8d1f2206f419791751e8a121c1ee809c800b02dc7bb804f1f0e318462e81bf000a11142258f69080a47c48a68f8d0af615fc2e487050bae3e3c29684e0865f01a489a4005816e013c0df803d1f0e3ddc32280051e8a082c1f98f571f220fe41bc830707ba02540328e932546200441887b3045a0a2c19743dd9f0e191402783358206493c197c6b31f150b9e1fc837a8367013c0df803d1f0e019c09392031f1a1c147c7832d0a7206ca002c04f016e06fc01e8f771f0e01a41ee8f07000a3d5c89a927f1f1e12043828f691f1a0bdc1bb815d060e048c8fb400587ba3c1c0278069041e02dc17781bf1f0e3ddc1ff87130e1a3e347c791f10cc63da43da87fb10b21fc49528f8905ce08d40028335065e451420b47b59f0e1c347c787131f1a1b047c8864507fe10d428b874324450f767c383dd1eae0cde3868f8f0cc614e419b87b49b273a4c3c8ce290eef028c07747038932132a30fc7fd109a1e2407742ef809e3e1c30d862124d502de7c38f770c8a013c76482ef016e11543858f8f1f22187c95381b7240a3c1a30fcf8708aa19141ff8307065a3c1c28f928923d610d2193c1db018502de7c38669016d062e24a84ca816f0bbc7c28d931e8a3b247c38f7707fe062c78380b71f1a1c147c78f911f1a013c0e18ec907f20de41bd832106060c9c7b48481013a047c92943279f0e187c01b8509246a48b205bc04f038602dc183822906f20ac44f440b7809e47c47b4812503863e1c8fb8f8f13da0c84193820b1f0e013c8f88f69024a47dc7c780370c42070c32283ff016e42ec3fd88590fe2105c38191450c663e2205bcf87024a00dc310864507fe013c6308c5d059e42ec3fd88590fe21d843c884170016050424f80b70eed45160278c6118ba127c25587778eee38a23a1c65b0e8510ce08e8e9283173b240278f85224a3da401b8f870c8a0ffc0c584350ff6216402791251ed20ffc0e18433064a0c7c8a28f908867013c0e192068317145c0278f85224a3da401b81c31f0e19141ff818b064a0c7c7c8914510b21fec21951459f0e18840278c6118ba1fc420b849f0eee38a425586b91f11062e027806706f2062c00882bb01294496020848123cd364e1778f87009e01a489a8f8f2552013c17780691eee3e1c0e18d93088a112c04d80411ed1364e02782ef00d244d47c78ec91f0e3ddc32283dd1e0e049429191ec87bb3e1c0278069226a3e3c3828f8d0386083c6308c5d065208bc11a837706f2197c1e082e907ba0a8e1d482a309b90bbe17792ac8ff31c5c7c242ef9eae3e1c7bb804f05de112c7b491f125290bbe7ab8f8705de09047a242ef809e0bbc7838f8700ce3d5c260928e8eef047c138818c8983083c19b912485df3d5c7648f77009e04941778f8f07e63d1403482e687e709047c342e79eee198c17342ef87fe47d2173c20f046a08cc18384c10ffe21243cc816a80f70c348fb404f9f0e364c1258f57009e015c9498f76809f364c7c3824b1eae090c7a2804f00ee44d47c792a91b263e1c1258f5704863d1402792911e0e06647c38d9304863d1402780770cca092c7ab8c5d18c247141f9807b05de07041bd407b9f0e364c1218f45041e013c03b866504660a74749829f050e092c7ab9117063a0c1c9488f07080e3174764812500f61114232808108863da428b85310a5605c426f812f0f32127442480270f16011c07880a31c5101ee6c98f8704963d5c1218f45009e4a44783820f00ee1994119829d1d26445c1838125005a042c0b587770109013e6c9807b1f0a) (ReplayFast.packedGroup 6 0x271c270841903ce27244c289c50a9a38ac0ed8eca98c31ec40088067030e019c52f8807000a1ec4008804100763da40dc808d1ec620ec4258c609ed3019c42b886b100e061c7b1c1b7037220ae4158f589eaf38842538f409e8b3d4c2538e2290d721ac7bd845d1ecd3c1e716845d1c49215e233845b1ed91ec63d88067000a215c40080990136479c08181b708323d647aa85e7089e2df428e8f63066a212479f4ec98bb215f252fc65d07e9215e42b8a5e9d273a5c22e8e8e9c533d2422e8f409b270fd42fe925098c3179c4e44a5f98c21064002880909c21ec403380990136047c0db81b11c463d6476181e703b6179c52f4c618f62019c1888c5d18bf06dc04d4c5d9eb2316e7b1870b1eb52286253915890d711442238f6c90bf127c25384a91ece3df431a833690b31c3c38b8fa490af06e42bd48538192009a426c5cb03cd212e08781151bfd20264048f7908a23e4a424c67910871ff4420c79309e920ee8ab85d903b91ec603387b11073201c418c4dd105f0a7c3fcc65f04651ec60338099023e026c0d891e7000a1ec426e841909c2079c35887f8905b20b47bc84471ed520b622d844f1ecd1fe63fc882b9e8e09047c947f98bce202452f87f904823b340ed8e2c8ff33b040ed8e208f63040c21683f51002190432e87b10e2e09047a347b19d2e3d2471687f91f42016c051828b0f6208b2409c5e30af920362ec86e69017446c005480988ce113c7bd48078cca0fd2400c65707e91fe67a48f7b06160c447d24419a2ae176420c47f78e1a3e6a3f8c19724891fb603091ec8fbf074c87047dd834a495a3edc3bd2385050e01d8142814b019405247d9880a47ea3ebc70523011f4e0fe919c896f1c8c25b47cf8b9a440239ac7230e6907860e781e088270ff4209441587fa105220dc3fd083508b6105822c886b0ffc21a473b8e4a1cea3a0c7250e811cf6392873c8e731c9439c47cb8e46442a398c7230e611cce39187328e7f1c9439f413388c204ca3d2c7ed0f491da641d87688f7320ec41c47b5907620323b1c7df0ec51e363ef878c8f071f7c3c147798fbe1de23d9c84b10151eb642588068f57212c3dc47a390a61f3a3ccc85f10111e2643587888f2f21ac3e9479590921eaa3c9c84d10251df642c877c8ebb215c3ae45fb908617ea3c8c8410bf5164e41685928f1320ac2c94769905e164a1c5c7d907151d9e3ed838a80171d9c00547658eca002a3aec75d00151d8e3b4800a8ec30174910474f80ea476a3a6c1c306090d0620383408e93115c90e440b841a46f2096c40b02591b2e39391cc8cf3018c8c84585880a453229cc72722a1146e20291308a3310148a3450183a61e8a097c1d5025d096e39486ca8423084412d44c18e4e1d22221c7270e9910ce393874e8467083c1194231841e08c20f2c1d303c9079e0e981e683db074c0f64225841a0892111c20d0445087e106821e84430834110422f841e08ba212c405084910ae202842a884f1cac33c43f5880e110a166c21305990fce2058500843b083410e43ef877e437a19bc405084d0cd603984c0863f178494643118cc24a12187c073241d0bbe037922a85d30f8c2c2427380ee4482053c4052259017e02e80631d15013e1cf83990675001602780a71eee001402e8e93023a029c7bb800500c63d14027805f00ce09cc02e8e93012a003c173c29d020109ce0538f77000a018c7a2805f009e06dc1398f5685474a043f74143823e0252053c04f00be050c0538f8503724ac211ac1b7229d050e027847b1f0a029e02f8f870e2e1c2c3888f571f1e3e3429e913c80bf017c7ab804f1e0e3e1c0a18061014e3dda0f5c069041e0a7411941dd8b32137a0a1c005009e017c7ab8f87014f029c1518f84814f4a6402fc04f00be01a478381431f0a077400280a708f60c7a0eec04f02863e140e1805f00d2083c783806100b23ddc749866508f649ca053c04f02863e140e1805f00d2083c7838005080e199488b847b04660c1c93e809b013a110c14392711d9200ec08185171d260494714817101461e6405380f08287013c02f832f253d029e424878a80bf3c1c7a282e905de3e140cd8f071e8a0ba402f8ec9014e0bbc1738f84814b047404a405f80be001402781eb08ee3da41fe844505de3e141a28f870416317c62d81250a0a04cc01b87ef0fea215c424875d0f2a1e4c00581450286077474980a502d60edc187831107161f5c43587cb0e220b7a0efc11d0201077602f8005009e0bbc7c280a700d6013c08e83350129029e7c3805f000a013c0f584771ed20ff422282ef1f0a01ac323820b18be316c0de80931d9204942828133006e1fdc3f787f51062215c42487b30eba1e543c9800b24ae050c71481df03ba029c7498437046a017c1059230846b0bbc7c2805f000a0c1c1898f8f0cc23e1c14d87111f19029e02f91e3014e02940b5851b0a320c3c188859307160fcc41741eb85de3e1402781eb037a3b2419a805f000a01ac11a843301310cd6027804100760cdc7b492611c5108d6092805f000a08d4027806b23c61e5c3cc885910921fc43c58335066f013c7c3802900823da423091f8866b0264081811f0f2107ae1778f85009e017c002806b0416013c7c3809b013a010408e8f691d2611840f542ef809e017c002806b08f60bbc18fc04f24fa4962177c04f00be))) (q (q (ReplayFast.packedGroup 6 0x1e2a7c5c0671e0a066c4b9478b9c4e129c02d878a9f13389c01a8ec71f221414061911f08291e2e71380a302121e2a3d8c7b11bfd3e1e1f183a89393028c4e481748ec72284713412380ce06dc0a18e2b0146061c8d881230ec63b2a7c2c067028638b405181872362048c766876380661d8a7bbc54b1e0a066c20c89f89eaf050c71081090bce3d047108f5722153d1671680a3094e179c3c5c0ef0f1613ba630c175094e283e3f987930bce13ba074c0e91c5922861fe80a302ea00d445087ee8f07318404a477b89de030c3c1881481d3129c01a80a302120ff450788a10a0a1dec76680c3007a07640744a0f87fa028c25388a1141d3c1e081811f0bce284e7118f452215283e3f7841491431d74091818690bf12047b348399efe3e0c0b484dc90273c0c7b9913d1ee11ec690a81748f5f172426247438f5e05d203dc07b00d220e20bac035114105a6360874282cb189c33a407b80f63da44e3407b82ca3a2c74b87b11d1205a403d800502ea3a4404e810304823a3433c87fd0f26204c0c9819b1d0e4a2c74a48139426147c74a881309e905d603583411d3a1c34746814324fa026c6ff8e8700823a3c0c981db094e278452e8a0e82cb01ec04e811f020605940b480051eee016442f81751e923c1c7104175800a1ec403d816902ca02740818f77023e217c02c86790ffa1ffc8ee91d301de03d400480a3045205d42bd8fa090bf016471380a313e203bc0c9819b25023b1c7bc880f007a217c40984ee9eef01ec04e811f020605940b487b11e0a3bfc70a8f0d80ba19e442bc0a30c3d05960b4807b0f620014035809d0136040c0148041007600f442b805913e22b3446d816511b2028c0c98e0690af3c2c7818e151f1e028c25388569d2707fc5674765871a0d0a078c76501e138a6020882d8c5e0cda0b4c07b0af605a2404c5a10be51e36034809a8f0f1954337416980f600140b487868f171e3440a4787800a271c4044169905a0104035809a80f701ec08f81690f0e1e2c03d803b046e3a2c0e18e8d0482271c74b4b7d878607a20b4c78b0f0e3a443d88e891d2a147c0b48b7c98bb148c7cd4c5b9e121474786478782d201ec08f8787000921ae162812e8f1701ec08f806b007602623c3c10f133905a600281690f6201ec41681c30f0e21ac26e84e10aea176435785f28f0f01ac1a08801100e0cfc7498f871c521e2c22e8f5b021e0c2408f8998846f01a404c4169846e05a403d803b084a1b9c2ec857484fb0b24097423782d201ec01d800518b220220b4c07b0076316a03dc1910f6200147c2827d037e070c425878702d201ec6ff8e8f1d0e129c0ed823694bb17340f3423789c2079c8938a5c80f71ec47c2827d037e070c002884b03221e1c0b489c7000a1ec47c2827d037e212c0c881c30f0e05a462e80591eee3e247168e271c0e388c3228125217601ec12087fd0ffe38d471091dd23a601a407a816b050e0c1c11b4f89800a3e1413e884b0f6206440df81c30f0e05a462e8f77094e3e2242bc85711413e26270912715913dde02c8e251eda3d9c783c0a31d8b191430f90ba98bb38547828f031f1e028c01a84a700ba030c3bd877f22be1fcc2fc416980d60d04400880702d23a3474b82411d1505a619f8c5d00b21e2c5668aad02d23b148778e2c9d8b0ff4051803511b303bc46c87648f173e247a0478790961e1c7498f691eed1e1e7838f8b00b23e342238e251d8a028c01981db01de1e1c3c5877d0f2a030c27282049f1b01647b38e271f2200d425380a301861dec94080ee9f173c142238f029e0f01ac40088071e0e38a4051820b00b63e1c7c483fd08ba00d4766812501de1d968ee87649f133db41208f529f0f3c2c22e8f0284fb3e143d88005105a09f46ff8e8f1d123a547c38e9100c2147c7c48e97000a20b486f4f89806a191445087af08693e1e03588011f4a3a5a5bac50516e91fde2d085f084fb001442587f71ed23e1441687b109ba10644ce808704fa3e2c02d90e11ef23e3492586788ebf00d445086450ebd3ad6034882e8fef3ad40de800510961fdc7c2882d0f62137420c899d1f0e021c4178f891f153ad67c287f71d69448628f85211f013ad6002884b105a1ec420c8eb4a22f129c885c035114213bc880c7930fe51fde0028f85105a1ec4035834114be1fda877ce230e1a38d262ecf0b1e021c3478647f7800a212c41d8eb5037a317487087f71f253ad675a805921c23dac7c982a39c563e3401a82a3114143862f38ace9d6b38547848f0b1d6a3e3c78180a3026600cc2538857a23e030a416c82d00d6200442b8f6b08ba3e4a86fce950f623a247b48e910a3e2df600285e708322df27d2c3410e163a727c7cf8f1c293e8670a851f1c553e4671381db1d8d3e3e0ed8eb49f1b1ddc7154f859b263e127c3cf011eaa3e1c7ac4f8b9dfe3d0c7c38f469f1320ac1208f0b1ef63e1e2f3851f16f93e1602084e124a2109431a818a9efb179c7bc4d938082316e0358d9290b3216462d4f6980d6200262cc62f24a1271e35884dc930b315c62c85b08bf317e48b047b19ed23df403389c710021ec401e803b130a00127bec067138e20043d880410022001441681b9030d3dde74884471d1d271e4e38f6980ce1ec4630c011030d272615180ee938f318400287b10022010401d8f69007a26160dc808d1096) (ReplayFast.packedGroup 6 0x1c4486644c98992166426645f9806e3e3a152c66501f608ca044d127092a165426c407b854a1fe2004cc5b0a3e3172001c07b0012000c748847b01123a522b5c061253514b6331913e866300d4253833089df1f043b3433189e22044407911922be17e2190c127226d06ce16182fa82d7198c11941698b4a16bc26d40098012000e216800301eb01a441840f38cee03be055821081d34484782405f80b203d2004c07b000a0024074810f00bd03a60748f7b090a3de2074c47b08fa3e4a02fc07b00120cc40018069088a001402f80ef028603a471340ef80d2111423d814301d238aa02fc07b00120cc40018069106201ec049800300d21114002847b0cca08cc7ce8763037a0ac47ac836513350026002810f000a01ec001854b00d2017c0a180ef0bce03cc7bd848300123dda079c069088a11f423b86651c5a3db411980a3094e0a1c277880f250203ca077c00300d2050c41784dd000a01ec00185e70cce111423b84f51022446438b870b1026284c0ba832f1c6903a60ba84a70ebd017e00285e700f6024c0018069105e152c4db4009a3623d9c7bc80051efa3b1c20c8a188007000c745807b088a001402f8e95090a11ec2408e971d223a3c07487b101de0022091c5cd16f90026004867881df047c24f84a5031a09fc74c40e983860904746405f80063a2c03d80050bce0224748805f01d23a3407781231ee23a22091c5e7088a019c0a18dff1096048c74b84831d1e129c7cd412381d23a343858e9d03663a7a077c651088a064404881b7037a3a24743851f086a1ff43ff8793105215ac28285071d1e3a6c31c842b093e13b2074c7171d2e1aec74f4089800a179c2a5807b080e11f403584771d2e1c5c38587111d1a3a7474d8e9f0cc21b040b4829b0df620ec19683210bc23a2426f819b0b4e12744fc8e8f012206f4743812f0a0a257c01340038006022435d8f50811301ec00184851f1a01ec2228005011203a42f38103109103a603d8005000611f4242810f000a179c02d408980f6000c241847d090a11140028f791ece3df408780e901de022408f8e270146129c7c491b11eed03be0878f791f161e2a074c07b08fa1214002810f1efa024c02dc419134900263fe879309da178c2bc400380f6111400280e90246016c02e800902d63d247a386450902043c85d8f410ff61ff44e4911923ba3884077811f0006456424f84a5031a09fc7a5416b80ba01ec22286790ffa47740b58005021e01ec22280050cf21ff43c985790bc613d2151c4a522b105ae002810f01ea0a2c7cb86b31f39002602e8445032200247a48f471dfe19140df81c321763b0479f87ff024a474c1a9816a8013064402e84450cf21ff43ff91dd23a600240df81c305463c2c7668f5b024a0c240b542a3821e14b41208ec301ea0494151452d84823c02004c1911e12043c07780f500120a8e114816a80b703a403d800506621e0c02d8777054611ec2968f8285473e4c7bc810f00d6050c151477780f61ddc23d81c31ef609047aa477780f603a41988445000a3e4c087882b037a3e743b1cecb006e1ae47ca84a522b21d7e88084f0824703a403d8445000a019c7b1814310961d8c02e81230eee3d243af8e208eef01ec02e800507fe019c0a1884b088a082c33c87fb0ffa200c88c91dd1f0a228407780f500060a2c8ac8e31094a38bc3558e368247048c7a384811e81048e02e83ff00ce050c222820b0cf21ff440191dd024612043bb8e248247048c41547638ec61e0e7a1847b1e8d1d8e1988f6300ce082c02d878308f61d8c7bd478380b6082c7c988a11c550cc6198847b10bd0cc67bc84771ed503a603d8445000a152c41c8813081a121c03580e906621e0c002807b0a961034243806b0286212c222805b1e8a001403d854b081a121c035814310961114385871118c238d470a8e331c6e179c0cd8169107627e2198c00500f6152c04983311e921c2c388810f0bce3d3c7a68ecf1ea10cc603d80930a9611140028331021e179c42081bd10b23d6c38a8fa31f4e3b3e0b489b790762692420cecd0a0a2682198c005021e1c44385871700b600142f384f51022203c88c928102660cc40de88591ec23d940b480f505163d7a198c05b1da23b54769816901ea0a2c76740e980f6152c41c8813081a121c0358445000a0cc407487839eae3d22074c05b0416050c206878301d21c5c38588a11e0e38d40d98e36866301ec41c8813081a11140028093036e06c408785e7108200142f3854b090e21643308f5b0e2a0d7c1b28fa31f4e1b040b4870110760cc44e089b707ee0bea420c7171d8604cc42087f2907320e47a98f031dfe3dc628f819b13ed3d4e002807b01263c0c77f810f1f213c0e03d8445000a19e43fe8793021e001427a85e7000920e641c8f031e921c5c3858f3f1e9e06cc7a84f03800a019c0a1884b00f6111433c87fd0f26179c27a4839800a01ec22281b7021e179c4248f490e2e3cfa409c54b00f6001440988391eda3c0c3858711021e179c0cd8f731ee23dd40b4883b13f2024c4d2483980f611dc7bd870b0e2220e47c0481382c63e8423b8f6d0e2e1c2c38888131ea53e867bd87170e163d547c08f83036e06ca7cdc67922f213ba7c8c51f13453e3e28284149f1b1aec7ce4327806e043c05184a7064d1e0e03387829f173e2c0a1478b9efa)) (q (ReplayFast.packedGroup 6 0x186e01981991bed17e686582ef1d6601dc84180331bee0c3c79c8287213a043422987610ffa477402f4133806637dc30d902302663f8412185f88c3700cc6fb824b0bf3430413c82048267350469f813304f208848e485fd0bfe0b948e28297002e08c41088323075113363b08431a2ee0212099c2ed0265105e40d8592882b16542a1433382f204ba140c06718bd0816318822081db0164940924324ea03b20cbc5050ce904ce140821c81eb1964318920d0466088c20b8220818718f411140338bf200ca02dc63d044100ce0198333018603d47f0403381863f84034805b1dfa0ccc759866524be08cc14380331d0600ec08f809908ee11ec23e905d216a430484e81330fde4a0438b902306523ce4087805e80670ccc759909d0212030c7f0805b1dfa00cc0518069032e179c85a847b100e14dc79c8059024a236c46c419780b63bf40ed83331d664274084803301461dec24f84a720ba010423b84248187016c77e85f90c8e42d40cb8103023e427474181a503b6179c42490830862030c3c087950409030e02d8efd032e047c741803306663acc05181db213a040c19380c320ba127c11ac0410849065e32390b50bf2016c77e84cd2182065c03387b120ba00dc282823508fa427484186790ff6446433a84150c3618a42538fa91d0600fc3f6c279044108d60cb8067013208d401f902304723ea20cbc4cd218217e402d8efd1e72065c841806b08fa1ec404e809920ba00a401f803b1f523a0c31488130fe9065e02d8efd0c8e42d40cb81250bf2194428f87ec899b1334323c5f900b63bf43fc848108f6121482e9083213a430401b86790ff644648ac8175093e3a0c08f880b031a070c323480b84f220c23fcc5f900b63bf43fc811f1016408c0e18777218220ac0c98f3923ce00fc418c23d1f5120ae77e8e8303b6278411e81e51f520f241e38829807e0872405c777048243023fcc5f9044e482c811809d03723ce419f830915591fd611c90228bf317e484e47dd806e0ff4092880b028917e622283330bf242d4233844f08b64304841905d00d6200471486b10f17177491d45f98bf243043bbc6bb219d17e6222845108ba420c82e806b008247c404d90cd03861c4c811405b807a016c85a81bf0bf2420c035847b013517e602d90b506663acc02e85f90206047c84e8e830eee1e2c7f08eb510ae1d84865478b80b642d42fc909d0eee0ccc759811f1d06040c786477788a2111c8608fc320b917e602d90b5037e00f43bb8fe10bf202723bbc069012917e602d90b50902417424290c1213a0ccc759805d0c8a111485d87fb223205d4741803d0482408c11e8fa904f20bcc10e405b807a016c79c8067036202541998eb3007a016c79c81b10bf2420c081909d0bce113c3bb8fe11d6a432c42187608eef113c42445f980ce0254081811f213a3a0c2f3809b08634274222847708fa417488b90c080b7427401e83331d6617e4860843100b6420c035861f88fa0262218c5e706663acc08781630a96047c74180a30862420c035847d100217742a185970b4e455c2658acf1c52116c82e443180b2113c28f861f086117e61998eb3021e01642a584670bf2047c74180a30eee3b14841477780d613347f086650ec70acc11946478482408a2fcc5e706663acc087854b066613347f08eb5136d016e2f3810f0a9610b402d433380ca0474199905d00821ec404c80952182120485a85f90ec63bf22fcc065023a0ccc82e87b121821ddc7418041013211dc841909d090242d42fc8f390a8a147c09881150bce076c4eb884d131517e60988065023a0ccc82e87b121821ddc74180410132427424090b5012a06dc8118829022a179c0ed8fa90c7a088413b81e5236e2632199c11d00ca1fe422283332046191c7f0882b012a06f40e181b71dfa42d479c878b0ff617e43fa911b0fba3a0c3bb90c108fa420c328856a8bf30ccc8118065023a20ac04a81bd1dfa070c85a8505006e1fe422281330cea430431485f91f511e2e199902300ca04744158095036e3ce40e190b5037a3bf43fc8445223244bc3c587dd1d0520ae3238fe10ff21114014803f007a3ea477e8629047a4304242847d216a420c28292150ce9191e19990230ff2111408e806505de07ac14e90c10cca08bc3109083060e0ca479c86470fe302543a1c00f0201191e03083fd037a070c77e90b50a3e1fc2199c7f9088a01946a08d3f10523ea401f85f921821ddc32382411d063f840f5829d0bfa199411782210446420c161827704de0ea41998f3900c242ec3a1909c8bf3019408e803f012a1fe4222840d090a11f431890b521064274110822304f20b3c74184c9094e17e477e81b11e72151408a851f139917e601a81910a0a17e40a3c1470fe91fe608e8065013a0264014803f007a00ec7d48efd1d0618a43fc8813204620a6123823921820bbc7f04813838608d485a8f390a0a1f7488e86748ff3019408e8099007e3ea404e87f921820bbc7f082392046070c85a845b21391fe612384612046070c85a4147a236076c0a347b18082120c04c478b806e141420a8675093e18a48f282791f51191e320864703d63f823bbc0a9007604740328777012a3ea413c91c901c6037c3c1c151078e17340f4477780ca047411e8fe1053a46b23b1c717037a408a266d0b5047a09047d49023013e) (ReplayFast.packedGroup 6 0x2b4a4f8c36510ce1fac43187c11d2629dc1d78ed507d628a41c181db04d127261d783d322ae15bc5658acd0baa1bac39e886d10ba257c568435986b22b424c5c5d70be50d661f489c913e207fc5678e9314ee3c0c7848ad307a60ebc78583c7153a0d641f5898b0fc53c2e7848ad307a60ebc3ba80d7159212dc43387eb06ce0faa784c5cb24f13c0e2df8aca9dab0ebc430886310ce1e8c3e087eb07d60e0c1c08269016a1dd442683c702622a7436a82e09d273b541f48f03139227344f88e151d251dbe3b788549e0f206c2874ec5893a3b12782c6e121793c0e56881911daa0ecc15c899d21c608045148acf079203742e58ac9159643a40f485c30da60d6c3e5813110ce37fc3f5838107d51a1e34586870c313c061e98e278baa389a77fc6eb1dfb0f4c39e4ed5856e2aea769c5d310813b462c485e89d9f04740594ecd89f2153c375850f10d21cf2763c5c90be1034e0698ec69d970d941f54ec78196009a762c0f7016516862d084ca9d871e2440d8eb38942142a74ec63524a13a6e87c87309d330b0436d8dfe9d2316fc38d88270e613a3e1f590eb0e653a1e2e58e869d131d4c2fa4e878a0207a402180cd0292009a6ffc3b91bfd3a0e11882730d4a137232fc65f046138561e48e14903f207c3b782e29c631e9440f4e2b8fd62152713c6eb0e7938562e587b09bff0b843d18df790c21cc26a0c6d70e350c5e11483169a7f165c8ab4c618ade455a62fc5cb13ad317643287b90bd1316e42086d310da21748b14a198b7e1f2a509c0752245275e3ac91ce939b27c40fd899c939328a455d81f113e126de8df8266931b196c37d498b90ba1f2a4afc5bf0da61cc246cc6d307dd228638d885f8ed621ba42cc81b0a15215e2e58b7c90931bc439e484187ae1bb439e4839876a16f405f8831827e0782415c6590461209e3b588609027209c439480b8f6a21923fdc63b043d1fe6430876b0e411fd643187b309651ec606a91988f2b076c7704785809208723c0c631043d1dee2e5910c8eef087c10e85fd001a08ca3bac5cb23311d861ed836f07f519e63188677807e088233ac47d1ed1191e27c850a82cb14240b2407b80de01ea30dc02d08c6065a25fc63d009a088202fc045044100ce0198df700be3f843bb82432181055e0248156864712fc18ec047084909be31e804d0855017e02f865f006637dc6a08d3f053e08cc1188017001a1ac4860824b0492408c7d48323063a1e041d4826f0cee08422fcc53708e6201a266c63d009a494223ac5310a5616c20d7c04b21b90676268928682af18c41798222826718a48b040f585860cf2060c62f08fe19ba02fd0cb006637dc02f80290182430407a81571d06011c022804320ba3ea477e823b048a18a47f090230cb20bbc1878eb31e72014430d909d021a021409987732106446433a81970a1242d4866847923c1055e06090c1005200340198df702ae3f8411d8fa9009a012482e8efd033a420c84e81a1086106760198df7033a044c84e419d835e00cc6fb8055033a0212192c65708f219ba0d7c0331bee06540d38f3923b242d20cec7750f26427425384f082af00cc6fb82ef22823acc143805101460414926908302ae0214941877082af00cc6fb8157006637dc18791d9204606bc85a40c1805200340198df70486092c1248fe120463ea40268049008a417477e8e8308ca03048418057033a3ce4194822f050e0a7475980a3020a49320cec0331bee06542fc40c18c4200cc6fb846504923ea4125902304863f846a08d3f0cf24a443328eb31e7247140288105032a09dc1768085043e1dcc31d91192556433202fd0cb006637dc6a08d3f00be3a0c060819d1f5203d48608243049611647f090230f0a420a0cec0331bee092486080f5899a420c0198df72436417422f909c818300cc6fb84750182430407a8fa9047609147f09023061e055e0cc8f3881eb00cc6fb8d411a7e18c41118221078a055c79c80f51fc208fc811826f033903d603980f4833b055c79c81911a8234fc17283a907da0c941bc4157806637dc0ce819520460bcc77e40c1806637dc23a807d032200ac6a08d3f0486092c1248fe120463ea414b801900ee01cc03790831e723acc0ca80a30ec23bf43fd82f30efa08740ab825d03b2030214bc781238a17f4111822105ca09bc14b83a9064608ba23ac0331bee00ac6a08d3f0c8e420c3bd8eb300a2041404287730ee21df494084752182090c12582491fc2408c7d4878580ee19948e2878184ee0bb410e4475806637dc08280a300a211d47d4823b1fc201dc904914088eb00cc6fb802b0c62088412e80c5093e11d482e84a7213911d623a83368ef700cc6fb802b0cf2430484e82ef02263f8411d8055047e3ea404290230c621dcc111911905ea433432b866f243611e482e916b216919e603880331bee090c7f0829d0c9719941194647806637dc2fcd09d0863192c02b802b022610c485d44cd806637dc229909c82670144266405f806637dc0998fa904763f8412490c105de3acc028824520460c3c79c802f219617e4317905d021606643238287213a117c02f8785010917e60198df705de3acc028830f1e721964865810b0332191c14385f9241a0c1c076877124de0212323c30f1e7200cc6fb819905de3acc085914100ee420c75980331bee014484e84530999)))) (q (q (q (ReplayFast.packedGroup 6 0x16c0ef81688ee707540eb820f00ee009a30fc1df02d2031c5fa861f023e2f0c02dc1df00b631a42d785a50476323403b84308c3f16742d784c503be016c63480c717ea16948ca800d00762f0c11d8c8d086320bc26f41df83be031c5fa811b00b631a41508065178601bc30f42a18b5e16940eb8101054213620efc0c717ea046c0b281d700e20ab408041658b5e074c2ce81d701ca037c02384c482af03ac26d405b818e2fd413c80450b5e074c2ce81d701ce016c26240c7927e305c0ab80c7176a32320abcb7503be2f0c2d7859d016a132c222845f014e333a063c1df178601541138b75127e305c11f91b11962055c61980c700e201b46768c43032a10c469b40c796ea055c619863103be2f0c015811303aa075c8998ccf094e076c0d080850ee644643be8165018e34ec12e90ee96eb077c5e18c6916ea09246914bb5853a01bc4178bb496eb24fc60b8b7505de32325bacc6903be08ec5e1461f847632320efc93f182e16bc2ce80b50996169403281df05420a7408e8c8d09b2101c8ee8ccf094e283c634823d1a4608e4658874d1a2a116c30f8d1523ba333c01e8c3316ea11f411e8d22941f07540eb914e927f24fc2d7859d016a132c8e68bc30b4a03ac26d91dd199e129c084844508fa11ec6918d15141e05d249fc5af0b3a02d426591cd1786169407584db23ba333c253806b080e137c8ed8c8d03aa075c49f8027007e31a411e86b11a4524fe49f86b108ba348a8eec06b0082456423b8605066d476e8e68bc301d616bc2d28eb509bd47368e680eb0b5e169426f80eb0b5e169414f91bd09b5473607585af0b4a46c435884de9a6f1ac469b51b1991a090c6914c99822a32620efc1d700ca077a86fc45304d93306880916097fb11ac1364bb58b5e16945da48b98b5e169435691b111720a745dad1bd09b122e635c91b10d6e2ed408e88b917a12ed635c86b72362437c2ce85a50be632645da811517f92ed60eb8cfd19022ed40328101055a33048cec23d0009437e2ce85a50be6326408b811117d532660e9919d03a6437a45ccd3304863262455c46508da331a448c1d3238a22ac44881ff1171471646991c383e222528dec0770c95349e3e087e698d731ac1248d26a3631ab48c0519d92f607e44d251818b5e169426f50dfa1be2702672c46104d932f61368cbd2302112c2308ce4997b32f46658455198d46068c08ce8a323180c3028026a3031124688517788a2117465e5175880e1362660c03f198145ae23e866ea2b307540eb84050082009a8a8c4471995453e106803f004d45362d785a5228f1aa426c51458f0e150a89fc165242230aa246c48d04d926ae05f89aaa27b16bc2d284d8a26f07540e98158a26307540eb9228a25b111c13651238c0e1a3a890c62b0cdd447e0ea839b0742061c0c781bb0675446e234826c8ebf1d7c8b05117886200125d6cbad009a01045d04bad975a00fc62a510b8a6a0cf2884c40709c544162d785a5080e136a660c1d503ae08841068603004d2f8e66084a9094a2f8a660cbeb09563302867c201219d43be17a821ea1d31a143448618a1c7101420484c48dc718242fe86e2a1c3174c56350df9336433e0fb8a26a19b40f46ed844d20d136be223845f1b5d432e22f845d1be943068228dcb08d641627cfc0f9087e13723fac5c30fea3c0a362c6c505f53d2e0a88300939b0ebc4e64d999b323e7c1218f4aa16b3a74893509d80e215227b3c3c71ecd420e03883f4896f16dc62e84b6a0bb1d4c811c69f1f513f862b791a290bf1cf442f8d4186b635027e1c3e30e013ea61f284329f4b172c8734fa181ae079a7cdc7590be90d661ac82649f23198c1184f8f816a07927c6c5b90f953e2e12887da9f1313f40974f85807a02623ddc7c50f753e061e0837107f53df6037822e9eef0c44403833a9e0f3c1c4304f738bb248ea7b8c7a305bd3db63d18f6b876a085c1af82e29ecf05440f24f5f8c6e08827a1c3bb10721b6c3d288671e053a4e2e58ac89423156c5084acfa2ca0fba564c75724ed28a631b821e939317248e7426d9392218c3e08e9304da2aec5688f5f1ece2b3c53b83bd05760ac44ce8a8b03ee094451487db1e862b2413285cd042e43a24e4ce9314ee2b441de89c89ed3442416f4f678eb229dc15d82b1133a2a2c12891cf0b921f6c5644f5f84da2aec7af8acf0eb20aec4ce81ef14523d8e2e591ce9ebf09b455d81fd057626727accf03220a07827abc5c924f13d4e259858b0bd13d3e1c382de9e8b0b041a582de9e8702d405e910f15913d063e18f398eda0782786c5b50ab617a2785c0d7221d2ab62ad850e939b0944134426d9d2609b44e6899d21c606441008a29159e172c874835b15593c0e33f85c30e692b4e2e184b6955b29dc2e58aad15a12b2e24a84c4955b0ebc93c8ad307a60fac3f1885d1393257c565426d84da2b421acc7a30f7d09b64e48acf159607e4514835903223a4c53b83af12be218c43387c10fd63c0c54e90e902a20f1c2e681e5159202d433f83af04da09a410a838307d60d141a782fb05862ab2781ce9314ee0ebc565895f1dab219c3f588610f460ebc1ab82170db60fac1c082de85c30fac1c082e093e31a8407d84de93933a4c53b83af1392172c51485c9159202fc2d98ad1096e21943b681e10cfe27c24e4d1cf06b23a4c53b89c90ea6) (ReplayFast.packedGroup 6 0x141431381470c35051612188ab17b630846498c7b2422069c31540539a22090c642405180b600bc31b827b043e0b3c0a190ef064a1df40268049005200340228215011e16942d5848d176a44d42a1805302d201446098c111802306c60588ab028a48420b4cc3f187a1c2c622405180a205a46888cc717de30ac68d88ab020a06548bd913e82d305a42908d2f19b230d4310861b028b44740a2416991d205c461a816917f105c60b8870b185d05c60b4870b17e105a602880a30fba332c3888cd480a716942d5854300522eb45dd8b9d172a2e7c5cc8bcd07fa0514282812501460164290878f12ba1d72017c143064a023c507802f177e05a40298bba82d3023c5078bb500ee05a2029d1350e162f32017c3250286023c507848d180a10c40b8800d00de300c0178103020a1d8c5f8402f864a050c0478a0f091a30142188d1102e201dc674851f08ae3194017819f00a6498a0b8c3250286023c507848d180a10c4632802f1a22067c02985a50b5644d4697854305ce05c43b88085088a115c4038ce882e314840cf805322be4a04921874919d246f492f8287053a0c1c601925502e10b9e1928143011e283c2468c050862040c1738c03021a33f2246c1d50b4a16ac039833506524a4429f818e88630c941248c63011e283c0a18431091a307c0d3846d0b5e1694271800d008e20bc5ec8c6b222e315c61391bc89c7014c192824918c6023c50781430862123460f81a7005a1014236820f0b5e07542d2859d0b56075c3b98027130a01bc3228c030ad6200c3bc8085020604143b18bd8891b10140258773091e3a72218c24918c611b4507848d00ee44d43858c708287023c21884e302862f7a271cba709c62efa218c08f08621df2315c505028d10c6218800d182d10c63258bbf174609045d34325811e16bc2d28325117210c43158c3a9173075c3be8045001a1ab445c82b102024602218c5af0b4a283c5da84310b4a16bc8ad8a0e8ec7074c0eb8bf4864b0c94621827f0ec600343be808f1872283a621c763001a1df404785a518860c94507807700de1b9a192c62b064a4532621c763001a1df404781d303ae039c61c86b7141d30e603781208ec71d8c3be8045057622e23b1c7630b5e169461c8c3b864a451a61cc08f141e305e41785a50b5e2ed426f4bc3809644da3b1c08f0bfa18ac31b8763141f2f0c5078bbe9807304c1248c02980b30fc1248c38974319a4136464b8c962e825efccad049231420a1c24b02852f0e5e18c89047631925e1c2430492312a5d0ccad048631da507cba3047a2e8249fc6350845192e125823f1911138e123824b1741050e5df824518c9023e6128bc3011e09b40a1820f00d2456435b84e30cca24fa271c1431d6a16bc2d281eb0c96138a49fc93f048e45dc002493f988633f2325c0690c95222e0bf81c882872f0c6128143127e1adc507408f978630940a181d50b4a16740eb808f127e283c23e84850be231545ef823918c600142f381ad11e2305c04580910542009c4458c0297bf16742d285f1190a32042f381ad190207540eb88f1182e022c04882a1004e3014445c10f1115023e5e185a50b3a2f7c203847b0ee617c401e808f0122305c0d681a318550b9e0eb82e697bf3ad489e4bc3828616bc2d28c3b1d6a31cc5e1826d191a13642d2859d080e11ec3b985f1194e00ec0478c9917bd2f0e034820f22b2192c5e14c8d87360e4c35c83fa98e73ad42d785a518d30bbc26f4c3b984a050c49f86b719592fd613f80de97d70d344cc4bc3995a32842258c9c850718dc141822096eb235c45481f911e9283e6328239191124fe49f82470482312a49fcc51047a31da0a1c5a50b56050c0e181b716ea24fc107913522b2150c5078bc3100e32f25e1c20f03aa074c0eb8093012244c4013920d06de220446b81f51151283e0e185a5036e16ac89a85430b5e19d48a3493f828606dc0e185a50b562fd449f862b08fa451433a493f96ea2fd42038a0f0286070c5f58c3b127e283c5f581d50b4a16740eb85f118d209b4048802711e2179c5e14c6988b6118467e4c3b96ea050c0e185a50b3a456423b85f104da15944784bf596ea05a408e82a097d72fd4631493f927e31ea448c45504d9050e61281430d7231ca0a1c5af0b4a075c448814317d5224644885af0b4a0194034806b00ce30ec11e8c3f0d52138a62ac5af0b4a047426d4c43a2a233a2325ceb50b5e16943258c27853a137a612c03f0ef9308e8cb89729367047426f4891936622425f5c6ad11720aec158810109bd26ce4d985a50b3a1ae42f949b3807600f402085af0b3a315413684c717d6310c61289b3184d2fae2d7859d098e09b46118193184a26ce0c981d313662faa612c9f909ca27ca611cc23184e111c22e8c25185e18ac1924c55801a00f42d785a5011e305c621847b0542136a621c19b032630aa60bc1d302c225ca448c0a5182e025415d81d703aa026c2ce9105004e16940b4847b11212f0e5e18004986707540eb9190912317c44484c1780d602940b44bf59a2208f46424bc3990208f467e4b758b5e16948ae49b383b6276a4d6c44904d924fe62a823d19951df613d8f5e8c3f26b405f89b283bf1194136405b80b63402063c44d04d9016e2d785a503be136c02d80c717ea187c023840503aa075c0358477004e1814928405b9786)) (q (ReplayFast.packedGroup 6 0x392c0888db0812b00fc04a4e97803e006408049cda1ea27342d84147828e008c0804cad995a092c74b4ea79d1a3a9c1248caca3b73a84746823d1d4d20c626a8486859b1b2416643b7876e170441851cd845e261403981c4a363073c518519586be2cea8c0c5cd029e46028c9cac303ea28c2875d0eb22cd0b4e0a88f671f020e5c02f42d1839e0b4416981e0a32308f46ed518181b6079a8bdc047235545de27d85b0a2d319848b451758042006c080471b8dde153c38d515b8dae2e325a5c6d316951a962f0861912ee1a943a8515985960cea8aac2c105bd05ce2ca81dc82df1b6c2df813b1bfd001e0b9800702dd3dc621b848e9a8300ec070438b9ee20e2a14fc495053e137a62bc3e318ad1e8632b86188f3713e428644ef8a9e3502169c2d505a613bc13242d1876a0b421c3c7a307150b463cd87a124da1f041c382d104c90a5609d8eda85230a541c18290a1ef43ec752d1031c4d3a5e1228e96818701340614b91a1ee0b7a1a6c34d166e0d5c5a9434d868e0d3459d4b5d8022006404a4b5b97222d6c5ae4b918dda1bbc5c841059c9636c40828ea4a2a31bb4450514f875e09a28a6c017001a038a8a3c023002a037a8a2c03b046d19ae3358439091544f61e3913ca27f447401f82faa27b054402f8f66901719fc273840f096312c44058ad2a26f1a8491d425f84be1cba89ac6310c5a0c02899c6630e01447e8df872ea23b0bec80b8220973f1ca45cf5119808601141804f038bc23c0c18c91178b3212745dd5101a20213b2628c6cf107d1d2e29c874b0c1e181c62848139026149288ac4fd0b61442617f901722a944168818c9c80bf405c02f82fa988b1b3462250f190ba257a877c85b12bd43b63768c10a02f0bec31d82fe9e07178434e849506313a463cc8819095e3a1e2c6850a9d070ef41348e29a37e1cd260bc773182d125e24b83a89a470f7c6914d9f84a209926c7c047237535be1ef87551f0122ae8d6800d237504ce25281328ee70ef43b991bf115535b68de84dc9ad70f541ec8b5c9a770f645774d378c6618b435e4d2f9b3e363c1238da49a5733540b5833c9a471d5460d4d1b822635b268ac7c104c9214642887e49a2309e417d4d0186ca0da45054cfd88721372676c495198d33a62cd884896b71bac5ad4cd98896373266ac2c30671333e01d8094999745bc3964cc7886e32f62ee84d899631b741814c6598ca36aa341c671108a1a0a24cc5dd093132b66b58d6d048e35ba653ccb91a6a091c63a47f180ca1fc23a1c0650e860262650c3f30b6132761ec8e2699330bac1d44c939f7236ac1228f50991b197c7c8874a991301a40b54c8580d24832640c08117a531ee2a890f098ef17741f186f918a931ce2e184a90e6531c62e6818a98d73e44139822f00e61512632cd9d047a37d2141c1670de20a0a631c39f0605316e1d9873098af1be43a84c558d3a1d42628c5df0e01126624c8540989710dc2444c45842a0bf2621c3e318371a7460d4c3f8bc248ea61ec5e10d3a0c6261dc06500da071a34fc43709b914ee34f853a9873084c5e44c3589563faa2d0c5950b4130be0328098985709441334c27a106137a610c04501c5307e7fb845920050c5e3cb87c504520d3418b4c1b8bc210ca60bc78316c5304e07f929c98231b4c2b18e909817085417d4c059efa3a0a18bc317070e0a32601d1ad001a46aa345c6dd05f9086e1e2868b04360a12600c1d70b5e136426f843b02012fe636e82fe97eb44543414bf1829a0554013453b83a6178424a85cd0a7613625f7c63b0db92f7e1e88a9297b711ec26d4bd9869e2ad25e6c4092211012617e82ff00920882213c49b084d2f26162802692ef1bdc4bb44998b4e136224bc497093208425dfc6610e0114ee39391490b621984363853b0e0116762ce85af02ca132a5ddc1e9174e46625dac3cf15692c7e1e88b1e8a53059c2944bad80de48325d3c04301c52e8e8cc81e9008646aa58fc3cf163d2e7e16383a8973b18042fe8700917322e41814b99881245d25cac69d0d792ab6023842a939b1b1c30c498580d208ba4bfc0af04210b9617283a892ef1bcc30c48ab8cfe22aa4aec7e310ba257c5a548e98f8227323f6c0450fd922e61cf8284915702f413446998d321a6c30c4849878e07a2403c5dd09bd0cc6223833089c7176427148038b6a2ab23eec5d318b512362e8848c854b01dc1524197806e065a2d5c3d70b551f3e2ec856a8f6317240c54133807204ca3c7c63b21dd1dce1de8f028ee30f243d845f980ea17e23b1c3b321d91d7680b87050e1a1c2c80a464b83a61f3a0d3c639034d18ae2418e288c4f01dc403440b809a102a30dcf4f04c916ae2ea88488887176c1f184428b4b0f24743457d81aa3d9a2b5c5c90bdd138e26f85990bdd12f63ac85f2891b153487844318766257a18cc31909bd0c960258e9c863717348cc4319a35a01c426c42e7897212f42d8428386360e0418c41a7809610aa0cfc0750622067a047d119011d067e29b911e82e3117413641698a9217cc2be4147803a464a0a2c1f913b5050e0a18977027225fa0a1c13f027625c2047c62122c1014e0228282805f016c35b802e80a301343be402f80b60c940478143005e18dc3be827b009201148778029009a087c167805100a62efc5dd87111791014e0298145185e2fc46958ccb034e) (ReplayFast.packedGroup 6 0x9b49078d950aea14d40e08751072e0e341e683030d9a3ecc53a8ac5077a1cc433487f89f6728fc0fc83eb14661f8c42e8c5a983f1a747c985e10736125426c843703ba48ec3aa82a50d721aec15c811b023a132425f8473248130160e681cb0296063a533c1f911491c6e2dc85bb0b6a299a1cdc69d1f261c6c1cd84dd03ba1d5435c8c05023e01ac5e6920f183e09b40a2923f011a139421290e51c9630d661a9004983f0de40e1808d084a09b491f84e5211240ec2558e66980b1a742f08f930736137c15982b90e36124c0ee8755024202d4136923f2466139453a8ac5157e1b4c3fa4bbfa01e36cc1218fb28e371a747c9839b09ba10dc21d85e109be12740ee8755028a024c09086bb05660ae405a80e70e8a48cc02282991a5e0db491a4273979a09ca1cdcf9301f203ec07585e303ba173c3aa869d0bc21c9c35d82b9023a1c6c3a28145247e09b4272920f180a15d463b90e5177e1ba43a8839b247213642d385490376307c6d84bbfa1ca2efc0fc8a3f145a28845198a2512be0f4418b885a980b3f2c84382431bb12d96833908708b237623a2c5e1180a05ac1f187508e373e4c08e82b90d7603e407d85e10d3a2e640ee8755028a3f44869848b091e09bc2a58571249a152c0a2874502d62d9491a81f90e360f445104fd18eaa07747c9923f028a046c15c86b901f6178c2e7869d0bc21c9c26891bd086e49142a58473249606747e8924d8ea20f341f192350e3707e451f90e5145a28cc5128a2f07d61b4c715871aa4972f8c02d5245886e3e4c07d91bd0eaa077408e86bb092209bc920d24105323652920c1f9145a156c6ca523f957a07e45154b6586da2d9291cc4d1243148d68728ac115561bbc5df4145828a27bc0f98a26977f2b1455f8bbf144d48ce8fc81f9143e28b45158a21242228ca0a2c1ff028947168e288a4a43311d42ba5209878a1b128fdc397071a0c0a872c36524113f4634e85e10e8a1b1c8fd83f306da05dc66a4a3f87620ebc1d98a3e942f15a450b4fb580d600fc04c4f9383ba1d544354f87817a02e45154a178aa6285a176c03f185d0b9617682e49e931c9c1618f869b472e743e84b658dee1bcc66a81b516c9365e25f8095092134be6cb8f3f1b4608f41248d2e9e7f365c12582411a5d368e6c882431e7d365e6cb8da3047209146974da39f6a08ec6da4d979eb63d2411f8d969b2b3e4c6ca823d0492368a6cacd9504863d1a7c9cf931bca08ec7e84b65860218e45b2508f8c721b7245cc3c5008e012c45c47d98fb20bf25e6c69d0bc231dc1f183f50dee1d42304c3f50c120fca485c2c512152efe3698ace96cb186436e820d0601242e0a5812e90d7433c4cd81f912f51c061d783b3121509c62dc8c5a842316e42db8b6483bb09c41e381d30eaa1a742f085e310d648ec5e686bb09be13742cc849b093a077415982b921ce08448f9837924421c045f88f9f08762efc3a29199016a423c8fc81ff2431423e55e8abb09ca423a5dfc751173e2efa5e4d0ff17920ea2380c3c70bc207b402f80d1072e0b141638751004e19847cf870083bb178434e886b078e1d5490081dd21c948c60e681c50a6e15d24e2c55b0aca2712916c6090bfa1b72910c20d04264882435c86b0eaa0ae4156922ba402489e1e39226a453166461e5227a1ca166461e8f66a44715a42ad89f4a43b156c5714f038cd21c82435c2710eaa1a742f0886b072e3c0c07c80f71732487218dc0d7063548761e3811b1ece48740f252218c2e1814345521d97e2083430b86050dba0de417e521993ce27cc4f489fb13ea484612886d30cfe3a0a781c86b07ca3c0a5ddc99309d229e2435c271078e074c34e85e10e4e43fc3a88bbb078e03ec07c80f71732482c5f8884903ca165c2cc80d123f61364013831110d5483e2b2826c9843156c4d04bbb8d3a17843a883c70e4e074c87f82711e0614ec07f80fd177618546104bbb8bc21a7413883c70e4e074c87f87511e0614ec07f80fd241e1d541e38bbb0b322e6426c8bf10cc20c440f2870101c600ec29a81c72401483e1e38bbb0b3247ec5cc8c21858e1b045f8830318420792781c755078e1a747818f672401482e1e381d30c1e25fc5cf51f78ad247da904c3531555481e47088c315a623ea902cad3134d480e7c58a74a3f7331c5df84d8a3f316e42db85b5170932c62af8ade8533154c56042718d3a17841f181d3078e1c9c16183a9053248ec65884df0b32126c8fc8271233147e610882b3177532c624e91fa85331a742f083e30ea2480c8fc86f3078e1c9c0e990ff05860ea40578299173232c40a6802700da01c403790d309b20ce44bf859924661f7a658c2c3078e074c8fa8cb124660792658c2110bfe32c2900c5e3233648044b9520385860f1c0a8836d23e948060ff899a9963088465851f982aa47e48fd8599109147ee34e85e109bd47e60aa83e3078e1c9c0e982c3075200340078299020203440f251f78ab628228fac2ff0d822fe250bc55b142d2fe680b8bf88feb19fc1de87f4a3df0064006815e90eb0f4c43a8e26a3db0f4c57751eb842e29fa147c251051d47a625f8a2923c747242645175a3921e140f2515b8c761b7a5a5cb4b22b62d3a5a5c6d51695051e8ba81470c31089620582250c6e13128efd00b1e2e148c7fb51dd81b2053c0f241118222045408b8d588223))) (q (q (ReplayFast.packedGroup 6 0x3b3a94ac20d0c621e82949c45f19fd442e92f910b0c4d4a3e01882a297df1ca45f74c978e521c9c33186fa990f4a3c643915b192a4a443828c96a5231ca43939286a51f101c39585ad074e168c2cd820d0e16325c8b4863b0e223252945d15b17954a1e33085350df54a1666b871119914a0e2328cc2a2b71ca417a915a8f431cac39484070f414a06022827924f7046c8d552778e5616b41d385a30b36336c65f9275880e45a2939c7290db949c62559160a4df1114266526b88b2119465f5269a4d2332422e8cfaa4d311842338cc2a4cb18f42a352639a161c34654526199b61c3464f525d90d6464c4d25259828a27e456181f11461495e65c870d1a99495692a845108ba32fa92acce10896330a929c5f12351188e3118503094a104a880cceb199a11345e04cc1894a189466084f6826704cc2529100a49f0f0c0f242198c520862926c067007a4972649cc93047e08e46ce524584f212fa8c6c65123193bf68818efca3df47bc7c242198432106a920d0251f5608e47f1523987823f2c1fd5235a2ca316a251c55b0da6170c39184f90ba23c3441988351032217428587310e5a0dfc2518788a3ab085c002514586b621d2783ca190db63c1a753d1d509b932b66568ea69d9b047c8a2461b876a186a674c5d51d99217e1e9885e85cb074c1798ce905c92c76301866e87af0f5c58e5233915207cc44c5231946a07cc4fe521f87b2231a90cc53723f92c861e983d1079e2c82907cdc108ba3792526ca4d0cdd482e17e81af05f548161de8730a213137c24e80e69eef28942d58a349b2f2aac2d58ac694cf299c4694cd5802e0034073404983ba178c024875a980b156c51640af829602ba088c8d703f222a2024c2bb0091013e2e985d115d501262f18049009e1acc26e91f30d660444024886b02e6439a088c0490d661f640b984dd0d72013c0ee85e307820adc1fc82b107e247cc8de854b0bc6439c6028111092a2b2c2ce847324313016161913919aa06d48fa411181ca0442213c5d31351013e213804e8fb3168c2d684de84b317742a0404f8d661aec6cb9109039a052c0a981cb009213742038075240a0f04910802703ae127426f88070b46301416183db05620ea47bb91bd04b233f4248804f097e1f62902d1091b2e07340a8886aa3fb01d41fa5119802e003406f4d978d66365a88bd14d2331365e884804909ba1aec9008d970d720f0426e82b1237a1b140b988492332010c69784bf044217f488c81732332137488b914d23ab201c1fa4d97856246f46cb5123866a14fa88cc495177544260ee85e307f21d6a869c24904763f326cbc4370876365a026c04d0849403e2fe83f49fa319fc7354fcb872e0e3417e4fb3803e004407140498d6601227bec5a30b5a136264cceef03b639a25dfc46520750be61e2827905f127168cf90e285f30be40f24049884e01224aac4e5133d1f765f881e8866718dc3474273a23246aa0aac67b005d02be27e83328093178c0aa8273015e07743ad837107821f7435c86bb0562012445584c9099a34ba057c27302aa07742f1875b07820dc435d82b107e2012490785e30fba03941b883c1015e15d408882eb82fe3352057c1cb039a2efc036810103ae02bc6ca82eb07522ef41258d128fbb0dc487381512462467a139c7dd092a1aec35c895502aa07742f1875b07820ac41f88049193227146978273099a2eea64ccf7d193101268ea80489933178c2bf8c99237601146ca4c99993213227bec4950bc615fc9058bbb009232662668d948fbb1aec4aa815503ba178c3ad83c105620fc491185e31932467c5d1839b1d2e056488e82c30fb932662f1857f0d8a46f403881d3235a04045df919903ca02bc79f859b1931328690289929803029c21185850c720c02024c06f04663df42fe82c30dba01225d6c63323fa1a3a5cfd21f00912936316863105f925561fc920084e707dc13947dd82c21f7245ccfcb0849013602688b882ab0554213c2b7084d1b162f1816112e607cc4bd45cf8dda29322aec5530ab62b7a213c1dd0bc61d6a210c5b70b6a25520aac6b90bc60774213919f02aa10848dd86bb09161d6c1e084bf03160fe421585fd0c720bf41618bad1a5d10860aa8427233e178c1e386bb091e466487391ab19da15e20aac42702aa1aec24584210096013443583c107f21b120aad19f02aa2122269c9730aba2682213cfd10d761ae421b84d309a207742f1900f07f20ac415b83c107e246f41cd91bb084e1244264854b23e6173c74b8c011942434c0da8339022304443eec9a90ba6267c3ee8993096e269a088c1f702220d4c5124427886e10e403884d309a212fc0808c01015e109c5cf8147083a18e42e78fb305f9434e7d99108a01f21ac7e8c6bb03ba178c3ad83f905620adc8de8fd10f063d9c8d580451a5d3f468de843700e2178c8f98d97942e365c6ca4fcb878e055402381e49f670b14650c3a3058e32825ddc5cd09891b1636283008fbb2eec4d089991352267c4d3867f0fb93e4e05d8a1e983f1814309868e86670b1419949e38bfa448a4f0c29903f2154c517474580de1d122b3c5b90b6e27421cdc00f001a0402139c2730ace15644f142738ad227820eecf930bc21a741cd923b01f2125426c8c1f179a27c413981dd0eaa1ae435d82b90236047426484bf1a5e1c6c2f1834506f2) (ReplayFast.packedGroup 6 0x1ca439584070cba186431d9284854701ac15191bd0bf720bc209c29d0fb10a8e19984a5007e007c1518c91082634642fd8d190666014c2d1859b0be2179c4e7810f022a30649408bf68bf7040c08f8bf7006a179c660441380d611ec04d8241038632d2151c20d0e521cac203865d0c3218ec00f82a305b311ec13642a385461acc69042a38e221acc6a540c5806e101c3958729041a2f045e3865d0c3218ec053cbcb0e0a1c445e79291177900de199801f0ce200dc5e08baf0c3a190c25280a7172e05d43f787f3108a1e4c3409287173603145d2829d237903165d783fd0416090441f8ba90d9e4a2a053c69100a64a043ec4037818a1a4401b85fd0c760a8c23d80a725090a8e03585ad1f6a0fd408e8806814f00dc31d80c50d2219ec2d1859b0e4e11ec35e80a724ca0fe42f8875a814f0ccc25283fd0c8618743388053003e34741518413129e029c5c242a38a1230b49228caa806f031401f822104f2029410685fb007e088412e85a3080e08342cd872b0b5a0e9c8b4861d00d60ccc2529237108e44ac0ba82a317f600dc38582d917ae110623d927e818b00fc1998671003e333431284a5088208843f6825d018a2fca220c06b007e101c1d283a30b52083431d862308f611047da8027023e3b12311cd2d06663334252862507fa19c4029801f1a26140c311894f0fde1afc41f864d0c921c546458d31065e32ba35fc5030d9e2e12320c6410ca6195432c8cf119ea31fc33886bf041620fa33ecd3d0e0a4a4401945fba02e49da199c0a519c24a5467f8157014a338494a8cff080e1cac2d683a70b46166c106863b22d2456c93142e58e560cca0abcd070e0a1c44685929119f502960298157014a2fb421685ad0b463032052c0530ffa055c1728cff085a26346839273014a340c32283ff003e17ec3c282f3166517ee3109269225612ac6838c290a122c2c4a78b850cfa1b3c2fd40a584ba1ff40ab82e519fe188400f8d03014a3414338827917da12ac062cbf524d102960ab80a504f22fb2052c1571a0609743fe82e519fe1884216801f0b5a168c01a84ab24d21fcc935877f1906090c1208bb71952029460780a3020e03124c6c621003e16b42d1863b24e61fb46818bed095649a43f9884517aa097491b8d0524d6320c121824113192f5631d82210f1e00fc654824b176d26365db809f19510b962168f7d02ae1abc687415797ca1ac44c68be500a610b42d685a324d631f40ab82e525022f741218241172e02945f042e5874a0e746038bd50486090413c8b9b1812472408f82e501c9055e21685ad0b46055a63ec42d0b5a168c5f98c0d808a09e493d84da931b2f943fe842d003e16b42d183310d6649ac4c68d251916189490a9268931b168c2d6842d17ca49ac3fe805d02ea1fbc8af801f0e521c9c64d918d0a2e30344c69256981b10b460e80a51d9d0cc6029927280bb01740848330831b09e40c6811f043a439c07247fd8ffa2f962168f7c8ffb1ff43588ccc8ffb330c029801f24e2303493787fd0f2649cc668901719b64a1c5f287ed0c76335c3898c9f235249845d7824318f94a1e254810909e149ce395863704f61a3a8d4c01f072a027c9428cdf03860fe48d4818d0bc61dd48cb84f4a4e310b49398c9f048249c2939c667085a02945d7824324e331f403d8f7c814b00fc032811d014a02640e18486a4df0174950526b80f6136a0c6c279023e0632922c3950b360bcc0de924502b6047c8cc5269806a49c2932c7110e2e32da655c7131955498639487270cc60cac37e5245807e0bcc0de917396ba0572767cbd30486326a16cc70524e63472053cc510fdd007e222801f1d9e029c16c917308a611346615173976e111c5d742d9803e111476780a705b22ecc65f845f19c13b3e22284cd00a716b42cd84c700a61312664d26b1766112c5d7416182c21b144d240d3a402466c4d240c3a2e62edc22c8ce0803f007c03285a305b216b426d401f807e0b64222809b003e1014301860b044611141ca83a31992495494991e100bf33ac666844719fd007e222803f01360e541d1801f248a4a1c061401f888a00fc04c9261003e026c16c839507460834664927f03863b3c069805f04393b3e01f84450b5a0e9404c8ecf24c300fc22283a30b5208340138441248b111401f809905b233248f3c2b9097d339e233844f19d5332666491e719ce111c67d51e788b611246704cc9997e330c2278cc88883479c93f812e85b3111416c926f0882491401f806b0136499493481c3016e4982932d26f24ca1102943d1f12525491694a9265199901462d6859b00a24914265526fa50e4a5416c926f19994a1e16c844508da133439487271992405c9438cdaa02f1c343828c9f22b6335a220c2d924de2eba16cc4070e561ca410690170c32110480b82d908ba11842328445176e083420383a5074616a401f8fb5044233ec8f3927f025e009c0698ec4a52749fc0e182fea02f0b6422e8465081a111431d8bb724d2341c01f806b0136070c599c71319510b6694a9293178200fc94c86370c7634b4692844500d6026c20685ad072a0e742cd83a319fe131422d84a51a26479c93f81c3016e310419e8c31202e32bc698830d05b22cca94cd29525262f04222806b007e3ed420383a50b5a0e8c2d4820d044233fc22d8d1323ce49fc097802701a6)) (q (ReplayFast.packedGroup 6 0x5610c80150812007420384d90bba1f641364015803a101c20484d9198e13742f0801501f6231c48088ef220a481a00ac407003a467c00a802301c6086447a910d108d08fe00e84071ef9086600e8330820311442358dbc818b117c136401d820223d400e85cb13ae031446b418da2062b4a062c10111ea00740c68901018a040447a801d0b96074c10c90f511f61a44308860307a618544408e15070e17cc461868f11c2481c357867f10b6106c6928d3d21ae1c1439d40c5818a226210cc1010bb223d2088c5bf09f204ec78340c58222007408088f51f4a03142b9856f031a152c494894d128a244c4a486eb0baa217a088c111003a040447a85cb03a6031420384050d5e0b641ca894f037e07a2088c10111ea3d8c00ec10111ea00742e483330d56473a00ec8e1003a0adc262401d91521314301801d002a101401180e705761ac44178221022202ec11f8219094a108211fc0150c060884308868f0046039c202823f1cd5044600a860304421844347802301ce1014088888d110619fc11f44c591ae1a7408088f5018a1a44318856f0c92216c86b890107a61312324c79f0762239c4af88fa898b1cfc2ea88ee8843397471d823d1c490b9608e8002847f08fc172823d1ede129c71742e5a0a6129c73d423f9f7e129c7204219802a180c1108005080a0864130890909563ef411e903c843338f411e8e68822321e4011801501c2223444386110c06220c34780bf1fa10406350811108421a4411f84c50432174c203801d0812008c324810110e6136c3dc85dd0aba17a210cc2bb127a044421086a1047e13142e986910c9221cc3dc85e90432152c1724649a43e1cfa10cc5e9043209b211fc23f0c920aec49e46498c9208fc272826d080e101404986b10915192608888e0847f044411f44c5840a2402088c6b302221ab48718595080a1324301840708121ac484c926b0fda46747e741118812101439984c51776132445488470bca48cc1028901016a16cc2f18691080e00544e784e111f6044447388c702320efc1ec873f10da1e740f083b70262233402486488e671a3433d8205120223ec58e886d10ba16e439983bd11852c762e986910e7e0f6435088c696172c2c58e90c90e12407a58ec7050e2640aa585d02921a21c3486346318c6222a24e7c8f5055e04424c6d0cb2181253e66491009083210446b4847908e22a249ec89903fe235a45ec89903fa220245ac8ef11ce23342a684f91e0d211e0fb8880908b11646df48378f6620da420c201110120fe786911308611ff60ee8c1a8fb315d42fd479f917a10c445a477f8daa40a2367c36b07f5081620384090bc2081235fc5c10dae43ca1c3c409080a173406b84c685bb0e1c16e4687844234ba340c5cd1f4119f636986428cf31bb4338c35304523eda324c3c106e23e041cb82b52239190e1d98e9a8c830ee487c8a188c6f12ac737463191ae07c444c46238e7a0e9e8a585e885cb101c20282e4818b03141d385f48c2b07ec46b418d83a6172c0c640c58bf6101c20280c48c17175c2a04219880e086430a844908c2116c83445fb8bf6182c10c86148c1717ec22d8461089211143058603080e19bc8344615880e101430a903108ce40b230ac455089e40f22fdc4450c16180c20385fb0c2a19bc8394615880e17ec202902f08ba419a2fdc4450c16180c33784050bf640ec22590868bf711442239046843311143058b1c807300e410c44f1a2a2210220dc6030c2a1b721d3c6af06610cce2e490e2866317645cc43278bb216c217ac46519b10bae1b682ea85cb024c24442d98bda17ac87a42a38f3e206c286423f910213a447042058d3a13620c6c7270bb643d20bac2b322810316243826c814b142419384a70efe1fcc20d40538aae32c2028c4e5247d00de2d1859b24a5007e00f805104dd007e052801f237a01dc2fd401f818a029494a80370666007c0ba8ccd0062189425291610fe61e4c27880a5252a00dc1998053021a044c60a928117e505d605280370486092c6438c78818b029494a8053018a00dc03c80a5252a05d424880a5006e014c12592731966456c33e4175814a4a5401b80530b5a49cc6928243191e46f43328077105e0a7475340a580a602940ba927319dd05d60528cbf02ea33ac3108333006e01e424583fd00a6007c2d685a3094a4a3c5bb893d0fde092c1218ca318fe456c9358cf319e219c43218c5082eb00dc0528cbf00620ccc00f818d19de189425291610fe62114102825d02e908160528cbf0666063467784a5006e00c400f862522c21fbc31883fd0e561ca41068781040a005430c86590c8231fc679823f05ea328a0c6c0a5252a1ad467c4037806e029494a8bb30cf2097465f86310666014c00f92730fda33bc5f48625094a49a43f9884502eb48dc3588cf0806f0ccc052801f006e32fc5d98ceb066233bc252818d17d205d43f98793022a13c20c6c03f00a6166c0c6403780a600dc15182d924e62f1216cc2d9080e014c394820d17de0e9c388870b1a7a351c17286610d0d0e9e203872b0b5a0e9c2d1859b041a345c68e86370e0a45a468f42d9803e0b62151c03700a603169398d24806f101c1998053003e1cac394820d006e03141518ccd1a52129432e86190c7634b416c8d130a06344c2d1859b0be2179c5c142a3803e0a8c66982d9041a) (q (ReplayFast.packedGroup 6 0x104e2ee84370dcd1016161836d05fd0eb6257858d0a190e961d69144873b16f420784b486873acc3c4433d886e0962199c6d506b648d2197c0910116009a190c45109da45e495043138992102c002430f883e036c263430d89f21744293430b8b9217ca179c5e109361a8c26f4015802a1f72178c01518710b5e00a8bc885ab00545f84291802a1a92140c0150d31098e00a8c12848b00544bb4237802a16920f5c01521d106be00a8618804f005401340a584fe49ea02ec05d21621ae485c405d80ba19ec15d82b3057206bc85481eb1f2e12fc11b405d85660ae402e81af2151017684581eb0c3a3e5c25f904b048a37a408f803f1ce6088410e805d006a18ec83a90b7237a02947ea8ef504820bcc809424588ba090c9478fd50fde46f48af926f20e908de858908b20961294854845d1d5e047408d8de9092239cc264824304962c1c5938b5f0522098c1e887c90fce0faa0f5c23d04923f546f491bd066506be35d90b882af1144421926e80bf06d41904037806e017c0f58156832f3a94218417589f205ae2df8f0682d305ac19e822e82af007c0b4815718a505a600f82470482313a0abc247047a31e2061c01f196e31bc11c8c9480bf05a402f40c195b60ef453c405f803e319c01b8caf00be09145e0405f806e03040618eb50f1a065c020805f04d9030e00f8c67195e08e464540c1806e33fc00f8c67195e0e542d1839d0b360e8c06081b103720bec61881e91a2617c416a85e71682292467381db06222fcc6988ecd19160cec1858b368183168c136803719fe007c6338caf072a166c1d180c1199a030c68985f10392179c0d782fd1a5a0b5c55240c3806e168c13680c1199a010400f8c67195e16b41ca83a3037e0bec61882d50186136c08e8c2e81873104657839d074602dc698833d061a2a62060cc4119fe007c6338caf072a0e741d1840d08b6017c68980b7037e34c419e82fb18620c3416a8a98814f11b4136403784da03040b481eb0d66007c01b8c671916029c140823b1781029e67f85ad0b36344c22d846919ce33345e0806b008205d201bc0c1014e0fe401b40a78d660a040538237018611ac22e8bae81874a0c5db40a78186029c2358156850316b42d182f109bd05d604c86b9023e05d211bc729211d07ae06086b303d5017e92a805e83d73df40cbc413237905d6265842482d31aec060c01f18ea07ac67c83431a6a05d461b80c119be18a40b48d210892065c3f7915f046e326c031918d0b3e145c2fd8d4c846f08dc0f58cf9068634d40b48d2102ea30dc00f8c750182337c3148449032e1fbc8af828117a61414187853b065e31242028b788503007c63a823b0e92326c9308d4c82d303041d284c517a503061a18d3503d608dc00f8c750b46166c2d4862f0f0e0a040608659193608ec5e99125038605a2140c01503d633e41a18d35046e18bc3c38d4d0c9e05d461b801f18ea1cac39485a30b52348429f851d0c0610d44a387ff0c32474c32c8c9b0476018c5e980410502312418992888c0734840f58cf9089e343a2fdc7290e4e195437d453b8b4616a429d4435a31a10d464d8061061e312229dc30f24c2152222cc45904d90e9611b81eb0b5a168c17884da868707ac67c8d0f05b7114413641eb803e31d42d682db1a6a08f41248c9b17a63ad4313866503d6201a16dc175186e0e946a68237003e31d42d683950b460e7439383a30cae47846a5830305b614ec66f8509169a2cfc3838d2123b21bb459a834300ee45044f8874d190226d229dc015186e007c63a8d4b05b60e8c1ca83030e561ca431780c10c3234842838918874b09b41d28d352522348490d853a874b08dc00f8c75074a2f4c197823d19350e9600f824918e908de65c801f18ea08dc1228bd2850b17f437d4237803e329c11b8cb9003e31d41d28ecd0d6e0a1211bccb9003e31d411b83a58472326a11bcd0f073a0e8c75a82371a6a1144233845d19f2348466f9125221508de2d685a318d105d600f8c75074a32e4653824504722f4c64d8069007a05d411b453b99be116c68743a5802a007c63a872b0e520e945e98249047634d464d820f0cb2186431784c599be031468743a58b5a168c8ae927c850b350c687801f18ea0e942d683950b36132c5ff82850952098458344c3892a176435391490a763dcc26c86f70df203fc1fa432589960c948934433877e02fc7ac4205840a29fa210c01501a2214a20dceb71af2064c6c344078022475a1c3c6c122b10cc619883871cce129472d4387895212ac81d4331a11239c42539048843348fc56c4205943e07e453a40158432005200ec6eb10bd005620d88f5040a24041e988fb08420cc400a838711c2106c00e8407233e1dc487388c3119a19fc3b14015802a2102210c219002a2dd220dc01511ad102636985bf19d110162918d4c874f176c2604333823a1372198c015043224f447a42d987c610ca07ac3db01e9005615b8014847f0e9c76940f586d603d2044cc65047609247ef402f86e23d2a011c7cb0aa6317200ac2bb003a101400a84070046451c0444023804600bc10c88f5002a17341e190e703d2239c09885b5003a102466388b511f500be10c88f5117a005410c88f51e1648ca011c015003a101c4e28015004619ec10c826d005e17ec00a823f098643d42ee85748047007420384050111) (ReplayFast.packedGroup 6 0x6a62e585f0828f0f6486c41339b3204cc7ed823b1bdd04ce124823d1b4d03a624285f481870f1c18d40399cae40342549024804b43044c6909908ca378a010c0d718e1006e6498fb91eca08ec6dd40138186083c15982b907ee00940998013023e0fe445f88c501d2094447b88dd0cfe112411d8fe280270fdc0618121004a0084099814707ee030c15d82b90c0a004c30b820d03521ac410984e108560f3400d86e5007210d47d7849b12b100e601c823d213239fc34790c28073083c34c401b841e004c00d820d059e3d9c1e3809b03ca10dc23d82f70006110411e8fcf1fc639147e08fd900723f9a220d0991cfe430c82c90af218e00e625482610a0600e21e6c20f0026006c10683cd08823d9c04d84370006091c262c2391fbd11061e686050c2e083437284c51f5e091c8634213841e084c8cc81e7071a0f1c22083cd0a4e0ce40d8845d86be471a220d199078e463c0f343cd841e083419dd01f1f7208f47b241a98c1a181426e916b0d79051e06182b9183d04ce01083f70186181424a80d70b9a062c26386ad07f2151c26e40218042009406182bb139206a2010c02101860ae400980e7026600941fb820f041a391471b823d047639fc6b486b102e6169426e41338042030c15c801301ce00941fb82bb0c0a0834090814702e6138435886ad0a8e1b7c099823d2132184c8614133841e3f3c7f18fdf1f82299c22e8132828f009406182bb239e06a2012c0c3028e047c1fb86b309ba05cc15d820f0036009410985a52332079c1c683c7079a0d14293833b067214f40d88186879b030c1fb86b302e6051c00d84dd023e16940f3844122ae46641d586050a8e0aec35c818b0572004c01283cd01261f7a1e6c01b0882493493e8631079a1922318c935125618c419845a581860aec306801b238a06a4630863a828f030c1fb86b30d760aec107820d0e7604840a380d71ee606a20a3c0b501860aec15c82b30b4a1c0445f88f711ba051c33f859e8c930fac3f1885d028e23da2d2c90d120624e44958251077a19fc8e08ad287ef1694061811b023a0aec10683f907ee192436fc43511b9192606182bb023604741fc83f70b4a0ae410786490d333f8c7e78e450d1f098425489068c93030c15d811b023a0fe41fb85a5047635a46f18df90c2712a446e45a58d761ae42d280c30236047415d82b90566083c106873b07ee1c0447b88c521d6051a2d2c0c30576234a224c3bd15a619fc4db4435800a38dc2548faa87f3083c10686b90d6e02260448c651ea2090c7d343f78f62062c2e681a8828f237456988be81d3083c1068c651b5635c4358828b1bf5037e34e8c3e81871814107861701d2051c1fc83f707e2037c0e990ff24421b9426280c2828f051c06fc87d01d2185c30282b70026083401080df11ee22fc45281ef0172225421a88c90892085c36f8e32886b1694074414781d20ac4462887d01d2185c3028613056218340a3820f0c92043c7e78d0f045210d446746498786074c107820d1d463a7c60e823921fe0fb475446158b72317450c460386ca19f2074c0e90d3114ee1e28f4881d323dc38f80e91f4a1a3a074c44911a6180c2e58c6111c623ac21888611036216c86b85bf0c06183430b90f3026214ec7ab86fb01d2190c71386150c911f667f9901b08ba402229dc5cb002600840f4853b109916961e085a485c3218443387a30fd60b823cfc57322ad13061ad864281e3497c89140a38cbe3e44260405980b2028c07842c985923e22258c67f09611e762dc86d522ca1f2a3c6ca33143228b23bfc13103c11d368788834862f0f5418b430d8a9a0c32187c5cd061d10ce2e284328e93174c77f46bf827e1afa17ac45d05e90b461dd82d0809b24fc0264015878e005214fc29d053d0a461f18290852f007c14b473b868a3cfa165d0cf2325096e165825a8e67177489b471fa36621f2347c68f0d311bde1f283a88d8315cc2fa4631925e156449245278a4e18c448846a58ada455a351c12d0b611a66469887d040223c2347c60311a5193e0db81c30a8518ee04983f48c530d9443a46038c5218ea1e6c20f04260f3419c86028c930d6c318c34f121d18a645286290ade181430b88f70c6231842fa85c911c61b7436986b911ba004c01082b9117e039c33f80bf1d0118a631487530c1a185c3658fc3183518ee8e188a48c6307d443e46298c52185c30686fb041e084c318834506b60cec1c69221119118c647b88fd11d61bac30c88e28c2b083c109834506b60cec30a891e8c530d94314896f12d6248c377861912cd18a61e986291c4e23aa314c8a510da217447b88d911c518762ed905c8c3316fc369854f246918561c692208c2315b42fa416f858205ba301c3cf119d17ee2e9873e8b5338ac38f45a586e24882224c6d50891168e1b0877e835b1d644e441a994ce23c20d1c1a3034a06ac0d68d78834706a46d981a31afd06a60d481a11db1066e0cd85a30332068475c45a3833635fc0c98d88833706940d5819b1ae5167e43188670f821fac8a7838307d514ee1e480e281d30f4c47e4009801203a47bc4527868e0d5c49044c5898a112448e44c58daa131221ac1d30869132e35c8c1a8987130c2b991a6898b1b5c4b1449b922a1b6c4a844498da6246221ac3db078643fa20fc2452285038605e80bb1481005e00b800d01c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149e4af91031da5144621086bc8a1b1ba407a4403882600da200c639084501fe293807f0a1a16ec0e78403080223fc39285d30a21149e03f850d03f2185a288c76910ca23e41df860489af0f8c3798750861b1be494640ad815a009a03fc07f061a23ca237c5cd03a612542ee8413061e16c407b80f909fa009a20bd1e71a5d036e06780db004d0c36186855b11c90ffe05481c7187600ec01343fd82a202bc7b383cd02fa021c0e3437f8e7a1cfc37486910b49051e1288146861b0c34453846f0a1a23e41bf83ff112e174c2dc83fd080221fc472857711961e0c7b388df016a14421ffc3ff0d0216e420b877b03c9105e1e3852711950ffe4728577112e0544465437f91da18c40fe887f0b720ff42008f0b06fe0ffc927437f9e1616e41fe840106fe0ffe05a80d50c750dfe78588df0262174c39283ff11ca192426b841709ca206c1bf826d10c210dc6398be68c6307fc46a460d8ae209b2286c07f11e5105e20184010b7e105c26bc3fd080616fc286446f91f223fc26b860d08de2352306c2bb10fd135e26b86168a4f15dc47244d780fe080447944c7a1d62b4a186c8a7061a19cc26388f90c1a135c293887f0ba218c41fe8401040224b427485e9096e20d4482879907923e3c257452789ae23e403f852712c1135e03f88f30c1a23e4318871f1a46135a38fc63111be174492780b507fa1004288c4e90a2118360a888f90e3e18344a98577122d1c7e0a8871f111118360a8807f0c1a13a425188e48c6301fc2dc85c312ad16060bb817b0799131e186867300fe18c42d985810b0e47e487384c712d918c647288f90ef63d9c318477b816a03541fe84010c77230431d88de898f01fc4b084c7123519ce339830c89af135c447471f8aee2212339c8e511f21e0c318c5771195183648d89610aef16fc38f44c78e460ff420184010b7e1b6c263430d861a225a288c5e9106e12ba186c8e500fe23cc318851700fe0ff41ff85110c1a331465d857708f60c345d5460d8c62144428b807f07fe18342bb8ce31b260c345dc460d8c6214441ff8673061b16d41fe840307fe06640d0860d061919ce3398ce309022ec2339c47308ee2ee2288c5b50a2119262da83fd0806493c098850d255e17a2318c07f11e623fc0ff86179a462352293c07f0a4e24da03fc8e500fe16fc47c407f8c921d6403f44d78a220e14339407f89ae236c8e788e500fe172c30b88b70f1a25a230bc5f50a96185c2e587890a21185e47f8d230c911446392840307fe10042ea86eb104910ce369843280ff239403f87a10a96185c47c407f80fe192428882bb10ed144662f8648897b1d64185407f8f4215bc2a584bd0ffe1f743188953113a01fc40288190a22256a318c7dd0ffe19243d0856f0a960ff42008631113e01fc40287990f5a22cc3bd80b5095e170c4b247ad87fa100405d85c5095d18c632487a10a960ff420185bd0f5a2074286813110ae1fb431887ee8f5b1f743ff86490f4215bc2a583fd08021eb43d9807f095e02d405d877b11251f763ff84bd0c921e842b7854b09ae0ff420089411136250c2de894b03de1444457881d0fba1dea3ffc4d70f4219242b787ff113607bc62f88ae8fff1e8425e86490ade139c44e81ef18be22c23f7c5c10f4215bc2a583fd0806143409c88a28fdb22ec288c3fd0806144225ec5c90c92175c25e46498c9223523d0c5d703521e823eec7b3016a12ba3d0cf9b0c92135c4568927127624c43c6c55f0c2d1e260e788a68e77011c86e471f87fa100c50c86db22e1192632488e509ae1c062af826c88df149c472407f87fa0ffc03f846e8dcb1b541ad85c30c851b7e69b87d08c9319244724699884a108c006900e812f010403580968c93149c47c44d791f2176432484d711ca149c2a5854f0ac617d42f888ed112e166421b8093198e1abc24746498c9223e2339c40307fe19ca347c6eb1026389a339c6eb1c4e1754409464990fe1924339868f114e3f8444b468f89ae23b4472854f0a4d19ce0fa84d68c9307ec26b45138b2e0cf226bc64911f2171c46a84d710fe0ff420188e50da6236430b88610a96158c40d88970a26024c098813f039a0dc446546498c9223e232dd1710e69192646a84d707fa100443f88a70b9638548868f0b118202d446f85c30c772b4c33f88630f6612d226bc4d711aa18ec56485cb114d18ee3ab85f50ae607bc44b46318b8e0ff420186d30a15183641188190a19135e46a88f90c1a135a30bc5c707fa100c46c86138da645c2306c5c707fa100c47288d90da6218440d850b0a963e6a26bc8ff09ae0e141bf860510b6435c30644d7914e172c35288ed09ae2392306c8a70b961a9471388ec8c0b257c47244d78baa16fc2a784d68b4b10dc9248cc68b071e2487745478df21512293c3fd08061b4c2df91710861144636985bf0a15135e1fe840308021c8c36984c790b2164a24dc5110b061452220c5e118a910d63c68a22851b0f54114828c884301c4400405180a209b220fc0410906316212bc25701650a9e1cb82a687f317648ff43f78232333a009c013083d0cbe009832e879b004c21042d580261e8200ac01300290a4600982d48503004c93a426380260a42122c013050108de00982628427004c12241eb802607aa107c013046d06be00981ae804f004c013420d802619cc32d84d71399) (ReplayFast.packedGroup 6 0x279c7c58972910f0aec0b7437f83fa23140e988bf02de178c15d89a909a6109c4d3899319420f6425b885b09ca435c136873f0e7a221c1bf48c582de178c461c2bb02c122fe0b782b5069122b6079923c913302f47c9489583e628ca441c883017602f451b4883935625f2070c0e1132202fc4d7483f87b227a2409c5690aca2842108c3af07662c3a0b7c16f042207fc4f94211893e08423cfc8bf18d518de1b888128223154408845a38b961e7a2cfc103069114d623b8d92812f11dc04b43f780ca0fda278c3af0b3d0d561e88a8c84230844272826d02de07fc10885e5240205144f489fb0a6a0f444fe83550d221cfc436885d086227d21aac4370d3e3e7c8cf80f7002a1dc41aa431587a20f4c54b416f957a08440b784e504d905be10881452402179c2f289ef157a2a240b78ac707b2178c0b7875b158e2b1455f86d309e22aac18a8a9b0dc20dec2d14315878e18dc1e386f50ee2466418a8a7482df2b1421b8c770d3a2264555869f1f3e03dc00a8a9b02de2afa31bc0f701f20a4431b81e4862b063418a47978da6294a31bc2c90799150e09c8b38842308440ff9201028a27cc4f489fb0a6a27f42e9883f13e914d64fd85b70bba178c63b89ed069e0a244f383c90ee203540f289f524461b4c91a86e90d3a22b48f9919e89fb0d3c76990d5098f0ebc8b3435593ce27ac1ad82898766131a108c2892402051463b90e104222af45628569096e0ae453a42118bc61d6c8708211140e28348fb84b70bd227fc41a83c901aa206442e81e5141204c436991630c6e126a18ac5dd0e7e1cf434886e91f3e0f340c084fd1106150a144c8c3158e178c90089ef24b208445558a89158a0f541aa85690e4614d434e81dd06ea2a6c44a9007194a1b5416083b910b637fc936879703260a2418a45358d3a1b2c8488f9f201a14d41ba84dd233e03dc00a48c3842223144618a04918b2aac2b4823f8ba608fa461c5d31da621cc3dc91f70bd1221e34886e90afe17748f980b1114e331c34f919f00da169c44348c18eba42aa367c3db0d9d22fe8de92b70652151245ecde31e5a065477948a5a45a2c2a37ec6fd0a8905e60bc88a48fbb0f6c3ee470d8e1a1c4c85048bb8dae2b8a2a3d1bd18d605fc2a348b78bbe315a3a2c07b0e8922d630091068dfb13ec37e425b89f6096a37ac43709c10b260c082c884b71bd412d48b38f962b8a262c04123410cee19d84c50482091c7a848b19162091c11c8fcc9163400c11e8fb0898b13147d348af9a220792456c597082a284c29f48a99d2e0e6c0ae48a78b5a331c01b48a58ae20cf2230c46d08c236fa451c5dd0d961a7429a91fe809b108c31c804c893310dc24c489f881a132210dcc6304350c362ef830c8b1315c42c447098e12429244ec1d52229226e020804b038d050e0a1898912f204dc4da46f78e4e094c37b48998d3a467a44bc3c903d1162621b8588912b2a6c3e58ac49127060c0c08026911f2a3c2188a94911b2da459e86d3167110562cb841490f3268443c899a91131b4c2874845a19a0bd4422902c87af0f4c1ec83d6910f06742a4417982fa05e206cc0cd01b122160be854100d6071a441d1f30a9122062ad8abe90ff1b6c56a487d8dae28b21a4c3490bc60adc92e48798862269a43bc4e522a50d26156834882f305e401344f186aa13c242fc6d70ddb3b4c376834b1141188e0028fcd0472400a2b3cd2313f90d2615b920101ba0d242b388410c46439c0578f670b2e16542cc80cd004e05f44cd89a1132a269c1e8855b0da6316c42d90d710be10fc2a486e90df22fac91a485f884e26a43c6873e8c470d2431180dd0ace265c4ca83d10982269a311c34913351626058817d09310d26100920106922b1c9158201158a080454d920106922b1c06e8abd0792080455f8a1910ca1ee4274855b1e1a16240b5813103d248a40f2434981ba080455e85b709d22afc54483d90c462a6c56283d909d20d22311c5dd0ba6210487380af1ece165c066802702fa10fc2a4862304b10d262e98a190c2a216c2a5855921ae0dfc136416f869205ba42cc03d22e5214e6c78aca908f39b472c85091c19210e2af86d70e41207600c83f481b30364013400ba3a6002a3f6cb6d0dda2d42364d2170d9244ca38fc58b1e1915de574871f056215dc38f81ad0e3e0adc40e89a28e3f268c56081f515821fb42bb871f0c3a28bc03f8fa510851c7e4d18ac103ea2b042bb87ed108e28bc7d2871f1085211e2bb8f09145d210e56f85a5154515de42183e9056215da421cae7158208044d1471f87a61c7a420c3c923b915de5608ae7134607dc51789a30fda0adc5488a7d15be0ef4128895f103a218c88787830f8202d42bb8aa28c471ba42a58622906f1ba422048258eaa408a1f2c3e50ff91f1e3e3828c8b9f173c535481d95222b5c7c58a7c902705440e447ff829e036492747ef813a34ba3f6c9f70c6207ec4d147dd8e5244ea097c12f004d01fe1e98aea80b301fc02c400b80fe002a3c8c07f0f211eb61e88a908c6327dc31889a303de28ba3d0c037033918c63188c5f15811e3634883188f130f8c3bdc75318351da618e858510991c7e1e88b2c8de704ec77b46738ad219261b0879c8c770f3c559463195ce268c0fe89f68c2f158c36987f911b1130636a84c08c0b1b847d745a586b619022bbc21704c9)) (q (ReplayFast.packedGroup 6 0x85c002824f0eb60dec04981c304da119c7ce402b868a0acc15d82b90052009433386bb0d6e1ac43c08915099647b457e83eb0fc61f9c3de87ab06e60c1c1bd819100aa085c0028d9d049a089c015845308be3e0c90d8f7480ab2c643728b0c8057040c10b8fab1b3a3eb47a8821100aa1934407881521b61de411680850056367a012c2b305760ae401480250eee1d6c3708b4b218e3ebc1248dfc89972c1410b8764804b132c15d82b9005213dc20591c900491d96582891b16c500963ad8024843b115410e4025804a1af43b2826c89ef0aec014875b011108460818217000a13dc25482108ecb23ec24544cb85660ae435689e309961d168de823300de1372265c2b914521ae40444461871e1d92179c011001a063a0f1c1e3047a09246d441e39fba08ec6f84029857600a408f82b9056647240f182190d761ac43a2801a843334bc34e874483c70dcc1f1885103c508461da87d883c700a415c82b3023e046c265869d016a0d1448b821106e60f8c1bd91c90e4e0bcc3a2844101de283c23086e9065a46d410c83ab03c6071c2a587d916322c142e186d524691f6610b867f16de1f645974211961a2d8c1088b2b042e1f662638d271b3d11868f58d9888ab115423088e088ab116c23384691b850f2e6ed8b6508aa373210ed20f1bb1061e0258336807301d40c3402992220ae415983cb00521aec3c0891706be3d9401c8217161900a61e582b305722444081891706be23fc20587fb043a00a45a5902120121f646608ff291ff0d7c1aa88ff14fd1d168de874509b9245e59d83651229055e0ab800491ff0d7c10b89031c450f2e1b983e30796214635d8c1a87970dcc1f1834505660ae44888727088231dc374832d06560dec48a8917024223fc10a840b043e1e142ff81c712fe152c1aa924b236a0f2c0f38b4b0b66214458a8b19160a186458b4851876a214448dcb2316de2466128844890a32464597885122cd246622483830c85245e34e8093010e04745e684dc922b2d3c57d8b4516360a2459d48ff86aa47ac48a435597122d8c1aa88fe922b00146cc84a91c4238b41218d54922729fc10b8aa48433081410c82171b3219fc57649119222132e1b983e309950d761ae83631675055e7ad81571ea9244635c86e109960f8c1a6890f969640a2486c12722fd05a60b483389087213c390476f8ede210a378c5d50de1242627c854f0a49241e20591e285cb20a4172455f8abe2d82482c6bb1a5d207e09f86d7103e1afa2f0d13f038911be2f080fb12090c9606b849508de0c92482c6a72475228637588a11939240e00284a91eb924061b688dc91ff19045c1463186da18c247ec0f9004d23ee26a812091f3046c0b948f7876e38c435f48f3810e009a46ec2c3227918c616190e702a20f1c8fa91ca893315c424c458d875e3b2a0a5c14b02a6009a12ac2551d89159e4fc858d11ea27cc2b3875918be27d47cd89fb0ada09b420786d312e6139c85188e9208a1b8402688dc8acf27cc15889fb0ace0fa431882b7107e23ca47ac2bb0b1923ce0c689e691e310dc8cf86a4911313e444448e99cde0c74822458389f2160a1cec40f0abe3a1c1ce458d8b1a27ba0c6c18d1c4d16364fc88e913e6308c2e5915724f227ec2a589fd13ea170c61185cb0da610c40cb886110c615dc40d87b30d4a09b4207850b09361634098884d03d202d41e4839d095e19fc2738974832f0f4c0cb48ed82e6297c27048e991da23a2477cba10e4123b64fd89f511d710c443387eb0766238a472c67f11ca2b4a474c2b313d1239e33f8ad3017e2396474886290d30f44260479b9c4e21a43cd48e386ca459a109c42109bd05b61098442829b0f1c424814d079a4662005c00b02d91e6e2a7879a91c340f484384631bb5237e4ef8a09027e280a46ec8dd017a02ec4ee48dd92e202fc4ba48db8dde1e72467c1ff09a62af426982bb118d20962aa8824878b26ec05c8b0084370f1410d482182ce2aaa378c1670de231ea3fec85b1d8621823a0c3d90e81192610b8c2a89a707fc269452986d606ca269c1fd06fe233c46d8ac10aaa174453a84d3158a2b4c42d88210c9207743fe8abf0d960f8c27c86e90a522aaa324cac115362b142aa86490dd21bbc22083e31555236e69184d291a7059c4cc48cf856e0ae44cd48cd87c61ff2443c3611361134e0ff81fd09a6266c269888703fa26a2443c4d306fe15dc0fe82b71942216c86b82b1193a2312412c6eb0c91134e1bf82bb15822b1c15984d310da217415c88ce902707cc51744d3993a2a221bfc16f06fe27ca259c3cf155d0dfe0ff837f02de2af21bfc16f06fe231a0b7c16f119a48020b7c16f110e05bc26989fd0ba623341a4897313ce27ec27480bd0b6e19fc25b8ad310c61a843d984b31026124c663469f90ca04c479c44d3919a05bc26985df104a4802269c8d3119a0d240b781fd2402109c2698993134e0f0c25b84e5133a1a8434f8437233e2e8a1f0c3e12311235e4bd80bf132523564c080bd1471234e46686c4919f2b145698a7487630ecc1d88a32919b0acc0b748cb86ba471a443c5df10490dfe157816f82de348c1bf428f87aa0a3a1bfc37f110e231a464c3bd0a4d231e4cf81fd13e50a3e114828e8f6b16dc3dc87b51ea50dfe1bf8887118b27a40fe8994917f07cc510437f82de0aec1bf88bf13f6) (ReplayFast.packedGroup 6 0x13ce3b6877f03bb2b4c1de867f03b913be51a81f71351136e539852714f50bae50f8a33145a232451240f592f6287c7c58a3280930f041ed817f0ec20bac07a8c89009112c62ad89d4828f12542ee91ff063210f4067c1eb0315030606a832b019e0aec1a483710782051c4cf8a7903ee094451581511ece2b6c0608ad5016a257c43187c11ade099456e82150a4e06cc557414786921e0c2578d6f028e09b420981f7077e109c4d489a112be0f64293885b1332435c0bf850d0e79104e51a897b143e28b42e984eb077a1d348a941478bba0d242c484130d2203ac0a381f7077e26a44d0895f07b2440c2fd4147946a287c2e98146895f269c0fb8a328937023447940cf81aa0aec0674499912a27ea067c37f07820cac2f1834902c2443c0e985cd019e07a400a849b079a0f642ee8495087e0c64373869101d617ec43887c90526126224dc3c10e4e0f7c3aa85df0a7222b41fd449993ce07f44c943fd93f607f44d343cd935207f44fe41dd90b6218c93687c1057e302c13540d580a2077419583cd07fa12642bb81f9145e15f47b38a7d01aa2ba224cc4d313ed0ff60288ac0879b01440ee8ad681ab02d4472405180a20774195820103f20ff48fc80d511d628b20bec17f093103561bf83c702a2079424d817d01aa0d220bec3c702a2079405a83d1015e12bc1e6808702fa07141a282890cfa29ea257c9a12422264a24dc3c702a207940578ad5133e10c42be83cd10ce29e4043817d0fd607141a284c687fb47e41e8837f015e2b6c0fc82011466269c1e3815103ca0ff42be80b5079a2b8c2b88a81010e05f456883af038a1394207834507d61f8c3f487990f721c7c257405183ba2af41bf832b158a13bc2588a27157a16dc55f88810da62364430886510361ee426d805103b6126c28784a71da112c61fe857d1ece15c455f8a75016a2aec272840f096113be1a49203133501462f1925d157e2af41bf84ef00a22aec20788e889df10dc2b88093091e39e4625866d1559136e2f1925d157e2af41bf80af009202340498087004e01442128abb093a03dc2078669100e1abc81e44cb8b9a008406b90b483bb077419544a383f228ba0eec1dd158207e42518a2e83bb07740fc84a314660ecc25181f907a228b421888670fd63b2a24bc55b14f5077656284a3144e0efc2f18497064a2afc46c885b21ae077456390e107b2149c2fd873d15561a44374817f06da17748ff91bd067d07765628abf0da622040ee869d0d96228c36f90bc8947030c24b44a18b7216d45714497a4021e0c435439d81ee136a1aac20111010cae0688a8482f30b0c1e381511ece16042f040d186562a5406882bb06aa1e0c4ca8a8d151e13a42ad84a3152205e42cf84b714dd0d762a9857682f3174c6918a9681a32a5419585b90e462a2410081f9076626545108f670afa1e0c8738a8f111e02d406480d114de2a342cb855b0da6218443188650cfe206c3d987b5073a17945458093009205e454884f9032e142c54b84a10d9618c42c18b9d0fa235221aaca2103ee2652195ca85065627a446288cf1e1622fa195d2010656233c4f4432b8bc60c960619258862702ec05c8af8860f1bac3f642e58dde26fa16ec5ad092d097e1a7824f8dde1862116c03b2375086616083b50fc608643e69154844f0b041ea82dc80570ed47a7802a84331c8c3f087e324da217412f412f811a06f409742119c52099a009c2bb0025078e0028a290625055e76288fd024102161ab815680ab1034893401b8b9a0c92009c05500260acc00d82b9093e040c0f18b0512662c8c5b88b6f042e02144838b6f0eb61b54302408584a20ed433d86ad0d7228a41338fad0f821a4c34a88630109078e0f18aec810b19ec514872f000a1b4436c808483c70d5c00991ed02af1904570408589e61e4c3c840138026015659d82b316360f4415c8af7169e2574765401380262b0a015d11f04cd004e1ab82b915fa0acc00d8013120e015458c8b2f042e131c3f187e50f7a1dac6cf80b50b4200ac35981e307c622dc3a88b8f0dd213bc5c6402b8026015415c8b19042e0d5c621802a80ab006c15c8013120e0d5c15980550d761acc0f1808515ea0f443208b14810b22dc1f1801b0572241c1ab8afd042e0b940ab8085098e1f8c3f287bd0ed6367c05a85a109921d448dc86e906562d2c38c8f4d0486366a0f1c6bb0566006c1b98219023a037a02acc4300a902161598a9280ab004c1ab82b905662c7c320802b042e2c52015c01b0572241c1b98f6480270d5c15c8afd0566006c33d86ad0d721a243428013163e0fac3f187bd00562c643248b2e80570acc00d86890d721ab43428013163e00a633d8762804b078c6cd8fa304863d3200dc2b9004a1e0435886b70d7600ac15982bb005201541ae821111ea08e400d811f0c56021c8a092411f9e3f0472284a504c22c3200dc01b05de35b202ac9151eca015426540258576009415c82b3010a245a012c025023e0ae4414802b05660aec0148915099601547b28e230d72240c1aa42118eca0d5c5a78afb168a246458d4055a3da085c02a4157856634bc8de81031eca3d6c6c8800502ae3d5435c8cad00ae046c7118903064102161ab8ac280570d1415982bb057200a448a84cb23da015401482b905760acc0158345122a132c8f68afd07d61f9c3d5882900f2))) (q (q (ReplayFast.packedGroup 6 0x1b842ae82250bd209c400e821110b6218443390d710361fac1498ae50e922b7a149c7230da635241a184f900fe163200ecaf115d22a9c00e8ae284e32b5454f8ad7003a2b72112c833106a435c42e821115e21d24574421195a609c443f8a9e840b085c553415792be2a9a02ec15700ba014453a405d840a2afc102804500ba055c5628a9b0b9a460424a82250db6286443088630f461f044cd8217000a04541af861a840b08040ab804500ba269c4cb83af042e0d5c10280b513420ebc50c864110c60e0c68a420594ba268409886db03ab0b8450c415782ae01720afc6db143245bc28a415786360e4434081492302035c7628157065e132a02ec05d086a01142f1820502be0ffc91f405d90d6178c102805d01f60a4c21a8a8904a20eec022815f0b76136c09f835514321b6c430886510361db429c80b503aa085c2f382110a2a19ec44f4435944e0a4e0fc886b0bc608141d7804502be017407d8a2106b6459c3f1885d0869017602e886a81bf05dc013405d80ba01140af85e3040a0a4c2ba405d808a057c2f182050526037c0ea85e723d2085c7ce82b30bce3a5454486b300ba0a2c6b68f4681bf0a4c06f80450bc608140af8575a47e289c1ffc4db1e860d52149c04502be07e426d82b314420f442d2835481bf037c1ff80450bc608140af8217076a152c51384db027e1b5c1af881f1ed60a4c3e68571109e23ba1ffc5750a9601142f185e5040a057c1da83ff09b60f4c1ab83eb0fca1dac36b801d0e420a4c334860c8aeb01140ea4539944e0edc26d41d582be178c10291e923a9057e29c8a9a8253057c0ea81288a7307e451144fd81c2274a27bd1051f19008e27480228697154c1a5448d8dd61bbc52743e5865e15d21a5c34b11b505d62a6817481a3153430a4045808a16d42db80d107ca123406184a393ea07f44d0448d8e3601121f2c8cf1429034602285b321ce1c6a022c23f008a480402280d082c71fac2c640d1859e0acc0b7404582c601140688f670b06439a068c3e502c63d9c05a90e70b32165402281790f0608fc24683bd01a22b74557852715a9034611f82cf15a6216c86b89f101a201244728d96891b0b3c5788ab7158a13f44f880d087cb01140b18179047e29d454083b309a5058e0b188cd047e0b3c1f2804909ee178c102853906aa136c37786d306a615520b1c4a306da08fc16783e50092174427b83ff01a216041ec8c9d10de21cc88887b90bd21bac13685d10a2e178c26d857509f212342928163088e0724098879a8b0308fc1ff84a306da136c16783e501a2012464e886f22221bac022809307b208fc2468163038a04c4204835489ef145c4f044a3859e0f94024823f094621b442e80f506aa07e427b4539955607e451243ff87fe2b1a26dca2d03f22afa251cd9703f23dda1ffc1f914690f96159804486ab2b140fc8a328527128c56040518402264a022c4db21ce3d9c2cc83e5047e136c2f1875b21ce16642ca87831ece0b3c1aa85390ba616042cf826d00a20114068831907b21a4439f886d10e221743e488790402043c1498a74808b1e0c7b3914d1f66439c2cc859502a21a848cf84df087208dc8f280451202063c90683ff08f20222028c2cf0a2e13bc028459f89d625521aac355184116062f4883510ba21e41008ac514ea160455f4539958e08044d444db90d608fe11f82cf056205ba11fc2bb047d134e26d8a82847f08fc0a8924f21ce16642ca878306e20b3c2f182b10092300c28b853909a618dc0e28bdb0ae908fe6b7823f059e0ac406880490b3e25ec4d48c9d10da217446c858e8b3f16441de81f7146a3274436885d12be163a2c8ca1f03ee264a11fc2bb134e35bc2c8921d0f062b6c2748af1047e14e455b4591857612ba2c7c9a103ee28b22c1c69d11f116061de874d0bd10f961f28c3c8aab4594902453986e2237216ec5af05b9143e55b8af10b562ba2286c3cf156d05e61b6817889ef2afc46c8a2689e722647c38a7889df1a8466344b5a4be12d490644d39ece1e0c7d9914d031d0f1605d83c4896b198c2a243fd88a641ca1a7c07324190bae82785231e3d079637e854082df01240b7832a83a30a440f2416f82de0bac0e889fd13f6276c1ec8e27077e21b442e895f13e90bae0b781d103ba145c50b85d113fa27ec4fa84a107b2389c27c84090da621b44398131103221743dc8b7d0a16458c78685cd094a27ca0eec9fd13de27d40cb89fa83a305bc69189ef03a223344f641d193ea1bbc1a7861913f505be0fe816f03a20adc15d8993079a0ff41de86eb06d230444d041d182de0f042aa81fd0a2e178c1ef875507f60aec1b58999031232340b382290af23c420b7c1ff0bc6480419284d3157905062dc85bb13c903561e086ce8093035402482bb0aed030640989f68093035406082bb009103d61758a348093127c0b78d6f06e216dc1e0832b0692012425784ef0e460f6407a81cf03ee0efc4c98ca104a202fc279886480930d2424f816f1ade16dc19584f70282264c24b84e9047e012453941418656127c0b78d6f069213dc1ec87251ece02d40a881d906e206442db83c107d209442868ad31f1619fc0ee886110c6268410185910b1e074440d87b30da61ea425a8803225e10440a0450d893e05bc6b7834909ee16dc4d3921d09d208fc0248ab689ef2bc44d48f8b1505) (ReplayFast.packedGroup 6 0xc6c1c68111028209ac41b8672868704442f182e11a464962088c26b0282044415a81ff06863c2c55f4343828209ac1708825246109ae15a82e104d60504192c1ff158909ae785849882830ad4170826b064a3c2c0a0832b13d608fe154823e864b0ad417085e3064a27aa135c2e10a2e0d0c135875506aa27ea135c2e1070a27f42a986eb04d50e1617089fa86870ad417083430d0204c44fd817513e90d5e4f4886913dd0d5616785e30dc2285c2bc86d521790ad60be82e106aa0ad4157832b13e627a44f38251042e11244fd435585c205f4159832b057227cc4f789e713d20d5c14489fa86870b840a2432b82de27aa183c3d7164a0f545aa42e18572001a0afc5bf02bd0a4e08183c484ab1cdc18342058b7e2222101c5bf1d31007664b801c83ef152c22a41798afa05e20b7c2cf02dd012616780488197032c12a417d8322233a0abc5dd0b11013e1e488ae803b0e7c3644007800e29ec00e8d23000e0074027804514e22a041dc82bb1326286443287b910b6435c1e18a8309a6174c3b08f0d05621acc2758a6f14ee32740be8a7c809f001c00e82bb0b21001e02286e1003a055c0038aa109422b8c45986d510c21e8c0fb804f156107de55083c3084d055e1ff80070b1d03d66918ae4800f0ffc00e8045040a1b840ab800701ea07dc36d8a1910c221943d187b9003a15c42ad82030ba63c3408b8115021e37ac73a8eb1011648ba101d0bd0eaa0e241c241f78ae2487436b90bd0eaa0e241aa40f58ae22a9c37086d30ab642f43aa82030685001e00e80f503b208140ab8571008a1b841ff8997076a07dc36d800684071acc0be40078a2e0fa40c88c21217a1d5410189a90f4e149c9218999000e05fc79841f7808a00741ff820502ae15c407a899707861b8425889b9217a1d544ec86ed096d03d60ab820507fe0a4c19582e103ee1b6c2b880450dc2007460290bd0eaa03d41c4c36f06be4052170c3ff095d0a4e02283ff095e125c50c88610f461b6c1d6897a82af0ffc00e80450aee17442a6838905260b8420983bd0a9a17442da81570da62184432881b0f7243cc2f4813109d22df42e68a9e85c32a9c2a686d71a462bc4158805115290a4e00e838907fe15dc02286e1134e265c0ba813116fa173450c88611036216c2a685d10c2a1b6c27c85b5133e19fc14982e10d72352225bc9bd084f085c1af836f22ea3d821c4c3ff0aee15342e88389095e0cac209c6db143218544308863022a1e8c3e0805c8713011424b84af02ea04fc4bd4385809e2ae2195c045092d081613680450dc20e24275801d070a104c36b82050eaa428a102c6d7065604c45be924f0b9a02d4102858b0ba62bc43fa8adc840b15642da85e90c2a20d41028ada88272a9c1de895f10ca1ee48a985d31a462aa21c4c26d07fe156c00e8385008a0f0c4cb89a71a46109c30a859f0b9a0e240f4438584da0e141ff81f7003a28cc6918412870b0ffc022899d12f60e144cb44ad91aa292a24bc99703ee288a21ac2f303890ffe15d801c875b04fc7b5438982620caa1c2c13f06550d565788ae310be2ada1a1caa715422aa44648a9885c31c8c36984f91a720d0a028c35f1141007600e805114e90a4e36b85b70e463e343fe8614840b103c748405d86be085c30d4051803a0114170805d0cfe014410286e1111a0a4c2f3909b0d72428a149c88d0dc215c485986b9217908161368ad310c61ecc43287b90cfe0a4c55f4051803a0a64022801d05c20174569885b10c2206c10284b710c61f04446805084d70d7c3ce4051840a19fc1de85b90e462a6c5608abf00a213e425383430712085c135405d803a017455e434ba0c6102c7d7432b8dae0d7c334876f1ed50b8600e8ac4842313a44cd42058ba22b02028ca9b15821b6c2a68646809f0ed410b8f44805731dc3ad401d803a014400e802b14fa0114538835b15021b547c688610ed6013c13680930ae2125c39086671ee1013e00e804514e22a047c688610ed61b541ad85651e0500ae00e805d14f216dc0228a710aa62a041a5833314e61ba4375804f1505007600e8211008a08044cb835b134e328433f86d510c21e8c015401d84220b8400e8ad310c21e8c33f835b0daa00ae10b802a803b0b8400e832b15c60114102835b008a156c36b86e106aa1c84334826d0ae2024c0e387851f310d561ad83af109e21543e687eb05bf0b7c1c0858c86570b8400e804502fe2adc1e782c115c61b5c1ad83af040a2e442c642e1842200740228aa715a6219c3f583650b1a0a241e983cf06562aa41868a98852713942db840f10ee162c25642718f3220641d64211808a017456d8a9f15aa3b54108401d808a017400e82710aba47e41498aa306b62ba419982890dd20c7c5484293840201748fc80450526269c4cb822586960ccc1128998852701748fc804505260b841aa8ae306960ccc1128ab086ab01142e891f9075e13e415983550e460844369867f10b62184431881b0f82142c1a184a7071209a21aac3af152a0d6c36b8251098e1f8c3de88190a161294253826885c3011402e82930ba247e425b85e9107a0d6c3f584c705662a52149c5d123f22a9c550872304221b4c25b84f910b62184433881b0fd60d0c1c2858c84e32a7c56b855d23f22b6c1a58333155e0896374804f87c6110200ec04f00ba01142f191f90eb6)) (q (ReplayFast.packedGroup 6 0x8c0be861d03e50446011817d0c3a172c5628ac70dd61b540888abf14ea153c2df835f0aa907ce1d28af0803b05f4011851703a60f2410788410dee006400e417d810a05f40ecc2b1004506ce1dc83eb0c86161c10c417d80361b54011805500360d6c1568007077247ac570864114320e047b4416f800e2b620b5c67f017a13c45694147800e29fa017c35b042e0b7a011c023005e3e94542802f004605ac0a3885702623a4c7d28aa907b21024550416b805e3e94011816b028e05bc5548175832e2a820b7cfa5153501462a78051086105ae784802e828f00bc7d28023154d01468b78204805f001c549802300a205ac042802f000e0dc40a885170dfe051c8e68671156905ae00d8145819a051402a4051800e008c02882b712022a92028c0070046006c04283c702a20db420281b315c2001c3668023010a00bc69d85bf00a2316c42d90d71c4e2bba07dc0071349014601182f900a103360038ae0805f001c0178ae0809f001c5b3402f804600bc042801b028a35bc02a402f805e013a028c007160a270459d82510da6305a027c02312020212017c0230a2e006c07d814500aa1ffc042815106e23d9c8e6804f04f2033416282c705e200bc02886dd00ce18b46974145800e2ad45ec824e81f70f240e9808502a23d9c29d836d04ea06ca042c0071549008e07d808500460c541ad83a50c822b92042cf09000e03ec0118bdf010903ee0a28c5f01f5057637582e4828b03ec011899b15121b540a28a7504a21dcc55e8f57158e0f64713886d10ba286455f41458046051407dc055000e0b3c01182b716962a4c4d28ae114fe09443b98ad90b9a03ec5be4147800e2d6a0a2c5cb02230f240f48abf01f704c406bc4f90a9e05aa068c54f0409014692781c9038a03341f240238046006c1d28f0915e1008e0038ac50046317c597402380462b1462f8007171a0b3c5a5854f00a1030636183f280ab001c5614045800e2dba011c0070046348c62f8b928047001c5b78f0916e5006e5768007803607e40ff800713b6008c15a831b072a1a040228007003607fc19240458222008e003801b03fe08044b940078036080417080070692268c02289a91342065c4d3401b8046006c0ec80d100aa0ad408880fb018103460a280d70046006c0f981d9065605bc02a82b501a216ec2f180c1107e08dc36a885b21ae17ec3488ced02b61b8491189f50afe04fc77b414581ae008c00d81f30656034427b89e881af008c00d81f301ad015601180550035008e0a3802281a3006c15481d9093101560ec86c48047006c17081d910d5006e14c80d10036008c02a82af0d8901562dc86c5047e276c0b788bf008a28d41ec817d0bc63e3436a88250ad2216c06090d70bf61a4424a8cbd02b628b437091f30de5008e00d80d10289006e01182b101a2480415a80c315361a04098831b072a015400d8ac080ab0a640ba8abe8047015414c80d1004605f42e68b7d0786192c153816f044a01141e681fd104a265a011c0230b9a2df41e1864b054e05bc24a825302ba15da129c0230b9a0a9c5be8131065605d425142258aee12540aec5dd02ba22a4201889c80470a9c19588c7008a08941e285770b72008c4b940d7808a27f202ac0d102de480402a826b140501560689201056a1a0409885cd01ae094c2f38abf01a2480415a829900aa057a129c0d102de011414c85e30eb61b5437090a2828f0adc00340d1800e0adc1708299063e0b8400383490aee17442dc804501ba034455f8abd0a9a0d5c274814681a30b8400383490aee03741ab82530ba216e455e8abf068e13a42a683d901a217a454d88331ece439c86b85950b321e342fd435785c2266a18fd0cf1305051e06885e9028e20cc86b8d9685330a640fe89fb0553001c15b8ac485330aa414c82a7134d0aa64c782e109310a664e182e10531094e0228ac6846f1f2c4fd40cf83a61a84067421180fa36420a3c2530792074c1548a9b02a20db40d9801f07c1033e2ee878b01fe47fc2e68495114e227421e85b101b613ec0674049892a17744539177028d01161088045055a08440b78d230bc60124088922724b9084611b82e104220c7c0ff89ea863f08446918a9a846f08446918a9b0402265a00ec237063e1a9c00e40d18ba20342192c01b13ed0a661928a0c844b0dfc1a480068423089410886730dd205f40c88d230bc648041d6838d088108961088d230649084669183570422089406e82b52401089669181448423348c170835706920f5c2bb83ff059e0ee4108820106ba16e4112421181ba0b841a485770ba216e414c888d0e6221943dc85e904222af21ffcd2305c221aa1ebc9fb07ae0b8410089a687af348c5624357800e27ec1eb82b508de348c2dc800706ad0f5e0038d2324010a9e78582b4803b007415343c58ba2174c50d438b891a173a0f6d1c90f0a07b2149c2930959079e8e4878503cd0d1e4ca8201151103ee07d873285830b04128821704520d1c626838a875b0c6c92c439f842e287a1c4c8df026e150a1c2c6eb0dde2d5209dc13f02750a8e09f840f02770a8c41c4137826e04ec52943559476085c5234343881e09b20bbcaff042e2cc20a0c17704f904460a0811104d70ad417081ff03e609ac2dc823f1e16030c54d423f85c2178c92c8a23047e05ba135c4991e160c92088c2b50686) (ReplayFast.packedGroup 6 0x3afa1c4cd850326363209bc389026e291a234c6e108d226e480444698dc240240fd888c88cb467c8e7444d9fd63fdc2268db085331d6c1928f0484d709ac0f78298866b0cd403d875088c3406480184a91c9d116e79b8df5032a3bea22ac44308a23792051c2d90145111e00290d323223682221c3cb07fa119c2278dd087fb11ac23483fc87970f2c5b2846d08ae41a220dc37b1196106a0d2c1a51b291106352925088673f147eb85231e21100e28e851f1e690bd6245826d0203100c42282f50201109e21f843b0af510567f89005094e3942209c4750c1106ae55e81f1145506960d281ab1aee360411e8d74880b16fc3014403908a100c22f84471ba1100e6e1845320610ffe2cc880887df00bc44643e58b321fda1f0c41518c10f5e2fe8b9e879b153c27c868e87933e94061832a870b1d5c174425584aa0e145b643c5827210ca1d6c5d70979065e1588196874b043c002426987763d0413443a38b92214c3d84383910602e452243818c1e03bc3ee437f8b922b2a0c6c7db070606321aec0e10172298200fc3a3003e0bea0fbc49103ed0c6e3fc872c859300f401d924e858b358c08a8ddc82af055c92e417586ca05d2154c2c3059105d618d8345055205d41a982c505864974164c02302a20f1c89e8f6721ce15dc16491f50b2e16540bf80d90a9201ac0e2431b83220c6a1adc2b924b90d5e91691e080a7014c136434d88b609b2097c1b7025d0d2e8439073225a411a1a4c3b31d1d0d1e2e385bf04a5001e0038bde8667001c8f54013800e004a195c0070acd0c860038320864b001c5a5431f800e46c218dc0071a010c560038d3a861b001c6b542f9800e2ed2178c00713f10b960038a0085c3001c4e042df800e13d2163c00717150b160038b52856b001c57342af800e2daa103c007040d0aae0038ab48553001c50542a7800e2d8a151c00716c10a660038a1c8527001c5814275800e295a135c00714d9094e0038a64849f001c276423f800e2c8a0b1c16310cd08de4d48a3503ea2b1a054c0a902323502112cac5043b07c4519420f8b96439c06e405da1ce01720ffc425063a01046af41af8e521cac0d741fd82060a4a0fcc06b07e907ce0038aee832f001c549414589a211d206bc5cb109100be003802f15ce00bc06b8a2f154618743d6814481af00bc551807f01ae05160fe8ae881af01fc534835b0c82298a017c0d7028a001c042821915da0ebc36a90fb10c2219c3d187eb005d051606b8145032e07cc30e87531d1249e47ab86c10a9616cc0fc826d15b62b8c27c82a283f30d6c3e5833310ce1ba437787eb0886131c54341f3946605141ad861d0ea63a2493c854b0b661f2c19988670dd21bbc3f58443098e290a0cbc0d7028a07cc06b8145032e43ec42d886121ae206c78081f8832f28d40cb8a2c828b05145538a230c3a3d5c54288e7153d05165538a2315520f4c713886d10ba07641f740d783fe035c107800715ce08745758e891eae152c2b981451599087615c8a3c841f083c15c8a80841f07fc10790fb10c2206c35f82b914f508660038a30841f0ae450f41ff954e29c41d98aa112be219c3f582ab11c62a1206bc0d7074a2ba41d283d3145e07f62e384c081af035c551414595ae2ba456f813f028907e635f8ae483ef07dc13640dd81ba055a0ecc1d915421b4c55341d98daa22ea0d9c1b311821d7480d870f218906ce36687d70eba42b438a901c82af001c5a586e10366055c0af878103fd06ce011857702ae057c3ad86af116e1e041b981d882af001c0d981fd0386055c1a286e1169607e410c90c7217a083c10e8b4116fe2dec5c083d30c81087623390a2843307e40d980230aee0ba41b941fd800e07e40ab815f0dc22d2c8638dfd04da1194124834a83f3008c2bb81b302be0dcc0fe875a82af001c0ab815f0dc22d2c0fc882903ff05f47d741f982ae001c5a586e11bfa03ec08b90a282af06cc01185770eb6055c2b881b7037a0dcc18686f90a8e105423081e882af06cc1a280230aee1d6c2b881f903fe177c0ab928d0a7a123a0abc0230aee1d6c34e81568407001c5828b6f16c63e2c59141ff800e008c2bb8571038e04c40428aed15c2080c55a41f982be07fa0d9c1b302ea07e20d9c1b302be20a40ecc00702ea1b845a5817d1ec106ce00381d9004615dc0af86e1169600ac1a681b31b72406c235900883b3001c011857702be15c40e581cd02fe0d343708b4b1b72076480d420f800e157c5b341b3800e2d845848b4116fe2d5c5da81b28403001c58289c116ce2d845b7880b16c507fe011857703fb0c3415e41f7843a07dc0fe88e108be411a0fec46b177d07e600386e1121d076612487851ec105f6003891282eb001c1b2919482bf0adc02e4145881e057a088cdf120fa437c84a405d80ba03762e5802318c215da02ec2ad00aa03740038bdf154a2bb43728ad88047076400ec023003a3e9400d89010289008e1568022803b008c158805d003a05d4088817d0986008a00ec05d02fa008c30e801d02ea2aa41e98aa714e2063454f417580ba2a6a088caa901af05d4553401d81ae01740be85cb079207a4098801d15362aa454f8aa1153a0f4c20785bd0f35035e2d1817c80bb076408881f9004605f41d286d50c3a172c57280d7086204c44308863109a07a43d187c1016a0f2402e8a8283f3)))) (q (q (q (ReplayFast.packedGroup 6 0x174516806b0132010414c8a2b08120d0c81d4299945a01ac04c803b0082267c1a18ba1208e17d435a833084fb048c0b5834304fa1c04770427d83b61c0472d416b81562682091c99f03ea2af202ec7011459014e3ca8e5a8013037411a81c3036e004c01580dd011a34fc305805d04b6027c2bb8357245a1b841b68c85053600240b58d3f0c1615dc029823d086501762fa83450aee07641b680530ea61bfc11b805d04fa048c3758a27157e0114562427d933e0d0c4d0412383ea1bac51986191459032e06581f51371032e43e8a2281932e841a5408d81ba00ac00981b7038606f404980870246023469f80c90936032c1f782350dc2096e12d827d208226b4846427d879a44b4826425ba0ee40d41a6906c83d30b6c118904082af17641ce40cb94be055a046c0dd0126004c0de808d084a048c0db81c318c217d469f80c90dc20dcc24d825b01ee032c0b988290d5e0914355863e82af03dc41d41238026070c09180af025f126c8ab85f501ee0bea091c0870126004c0db81c322ae34fc485849b01ee23b206ec0130386469a064c90b04fa0dca055c1f5157d0176175902e8057004c10781bd0b9607a41c7884d0386032469f812e8027004c1b6836f0056024c0ab404f850a1e1a015c01306de0db40e1804f00560ba414c87010199013e055801306da070c5d086e1064a42ac33a841f20ee4134896908c8027013c07d805d06e2004a055c70108060b1a02ec05505f2006c20280cc809f013c05580dd02a21e0c165404f8156040c027805c81bb02ac1b9405d8206007402e835a8157040c1b882b71052037405582ab037a0ac40cb898504523b040918e2103b60862091c103007646ec1d28e8a81570dc415b81bd03a60f0c92782c916fa008c09185970b2a166c2bb8fb301c6193c16680ab07da0ea206ec371056e05f2027c1bd038611141f480fb06ba037401190e70f0615dc2cb859502a202bc027444587d2497216fc44505bd113622291608897111485d426d88e209b2224c46304d90206040826c8813139c13644038aae09b21f0c45704d90f36227826c8463112c136420588ce09b209dc5c5027505ae11882048227153c0b540e181c2044a000c45100010e262358388874f15bc1f0439587a60f3209bc13711bd0aa623f8518854f07ec153417982f20aa20e8c3c703a1028e7d480a28707064446540dd87d2037202ec77100b908b608c822c86a706d448643078206083a17fc10301b90b4e5908306803f0e5400f42878ea60e9a01ec5cb109a00f43ef41878c5e061a138c56104d9042e1388ead0216376a138c117230901b6036909c8463100c79785232159081679390730a4241fa0fec5bd04e105ae20482050da616fc1be881b1bed040608181511f4a03941b8875907820ac4360876104da04040b58a8d09ce392c1a98a8682d70e0c44c8af2820305441e083710eb20fec1cb876105623e940818231020205ac207810302a23e9407285f503fa06fc89f41fd821e042c6af41018eb21b041e0837107f60e5c1da826d05621d0c7cd856f07ae2934841810082d7040c0728e0303fa08a40b5423187ae08c20b5c3531d41054608184491ece0544424816b05a6065c1438c0305f71acc0b942d386e20f1c1694175877a0bfc17d86cd042a1cc48df826482d7040c22481511092007400d816f028e05d40b544498596051c0b7819708833e2c00d41458bee1102089c113162104260a283f4820b04140848d1b1c0110be1b38886877709b4465837b013a0eea170d197054e266a0d1c1cd03460caa04dc1c705c10066008801901350c86332865905e903060ce81450181093e2548c34811f07c451240638c6a45b2000c24f06422044000808e80c3392c222849f0906120423b8e4f1c9a3924322824f0642203c030806322be386471c842f0e22145c28e8e530a5a395209bc191026d05760ae89a2835f1a240f581af22ed0f2e1b4836506a62812084c10d021235621ddc44d1b5e36b42298fe8876b12fc9054083810609b215ac48f079609b2069c4151c8e129472540bd81ba034a024c14703a602f406a890105621d5435980cd032e0aec178801b03e6158c369825101f60da44508773056a05bc2e68048817b065c0a38251010a05f400d80bd1e1611240b740bd876a03ec05e8d9f0f82218c50c80cc817b02d488780bc8507085415b845f050624041a982aa85070adc0a38219077602e400d85c706a60aac133869f0505110e22a90c70886434222ac4550e0a1c4485f4455a1921c1c85744438e1642f2189c3130c3d103e27988d7133d0ff66a881991c090b860cd832a855f1b4c45042a783e225ea151c6d500350a0e00d88d90199094e369825284cf0f0429442038eb21b02100c6f10faa0a0a05ec0bd02dd036642e87bd077a1cd46228266809f221406c40458da6153c567401d803a0b2c170401d8b6616542cb804505c2173402782a707fa03741ae801d02a202d415780af02ea1b4c10080d9110a152c2b882a309ce103c3348e91108508061fe801d055e0b841ae80b50b9a166410184ef04010aa61b682a887fb466c170412f810e04ba1e5c3cb08860ff422a8dce88db06646c142858c020a1222fc35f01090c6e2a5831a864f172424a832686bb040c7b380dc822709741ae84fc806b00d4253845f02261d7a235c1a10332) (ReplayFast.packedGroup 6 0x1e0c0424061810a065c03083db055608a415b814707e2006c05082b1019a036400284bf01ba3f3a06cc251022a043c13287bb051903360cb82b700c2051c1288d6f03e60f6c15583f1072e0dc41e0801b0562085491c86cd068e0384066867b1d06036408387c681c30aac41592470cf1033610a86bd0cbe0cea030cd6f06e20f0400d82b7032e020415882bb1f021acc35d86b9028e033410a80e10202043c14180e9237a34bc8ed8743115601842644101856e02040cb801b07820dc46b78f810d72051c0668f810d721aec359837101020adc15882bb116246f4074d1ff09ba22ac2d040e1822a098484982472009033606680b5022a132425f8004819b028412882650f8203341a3825101421c8c0ba82bf05860c3418f8766819b1f0443187c30eda04c41a381e104a61cc204acd2304d5020607082b7019a04d444c82bb01ca0ac404080e9097e02546ad8d5f021e12946a782c507363d7a04ac2b701d20384414813f012a0adc08040958eb20aec04a806b036d03a6070808101d20adc066813511320aec0728d55027204fe3ac82b105761fc43608742827303a415b813505760394425800481c303840cb40e9856e033409a88990576039409c808102c604fc06682bb05620adc09a80e5113204e43ac808102c603a40b7818d0fe207f423d85f483fb1d640dbc3ff22f906362ec8d61047a355c1ff91bd24d505be3ac82b1057605ac6b0823d1aae46f4232416b8fe2137423d84e281d302043ac82b7019a04d444c82bb01ca1adc09f80e91abe358c2528d5b08fe17d20b1c163027202043ac82b7019a04d444c82bb01ca0ac4360840902d617d46af81bf0552040454786e1108d05ae06681390eb21b0409a82b711320aec0728ba11cfd058e09c80810eb20adc066813511320aec07281630d8210246af82351cb20d0c0144163827202043ac82b7019a04d444c82bb01ca0ac419581ef073e288c06a8a2504520d4409f8611031228bc014820102ce28d470b83df191904fe04e84091abd02063ac807d01021b041954139856e04d43e9832b02a205f209ac13518be065a09acc5f01c3033415b8441028d01765d0805c819b05bc06682b11519033615b82bb18be03943ac8d231f3603340f7832b0ade04042bb86e101c20f6409c8135170a43dc5a1413981720c4c87b8b0e826b23dc5a386d31d0903860708b8711ee2d22066cc5f1455032e1f48021134203340fa8a2d060e04d2014c021134200a406680cb13ea0c1c07ac16b1459032e0148021134207ec55f402995c60adc53d80cb15be03d40668759004226840c6802881970adc06683ad14f600844d08ad51f160ac4547402993922b52010c0cd01962b940108a7b1c2a28b409c82b7157d008601082bb157d00860658ae50052008456a40cb857229ec0658d23157d00a6065802915c9032e066861d151e0f447848a2d04ba032c7ab8ad480530f4c571816315a5008657183d3027228b4061802100522a8209cc3e902d62b8c1d983d3019a0ae40658ad50b9207c44fa8c610c522b7a065cae30b8e29ec33f80ca826b07ec4fa40558cba47f2003c01b05760acc0668055047e001c202405585760334475805481bb46f4415898505e9032e1b28348817707140e38345063502a686f921b0cde3e0c32c823b1f9102861df83bd143d023609c826880bb0d0c13681fd1009004e529834314b21e5c2df854b0a2e13e42bd850b102e206c86b88610056296c0098a530b7e1e5c27c850b102e435c40d88610056296c3a982748057389c1be8730802709d4009854b0ade294c52a83430b7a13e452c802b0cf6473c34e919f0a2205ca015ca530f2e332c28540138bea09d2005c61308610026004801303863e6a004c013036e070c004800b0a26455a005c02b011a002c00480130aee0d145198a27076621d411b80458ea61b02005c009011a03740158013001602a402e80b5038601142bb809f8dea455a022c16b03ea2b141a288f7008a2a6c377836d15550176046816b00ba0db44cd8999079e10144d3405d811a05ac00580b5132e02841db40538bae11dc02e400b8386004c004800b08ee17d435991a4801702340b58053038606f404f800b0176032c70785030dc2384a065c08d133600ac06e8123037a129c06586e11de102ee046809f01ba048c2e2834506da26644cd83cf0cfa269a050c7a510ce21e2005c08d013e266c43d80dd0246104409a813f03b614144cb836d1332002c12f89a6813f037404681230822070c0fa80bb11a2027c09a813f0a0a142454d8e7506da2aac00585170dde368c73b400b86da070c0db8e1d0012022c04681910aee02bc25a832f001638fa04fc08d037a070c06e8123017600240458013036e383c281854f1c2615dc04f85d71c0e1b841b684b51c1208f4708847d00bb34fc2a04053837a070c029802b01ba02340918009011606dc2a785770142382c05d840f041201744cb420986da266425a8ed704520ab44ca413d8da6269a050c08d0aee06f40e180530012022c0db8191026a04f409f81db0a0e386c730809f1c4a082411581f515360db405784b501422aaa115c1b71c36022c0e18191132e0db40578999096a02861978e3b00170284115800a80bb1b5c3708ee68013023406e81c3037a00240358099008200ec13e808d0012037401580130386)) (q (ReplayFast.packedGroup 6 0xaec15c8ac51582289c55580a10b8e2e8437786d30e3a209c39a406f81ba001c15d83c906e5003e007806f000e0f9430886b3198d01be00780dd065601bc00385f505720acc00486bb0d7231ac0fb84bf026501be00385f505720acc00486bb18d607dc25f8585063a108c31c84471b2a0094102911b1b0201bc6d2850702f900ce2eb925f01e2182a007c0dd065600cc007409383ee1a6415a400f8576001c00485f5001e10940a7403381ba001c19580930bea053c0b285ff0576001c04985f5001e0f941a282b9097e18bc31a82b524be176421d91571866166c1b98b9d0566011435982d307ce137c47c80f712fe0b5c1d5803307d61f843f190d710ba0084218850e80670aec12a803302ea2af20b2c2bb000e024c2fa800f236e053e35d81f6801f003c00682f3038e052c1b940f9801a03e405c4149818a446c824413b9b6e03147f840e7a346001a06ec32b031a037408e800701ce04860b285f481cf047400380e7024104a615d82b9004229d455e8a9b15820d0c27c813a8243176427084dd0d6617ca073c007023e06fc42681b9056626140438093023a0aec15c834107ea297c14385fd245a19dc0018301005e0fbc12a8177204e3cf41848fe48173048405c910881bb0cac003818d033615cc0db82b90566069406e82f5035a1d4c2f68037029e039c0e292190bfa1a1a073c32b031a001c0cd8573034a06dc17a81ad0ea617b401b814f0d6617ac15980dd057204a409084df093a039c1e481e71a5d04a603880f709a2052c01381490251053e37f82bb00220034179860907ea07149168043029e054c090802f07de067412a8d44836f10942c28434835b001c15c8f63239e02e435e817313c6420a0d2c0070656066c2b9818d0d761ac40d284210101069600386b10d7611920cdc18d000e0cac0e581a3024e063c03a81978bea064e35d82b4831b0cac003856f0bea1acc35d818d034607dc4788584831b001c2b783e50bae26ca0becb2904522d6209bc13702b6223476d4175888e12a471a8e430476359a0b7cba10b1a0d942d440d3882a093c069416d87fa06840c98d5282d305a40d081931b1505a62368ebc82c301bc6f74119a15e2ff484840af815e414484880c51bd902be05790452236372a057c34d0892378a00ec01d02c21724057832b01120a9c08c4163871a44e208cc089015e00740309197133502260b085c9015e0cac00e808902321464211863d0b0a08d4600819b0652069208cc32b057606ac010834304e2020c6e0811f0bea1ae4198408982c217b415d85c9015e0cac00e81ab00420d0c04481190a6e3c940c98199087e3ba493f8dca81130cac13785190b0a08d460083890652022208cc32b03561664822903921be0b6c6e59059197a1384354811920be12a4731412f86860082057c1610ade0db4057817f02c604bc0e541658d6620ea0b1c1610ade05fc2cb859506da15040e5888b00d63e120b0c01d000e03ec03082ca803b172c00385cd0b9605e419580fb03f6018400e4155a3a20cb419e414786da0b0c2f0838d02d104fe8018feb04623fda09ccde3018e41c209ac2f1035a0caa087c1550b3903a607480fa820f399c6af80a71cd10406380802881e748b40d94023804615da077c16d0d2e0b62074c0e905fd02fe0818123017e2af2055c0ab1459035605b80d481d709540fa838a81d3007487340e1889645e416f40d983320caa06ac627067d02fe1f48a2b041e0cac0fd899e811b02fc04640cd9742185a05cc65d09aa0fd404accd502410216075808182e6473a030c2bb009203ec0408203010a0cac62f82b700c1021604082bb009203ec2ec8c5f0eb20adc158856b092a021435683f9063211cc89440858b920e8c56584731019020615d804901f61d644e482bb009203ec62f82b701ca020433386b7012a0cac05c808513a2261c1b48617139502161958083013a02140668dbf09523712066c4a709563772042c32b010602740428d5f094a356a05cc5190101025635882bb009203ec3ac91cf0bea11940b9856f0841021604e832b0106358a040c2bb056e012407d875918be03945d0840f1cfd01be6ed84a91ac1018601489a7133e25ec1e28992809301240d680808093065c0248251056e051a024c2b700de012469182bb05620adc040801b00c20b3c042806f23d20dbc04a819704320c540a387230b8e02e41688e2311560e94746406f812a006c03082cf01020adc06a91e9056e02040cb801b00c2025406682b105760b3c06c822f00de446442581e281b3051c36a83b905560f5416040d5832e03341dc87230b9a2df48878131016a0a8c1af822705c60d6414940cd859e0c7c2e683c303da1b841928c6c812b018415b8332810b020446185cd16fa0adc46180610102006c098808505ca085c0cb83b9221e02d46cf87bf0daa3db2042c2bb118601841678859056e0f0c04085cd03da0254042804906ed02561af8060810b05f4108406180c2033404a82b700c2021406680d50782020415881d30b9a212488781f30e4e0f7c3aa83fb247a03bc079874a81ab03543aa804904d5033615d80850782018404082b70562033406c83db058603541b582dd0d7205941c08161177612fc1da841d0d150366030801b056e0bc40a3802905560ef41a890ec819b0aec0308081221e0582030c0610102) (ReplayFast.packedGroup 6 0x54415b801b01d20be40ba402f805e03ea024c0fb0f0600be024919a801f003c01740a186f6037a04ac1ef03f62942047c5c90e05023638080f4811304e48224081810240ec6df83e1205902060408449018e419a040cdcd135a3762017c02f207d01fe2988ec8805f41ac0638ddc80333cac0cc8ddc801f003c89690df1b89003e81980c51ba5001e79681991bc5000e017800f05762b0415c800f005e29f41d780210006023400380c30d022a8c0ec8ae902620752003c02f001e000c046802115ae16f4003807f0cfa2ba2003cf09000d000e007802f00060aec56081f1145d003e00385d7001e3b1c00c800f000e175c0d482b300060aec15c8081158a29d433f81aa8033003c00385d703520acc00182bb0572089401085f506d21ae435d85630da6429c80890b30f3e1e3c7e9823d1f29003e0078018810f03746dd900d21be2ff47ff921b203d020600182bb0042021c112401980060da400c8081000e15b4001819105761ae404a40198172020400385d70006064415d80190112172c2f986bb01420dea044c0b9011e0064003856d00060aec15c8021044a0acc1a18083010e371406681648033023c05c8081000e15b42eb800303220aec15c801906f20dec010808905660d0c2f982250d76021c5d0861702ca414a047c0070ada034c00380030322020415d83790ada0dec044808f0d76262a047c0070006064404082bb06f602e417a808f035502e6003856d00060aec3b481ab000e15b4211893f099a16143b485fd084a003418e82350a32000c15c80e70172020c2668005127e08d40ff8ddd04c2076c50f40b9800e15b400180b917fa0b6c07c8537023612a40b4411b8a6e05b207ccd5d0952374a05cc0070ada000c05c816081cf001c2b680e681ef360416d8d7a81cf000c1598233010604cc22384a91aa10206003856d0102146411a8425084600342fe80e681db2ff46ac84a91b6d039e1598233082d037e06f80f7018a05c46da40df9fd636c40ef90028103001c2b685d7000602047f580df025e034e00182bb01a5020600182bb01ce0204069c0190355020608f811d000e034c35c86ad0101039e00180ed01cd03de6d68bfd1fdd03b60418dad02e212946da86b71b6d039e00182bb000e06ac2e585f30d76020c6da81711b59037e6d88feb0332031c78b85371fed03766dd8ff5018a403205cc1a103323bbc75d90df0a6e3bb2050c2f5011f10fc047401980060644003811f003200f204ac37906f602244c5408f8b960532046c3670005021e0f888eb144100be00382b90576000c159808d001e028428b8191012a00bc3c490e503120de478e8167011d00be043802e812b1d4c04a821c8143003c04682b300060ae40038f09012a2a0457883af0c5102561d9836710ea2a0c54b828915b9023601082bb00060acc544808d158e15445628369055d023615d82b914ea0acc5448251000e1d4c7848a27000e176c15d82b914ea000c2f9830b158a16cc55e80210cfe0232043c367147e21d2017c1f11469000e001800f892a001c2ec89c90d721acc3d8811b09bd000e195800f010e000c04a80e7000e0ae415980a1023a07dc15a840b237a02e437082bb005d02e669f817f0396226c0aa8424814304840034095800e1aec2fa402581da1e9c10340038656021c00180070ade15cc15d809501421aec17a826f084a1da4211800d0bfa18e41f782b304660092050c32b010e025405040b3816644b486f8dca8167375c06290388143001c1ff80030ade0aec2ec8f6322fa136437083ef00f61ac417a826f0049025600380950b96028435d91ce8143001c04a86e10b960ae40f385730ade189c00181d90049025600385730ade189c00182bb0572037405083f50bfa1b8c10f802f87de0092001c0070ade15cc2a582bb0572047408f8829037e000c426802f02520d52043c00f06560ae404a8087016606e40df82b3028d02ce043811f023a001c15c8d3f07ca02cc24d814b028102ce1b682c30166095c1cc8391227e06c469540958656003c1b68007079202540e5817b017220bc06f82a51075037e0cb800681730db400381cb02f6068c0a583e502ae0db400381cb0346054c0bf80b901be09bc21581a71f9644e4022828481bf001c2fa86bb09210256195800f06da0b0c00383c9057215cc2b78c010566025406f82f501ba0fd433080f681bf15cc1b682c301be195407bc16307ad037e1b682c3149a19bc1c69135036a0ce204ac2b90c4e0c8417a823305de025205cc627000e0ae406e83f50bb202e433080f701be0cfa06ec0710129028615c80071002176407c4085a12603146f7406f82e2077c6ee400f80de0cac06e800f0382001c2b785730a960d1415c80a102de00bc0bb80850cfe05f4010800b8b860d0c27c800a82fb18ec2028b12810b05bc0108ae9057228fc43a8007068616f455b8af105662e843778753152a08a404284f90a961edc40b824d0a16085436691fb0ef5021615c8a81010a001a0bbcadb0656003c06e806f014205bc2598175880a00a20b7c2bb05722b1453a867f1579059650f867f14a102ee27c83430da6196a050c1c10386001c2b781bb0ae6152c1a28029014202ec5178a3304be289205dc2b9017614345748a81156e1bbc0b740858f8a0c5c042828e817717043698ba10175021634880848143))) (q (q (ReplayFast.packedGroup 6 0x3aac086911b0b6604bc00189a7133e268c014897b077e02ea0ebc157031a0caa0cac6990332006421e81d7243216140de85191df2065479941d78a3204860909092833300646e28def02d318bc211862f085203ea00cc0191b8a05a46f382051bb905a60cc853703ae16140b481bc83af06642958bc500b607d20cccbc500b6072434c401997fa06640f480190d32016c0eb401983b62ff429b801883d32ff4053908883b7029c0ed84cd04923e520edcbfd00b606f468181db03cb14ac0fa41db80b606f40ebcd03039303ec0fa804724a218042fe881d07e506f619581570d3106665fe903e831b3c8c0cc8dc482cf120411a415d822a267a0a2c14505b605c476e41459dda44b477140f781ee35f208dc11b1baa2ff4837413d88b20b6c6be4109a1022ff46eb4101820204246eb83cd1bc5042688d83e120e104068488ded21be41e203cc079117a2ff422d40a188ba0282078c16f011903ae011808a80d301a483090c502e2428205ec0bd019303240b8912d20f9032681a82db20a9026604c8eee817b42540f4906c815341bc84b82312085027e0388108812b02544cf40999dd608c476f4081827a0322029c081015202040298dc1225a373a046c2e11845022e375823680d303ac0ae40678ca606b2029c08121be0314817403f82be04e40ee848702ce22d429f402f805e014c01f8667017900fe5d0802f82ae014c0ff8003005e02fc82380bd00c20232017c15700a6051c01780bd00671abc0e3402f82ae019c0ed8053005e081c0ee81ff0012000c00e8099006600fc05f82110c461294030805080cf014c004815702be019c035808b00d2096400e8597026a027c0c6810120e5027e04f80f119ca09047dd40f184823f1204fcfe919ca3fe2029c04100a618f40a2405382be055c00181b1083e014c7bd8f79035213143888f7e80a7057c0ab80030362103400480531ff2027c0d484c50e223ff2029c41f000606c402081bd00a6026403481c880a706f420f815f02ae000c0d8805303ba05fc07881c984723f1a0dec71702be055c00181b1083e41cc0d484c50e2641da0d8c04100d611dc04c418d8a8a19540af814f03c904f60c68205027906360c683cd069a40c20c6d03d135a41a209ec0c91122339481640bf82ae02d635d8146815718bc0a240838252075c87e402f82ae051c35a818d015604f40ab81f7037a06c40f692a500c2055c0c68083005e04a405a80be8107055c001818d025207fc4cf80f5024602f40468082817b055c01740ab815618cc10b82150012063409480bd24122eb205ecc25042902ae10a800902ae07240c68129017a051c35a8219090e096c05587150191085e0ab81470d6a063437082150012055c0e48129017a085c24382198a7a06ca10bc6e103b206cc188825a842b055c0c68129042a24fc7b881570d6a051a10ac157028e1ad40fb413d8096146a091c13d01e902ae0558215079a048a10acfeb135a3fda079c66101e508468539053069a424a055cff9200244b47f6401b8156006a047c08f0035083e1bf801a806700cc00d40498092006a029c05300350116022801a817f02fc00d40ef81de006a101c203003505ae0b5801a8413083c00d403d807a006a103c7af003508068d2801a83ff3f8400d41fda2fa006a0fac327003507ce232801a83df0e8c00d41ed874e006a0f3c385003505160a2801a83c7184400d41e187fe006a0eecd3f0035076e1f2801a81af035c00d41d58f12006a0e5c3070035071e478801a838b1da400d41b78ef6006a0d7cf9b003506b61fc801a8357203400d41a99d8e006a0d3c6a50035069630e801a8343272400d419d9ee6006a0cdc4e30035065e3e7801a831b318400d417d8eea006a0bccf57003505de744801a82eb20ec00d416f909a006a0b6c4190035059e2fb801a82cb455c00d4163a252006a0afc5d70035055e2b7801a82ab15b400d41538bb2006a0a8c5730035053e3a9801a829b176c00d414b8eb2006a0a3c5f5003505062f9801a827317c400d41358bde006a099c5ed003504be2e5801a8253172400d4123869a3fa2090d11b214d047e8d3801a823b047408f8de102e237ca08fc1df018a425a08ed0571b922ff4821411b85b611646f040fb8f62006a017c02f003503a60fd882081cf473c00d40df9ec6006a06ecf2120ae148c81840d3a346006a068c2791a5d0336280801a818f12542ee81ae81872004006882c817b18d48c540ab860e02aa05cc42305e902d620491ae80a3048c515401d8036014400e8c6080a3006c2b791a7000605fc05a81cb111647bc7c285cb041e01441e19116816b006c2b791a702fe00240e38585029e17d200dc0610006006a054d11b079a0d346de409f9ff6107c7f4408981660222041c343209901f66eb9071016613345fe90810c5e02a202ec2e1065501467d2815e809315b42b9813513ee0cac7ab81dc803703ec00d80bd24b9006e00d82ca805f027c41888f0805700ac00d80d702623e9419585cb0052266c1b1802f0d4a15dc02889a6805f267c014801b01ae3e94195809d1172020c1a18dad05ee04f46e3402b80363e9419581fb158a006c7d2832b03f62af401483c70eea02d406b813103f601f42de85cb0da6158c01786a51582034440b881b21ae21840159279158d00be204805c803703ec024802f02f2) (ReplayFast.packedGroup 6 0x1984613400f832205440de842d02ae000c2bb800f0046152c075811d0cc20fd403880f5046e05cc27c85d5072a1a443508525222221bc3a08a88802700140c88151001a06f42168157000615dc01b8153001e008c2a5814b029e04cc35c80eb00161aec08e86610df60fd4363801700a203d411b8be309f216f439285d5072a16c42928013092644440e78592801b00140ab80030aee054401b800f02f206840a580eb009e12540948153001a083c08e86850d121a340878280801b189c0a984cd141e0032002c157000615dc0078151000a04a40bc81a1011606b40a582f50d56062c075804700ea0a149284005800a009635d80ba800b003c001815105ea108c49f84010b0a0c740058005004a0b6c5fe805901f2267a012c00b004a05840ae8d60804b045c86f899f09523992002c151001e0bd426681570006008c00280251bb6425464c8e69230e09844dc821b143d0096007815102ae018c22c8ddf0e0a00940164063801e05440ab906d0e0a01f4012c02500e9013e35780828053078426f400f82ae000c0118151006e01cc099804f001e07e403585350052449c01d9130801f013c03981330006003c03181ab031606b403286a12359003e0018073009e003c034814f02ae01840dc8151011615dc075809880d304cc0a78151006e055c05b828522da06ac24a8acb035a0194150820c801f013c039814f038601840df81570006008c0a88069016e0a148b687d10116003a034c04f00e6053c0ab8003038601842bb80eb201601a48f8841f017901a60a8815700c215dc0a780eb004600dc0998d090052022c054402980d6297c29a8029224e0674346822c809f01cc0a781570006070c030857702a201a4027806f03f219d491680eb201602f6386909680df059c0ab857702a203ac35d80a8809f01a40b38073029e055c00181c300c206fc0118151016e0a143e8804f001f01bc00780bd01ea1c4c284903c80d3059c039814f00c2055c001802302a201a405b82850fa20324027c157029e0544027406982a2055c0398003029e070c03085770372008c03480eb02ce1aec04cc09905b644b406e4099a06e05c483f406982ce07e406a8675245a036c0344073838605440ab8073016e07e433a88a480e70264001806100e605440ab81a102ce15dc01180eb01ea01441a1906480e7026403980030342055c14287d122da018401181510176032606480db8246102402840bb8d6207ca039c0730133026405b86ca81331a740f9407383c2055c00181c300c215dc0df81510342059c0398099245a499c0fc835701d602a204cc3011f6a0bb40fe40738342059c0ab8003038615dc0dc81510dc2026403986751615026637081a102ce070c0a880b703e61ac404c4073a3be1c240394099801e02f438990988117068435781ac802303a4469400d825207241738e9d011600440068412811f372c5fe9058810b225c071816e810712540a98213035901ce8319085225a428a02fc0030139016e001857680ab016c039805502be060c0c0805f010604bc01b81c5013205ba041c05b224a015403980030a6e060c0c0805f0106055c266808500c2465a042c14304ce023202fc58506a6017c025829101b6023a041c0f7010a3bb486f8eee80ab15ec02a805b00e644940dd817b099a20bc697405580b6020c0d680548133011c25d925118661804351408f9d3a023a02ac0030aee15ec02d808300aa4494211828500ea0184075408581ee04f45fe8eea810717e43a78699033e067409681290f410156039814d07c6020c29b831100aa1d42041c073029a1c9c001805b010a055c29781e70132224c04184248133011c02580f0810b01cc1f1814d0006016c89284cd0af606ec0da817b010a18e436e8387105e135a042c14d06022e8408889b902160cd469740758236425c6f990df20fd01ce039805b00ea02140ab8184811712e449f408580e6016c1798075884a3a7407d40738006016c89284cd0646011c18e873b097649442fe803700e606240dd834f1a5d01ce92884cd02ae14cc1d08393178630cc181807306ee1fba02dc00300b501be0a2809880b7460c17a8537252e018417a853723fa17f4313874f00b60044093812b1a5e088c110827717f1016e17a85370aee1d3c18891fd0c0e17f408e80750072063c01182630115016616d81151ab900b602c8109005a437c6fa4059a13241c422c8de2805b0b6c084400f827e003c89681711ff500860f8802103b20a545114025829e0a12007cfef05b63fa2005c025001605a40074025801600946e98ddd05b637ba012c02517fa437c83d4025a12611648354019830e068a005c019001601bc0424019801600640128ddd069a379c0998df8804b002c00c8449018a4224099909e80331aec073400b80b600640cc8025001603ec1078047005231640904029841e12540948475039100966928cd10c5e0b52005c1990032065481f90530292476401484d1099e3aac0eb8199207e043482d81490032414c8ec8f230c4e20047df820b05160634195800b1dca00b409280591cbe000c0118016801700648298199207e052419586271f7e04348ec8f2322360704030813b000615dc104830900a200944d3800b01e900a60ca8199207e052400c905323b2054c0eb821300521abc0734029833240fc00c90530842)) (q (ReplayFast.packedGroup 6 0x3b2009c003000a0232006c061000a004c006837a8027001419583690d760014007801300021a840f98479010d00660aa84068027000c1824011855a0002007c11f000a051c0a580188003004c03080030002001404686b301bd00060018005003a000400881c702ca08040ba812f07363a5c0ac800e8023000c01180110e8a0184010801d000a023401580cd06f60342011c00108f20092000c001016a008a000c023003a00a48ec86bb000100a6008802324260184001800506560eec006c0030019008e001806100420074002802300520034050402980aa0184002832b0b0a013420d4023803a07dc2128003073605d2008c01d0bfa1a6c0118011017210f400b80928047000c34d85fd003a33f4335839b0855004600181530caa195c26c84dd0162169c1cd806d105a0042010c06100060af200ec003000a1fc404e8021003a11ec0fe849d02a61b9c27080230006350401d802b10b20212011c003000a1fc404e8021003a11ec0a986e716ba00f4001800500b9008600180050fe2027400e847b02a613840a58140803b06bc0018005013a007404b843b199e058c00c401d800600143f8816c8033000c069805c801f00e404d400b800616b42d785a7244a3ecc02380ac800f1ca427f81f48003006400280010cce00b40038de302e2372c005832b0b0a0e22005cbd10cce002c0164007800a199c01b81df17fa41146868007000a0082005c005006e001e0f2857a800300046f18df5000e195c009801c800f00046fa9121000237d43588019000237d40078de30046375c28c8dcb00161294002807f000e2f440018061005200dc04f812f0129008e216801d8a3202ca007c0011bea00645e88de3006e0074059862f001d007600c8129000a008a003c00500260caa000c0190002426400380130551001e00c8089000a01fc6868031000e0caa000c019000200740178005011201fc0628cdd01b200c632b8129041e125435480c7042500be86f8019006e18bc28c802f19ee003e00281ad03ea003c122402f800a1464094802380fe050200ec0c5000a023c00e80218656161403c401d803200142bd8d33005a00dc0f24019820202bc00c801d0042426488d8df48043029c1028de2803b04040578019023237b200cc01902be04d409485188033065c06140019e5a06840a38001003236345fe80c51e6e146479240198002001402f4001803a3c9400c848508f63cdc7948001094a129c79d8e1f0076000c13f80a501c612740fe4019803a3c94002832b004211e479b86211b1a00d470f8019071100866c6801d1e520bd44e3805705de3c4c328811701c10076240847f1e6e36340d0826f04923c3a00ccd8d0086311c124824b04863c3c78e8f1300ee0a5a008c011002f00142bd401382a6006400e921b0252004c23981388027001401b8019003a004c24a8153025204e400b857b099a283c23a401d841e006e35c81a0803306b435981a0802f000c0d84013802646f40a9829e802706ac03d81ac80231224029400f89f615ea006c02b00b90026001800500120cac024811e8013002421781fb06c22a6a004c005011a05bc098800d0aee003c00486e103b211a472981151336032c4d381131351003600281a7025e056c370815f001a003c046845d004204da007c00506f50036002832b009206a2004c005001a348c00481d506e9002634e80051a46000c004814f029a069405186b7057a09ec0b58d2e801b000c0bb8155001a003c0a78c1b071a0e5c0ea869d1a4600240a681a5000a0de40f084df0fa20e6c3be82fc8013000c0a7814d001219b407780050022348c1e54011829e0534004866d01de00140098189034a004403083791e323c5c046812f026a11fc2428f151b0e189401884a5089a1ac415e87f31e3609743414013829e078a008c14f03c601842bb8009029e053433680ef000a00440bc832a8013053c5ca4005800a01140028203002600240e5810302a2005c5638a270baa1bac562801d10da208c39c86910402006400d401d90ba236407a4019885a242200bc0050406004c00481cb020608dc1d886288027004c02d40098006002400282030baa1bac00b4009800a01144d44005803200140a3801d0012064a00ec0050032004c01180090039008e0a384210d5e05d200ec013000a07dc08f86988033001400c8013003a008c0fb80f303f1008e33a86bb015d007600e8019804600bc0028013006618ac00c4033856a010419b8639001e06ca017c023005e000c0208c2f035500be0028023056a019c9094023800a047c0098698803b00140a380810d5e0802009c15f02ae06a40118013038a008c009840102ae146400e814f000610940d2839b088606dc3a3819a803b004c01184230802146400e8157116a110c0d9814b005e01341b9402f802600740118423116a000c20780230026100428c81570886052c18e8235000600bc091805108122264083402f9aca39d40538e7c8047004c0ab80bf03ee008c040401382a2004c01781cd086e0ad4244804b015500be0a881dd028e0114048802f085a09640bf8033007d008e216802e802f266c77e8878802700240a880bf1ee1003e14281d5173900360a786ca800b055c0a88153000a004c0f0800d0d62084a006c15702a2001400981e1002e039c0068061001d005e0a986cb0d3a) (q (ReplayFast.packedGroup 3 0xe001801b03dd001e00381ea800b00041568003000a018404680030002002407f80fd000a002c00681d102de496c3c280df053a2412006c003001604bc0e98001001203f40068061000a0cac00783f7235645ec5d382f50026000c7d9801f018209ca005c12f0002002407f80fd00c2001400a837a80130004350800f02a600140b984dd001600240a0400b800611ec04e40098006000400780050d421374213815309be12740068061065600245d380e501c6002c06b80138142006420d40098006000400780050d421374213815309be127400680610656004c0be816f03a20f741c18469020a1ae44cf84610012) (ReplayFast.packedGroup 1 0x2054c350800f000a44dc8ff8495002203f407f800303a6033c00b830f08e610e40138007041d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31009 : (runProg 6 (evenMask 217) (s31009,get4 s31009 0) p31009).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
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
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [12] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [12] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h60 h64 h79 h80 h84 h88 h103 h104 h106 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s31009 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z7705 u104 104),(R u1 Z3 1)⟩,⟨(R u16 Z797 16),Z4961,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6102,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),Z6890,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z3984 u15 15) u79 79),(R Z7786 u64 64),(R u20 Z160 20)⟩,⟨Z1138,(R (R (R Z5220 u15 15) u79 79) u126 126),Z1138,Z1138⟩,⟨Z1859,(R Z6418 u104 104),Z1859,Z1859⟩,⟨(R Z2755 u56 56),Z7028,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4252 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1357,Z5445,Z1357,Z1357⟩,⟨(R Z2133 u106 106),(R Z6610 u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3049 u124 124),Z7309,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z554,Z4756,Z554,Z554⟩,⟨(R u29 Z1473 29),Z5782,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2297 45),Z6758,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3376,Z7537,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,Z7724,(R u65 Z29 65)⟩,⟨(R Z932 u84 84),(R (R Z5059 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1754,Z6182,Z1754,Z1754⟩,⟨(R u49 Z2525 49),Z6946,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z194,Z4100,(R Z7815 u104 104),Z194⟩,⟨(R u88 Z1184 88),(R (R (R Z5240 u15 15) u79 79) u106 106),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1925,Z6498,Z1925,Z1925⟩,⟨(R u120 (R u103 Z2823 103) 120),Z7096,(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4470,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1390,Z5531,Z1390,Z1390⟩,⟨Z2199,(R Z6652 u64 64),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),Z7356,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4777 u15 15) u79 79) u106 106),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1494 93),Z5974,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R Z6810 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3455,Z7553,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R Z7745 u104 104),(R u65 Z65 65)⟩,⟨(R u20 Z998 20),Z5101,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u103 Z1810 103),Z6272,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2575,Z6966,Z2575,Z2575⟩⟩,⟨⟨Z268,(R (R Z4195 u15 15) u79 79),Z7835,Z268⟩,⟨(R u29 Z1255 29),(R (R Z5262 u15 15) u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R Z6538 u104 104),Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z7202,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z480,Z4555,Z480,Z480⟩,⟨Z1411,Z5612,Z1411,Z1411⟩,⟨Z2237,Z6684,Z2237,Z2237⟩,⟨Z3237,Z7491,Z3237,Z3237⟩⟩,⟨⟨Z607,Z4854,Z607,Z607⟩,⟨(R u93 Z1527 93),Z6008,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z6841,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3531,(R Z7596 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,Z7766,(R u1 Z103 1)⟩,⟨Z1114,Z5164,Z1114,Z1114⟩,⟨Z1832,(R Z6372 u104 104),Z1832,Z1832⟩,⟨(R u113 Z2615 113),Z6998,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z295,(R (R Z4220 u15 15) u79 79),Z295,Z295⟩,⟨Z1330,(R (R (R Z5293 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6572 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),Z7250,(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z511 u106 106),(R Z4655 u106 106),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R u60 Z1429 60),Z5712,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2257,Z6725,Z2257,Z2257⟩,⟨Z3319,Z7519,Z3319,Z3319⟩⟩,⟨⟨Z696,Z4911,Z696,Z696⟩,⟨(R u93 Z1590 93),Z6060,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6861 u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3614,Z7625,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R Z7709 u104 104),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5005 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6128,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2512 113),Z6904,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z174,(R Z4023 u106 106),(R Z7798 u104 104),Z174⟩,⟨Z1161,(R (R Z5224 u15 15) u79 79),Z1161,Z1161⟩,⟨(R Z1866 u104 104),Z6426,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2772 120),Z7054,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z357,Z4336,Z357,Z357⟩,⟨Z1368,Z5468,Z1368,Z1368⟩,⟨Z2156,(R Z6622 u104 104),Z2156,Z2156⟩,⟨(R u60 Z3056 60),Z7313,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4761 u106 106),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1480 29),(R Z5809 u126 126),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2302 45),Z6772,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3385,(R Z7541 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3729,(R Z7731 u64 64),Z35⟩,⟨(R u20 Z941 20),(R (R Z5063 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1762 u106 106),(R Z6204 u104 104),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2532 49),(R Z6951 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4124 u15 15) u79 79),Z7819,(R u65 Z221 65)⟩,⟨(R u88 Z1229 88),(R (R Z5246 u15 15) u79 79),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1940,(R Z6504 u104 104),Z1940,Z1940⟩,⟨(R u120 Z2867 120),(R Z7127 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4516,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z5552 u106 106),Z1394,Z1394⟩,⟨Z2212,Z6660,Z2212,Z2212⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7369 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z4783 u15 15) u79 79),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1499 93),Z5988,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6815,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3470,Z7559,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,Z7749,(R u65 Z69 65)⟩,⟨(R u20 Z1005 20),Z5122,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1820,(R Z6292 u64 64),Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6983,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z275,(R (R Z4202 u15 15) u79 79),(R Z7842 u64 64),Z275⟩,⟨(R u93 Z1292 93),(R (R Z5268 u15 15) u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z1973 u104 104),Z6544,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2934 113),(R Z7207 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z486,Z4568,Z486,Z486⟩,⟨Z1416,Z5624,Z1416,Z1416⟩,⟨Z2241,(R Z6705 u64 64),Z2241,Z2241⟩,⟨Z3258,Z7495,Z3258,Z3258⟩⟩,⟨⟨(R Z614 u80 80),Z4863,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1534 93),Z6018,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2357 109),Z6846,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3540,(R Z7604 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R Z7770 u104 104),(R u65 Z117 65)⟩,⟨(R Z1119 u24 24),(R Z5181 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1836,Z6382,Z1836,Z1836⟩,⟨(R u60 (R u20 Z2648 20) 60),(R Z7010 u104 104),(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z299,(R (R Z4229 u15 15) u79 79),Z299,Z299⟩,⟨Z1337,(R (R (R Z5301 u15 15) u79 79) u126 126),Z1337,Z1337⟩,⟨Z2045,Z6578,Z2045,Z2045⟩,⟨Z2999,(R Z7256 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z528,(R Z4687 u126 126),Z528,Z528⟩,⟨(R u60 (R u20 Z1433 20) 60),(R (R Z5736 u106 106) u126 126),(R u60 (R u20 Z1433 20) 60),(R u60 (R u20 Z1433 20) 60)⟩,⟨(R u60 Z2261 60),(R Z6730 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3327,(R Z7523 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4923 u15 15) u79 79),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,Z6068,Z1606,Z1606⟩,⟨(R Z2456 u64 64),Z6865,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3618,Z7688,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,Z7713,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z5014 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1730,Z6142,Z1730,Z1730⟩,⟨(R u113 Z2516 113),Z6911,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z182,Z4050,(R (R Z7802 u64 64) u104 104),Z182⟩,⟨(R Z1171 u24 24),(R (R Z5229 u15 15) u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1870 u104 104),Z6436,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2787,Z7086,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z364 16),Z4426,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1377,Z5480,Z1377,Z1377⟩,⟨Z2160,Z6630,Z2160,Z2160⟩,⟨(R u60 Z3066 60),Z7325,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z565,Z4767,Z565,Z565⟩,⟨(R u93 Z1486 93),Z5856,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2310 45),Z6795,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3413,(R (R Z7545 u64 64) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,Z7735,(R u1 Z39 1)⟩,⟨(R Z984 u84 84),(R (R Z5068 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1787 u39 39),Z6212,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2552 113),Z6955,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4155,Z7823,(R u65 Z233 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R (R Z5251 u15 15) u79 79) u106 106),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1947,Z6514,Z1947,Z1947⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7155,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z459,(R Z4527 u106 106),Z459,Z459⟩,⟨Z1402,Z5587,Z1402,Z1402⟩,⟨Z2220,Z6668,Z2220,Z2220⟩,⟨(R Z3181 u64 64),Z7380,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z593,Z4827,Z593,Z593⟩,⟨(R u29 Z1503 29),Z5993,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2328 109),(R Z6831 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3501,(R Z7580 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R Z7753 u64 64),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),Z5139,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z6358,Z1824,Z1824⟩,⟨(R u49 Z2591 49),Z6987,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z284,(R (R Z4209 u15 15) u79 79),(R Z7852 u64 64),Z284⟩,⟨Z1309,(R (R (R Z5275 u15 15) u79 79) u126 126),Z1309,Z1309⟩,⟨(R u103 Z2016 103),Z6552,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2953,Z7212,Z2953,Z2953⟩⟩,⟨⟨Z497,(R Z4594 u106 106),Z497,Z497⟩,⟨(R u20 Z1421 20),Z5657,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2246,Z6714,Z2246,Z2246⟩,⟨Z3263,(R Z7500 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4874 u126 126),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1555 29),(R Z6026 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),Z6850,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3570,Z7612,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R (R Z7775 u64 64) u104 104),(R u65 Z127 65)⟩,⟨(R u88 Z1124 88),(R (R Z5209 u15 15) u79 79),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1844,Z6394,Z1844,Z1844⟩,⟨(R u49 Z2682 49),Z7017,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4234 u15 15) u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1346,(R (R (R Z5312 u15 15) u79 79) u126 126),Z1346,Z1346⟩,⟨(R (R Z2053 u39 39) u56 56),Z6588,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3018,(R Z7269 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z536,Z4733,Z536,Z536⟩,⟨Z1451,Z5746,Z1451,Z1451⟩,⟨Z2277,(R Z6747 u64 64),Z2277,Z2277⟩,⟨Z3351,Z7528,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4927 u15 15) u79 79),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u88 Z1641 88),Z6078,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6871,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3633,Z7692,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7718,(R u65 Z25 65)⟩,⟨Z908,(R Z5037 u106 106),Z908,Z908⟩,⟨Z1736,Z6156,Z1736,Z1736⟩,⟨(R u113 Z2521 113),Z6921,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4056 u15 15) u79 79),(R (R Z7807 u64 64) u104 104),(R Z190 u84 84)⟩,⟨(R u88 Z1177 88),(R (R Z5235 u15 15) u79 79),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u109 Z1906 109),(R Z6446 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 (R u103 Z2816 103) 120),Z7090,(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩⟩,⟨⟨Z380,(R Z4442 u106 106),Z380,Z380⟩,⟨Z1384,(R Z5501 u126 126),Z1384,Z1384⟩,⟨Z2193,Z6640,Z2193,Z2193⟩,⟨(R (R u60 Z3074 60) u64 64),Z7348,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4772 u15 15) u79 79),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),Z5958,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6801,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3427,Z7549,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7740 u64 64),(R u1 Z45 1)⟩,⟨(R u20 Z991 20),Z5090,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u103 Z1797 103),Z6238,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2556 113),Z6960,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z4170,(R Z7829 u64 64),Z261⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z5257 u15 15) u79 79),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1956,(R Z6532 u64 64),Z1956,Z1956⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7181,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z472,(R Z4546 u126 126),Z472,Z472⟩,⟨Z1407,(R Z5601 u106 106),Z1407,Z1407⟩,⟨Z2225,Z6677,Z2225,Z2225⟩,⟨(R Z3232 u64 64),Z7390,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z600,(R Z4836 u126 126),Z600,Z600⟩,⟨(R u29 Z1507 29),Z6001,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z6836,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3512,(R Z7587 u64 64),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3868,(R Z7758 u64 64),(R u1 Z99 1)⟩,⟨(R u93 Z1088 93),(R Z5146 u126 126),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z6368,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6993 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z290,(R (R Z4213 u15 15) u79 79),Z290,Z290⟩,⟨Z1323,(R (R Z5280 u15 15) u79 79),Z1323,Z1323⟩,⟨(R (R u103 Z2024 103) u104 104),Z6562,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2964,Z7241,Z2964,Z2964⟩⟩,⟨⟨(R Z507 u106 106),(R Z4614 u126 126),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1425,(R Z5673 u106 106),Z1425,Z1425⟩,⟨Z2253,Z6720,Z2253,Z2253⟩,⟨(R u120 Z3310 120),Z7515,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z671,(R Z4903 u126 126),Z671,Z671⟩,⟨(R u29 Z1568 29),Z6046,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6856 u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3593,(R Z7617 u64 64),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3980,(R Z7781 u64 64),Z141⟩,⟨(R u88 Z1133 88),(R (R Z5213 u15 15) u79 79),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1852,Z6408,Z1852,Z1852⟩,⟨Z2731,(R Z7021 u64 64),Z2731,Z2731⟩⟩,⟨⟨(R u103 Z333 103),(R (R (R Z4247 u15 15) u79 79) u126 126),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1353,Z5434,Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R Z6600 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3044,Z7278,Z3044,Z3044⟩⟩,⟨⟨Z542,(R Z4744 u106 106),Z542,Z542⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5768 u106 106),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6753,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3359,Z7532,Z3359,Z3359⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4932 u15 15) u79 79),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u88 Z1650 88),Z6094,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2490 49),(R Z6877 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3642,Z7698,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R Z7706 u104 104),(R u1 Z4 1)⟩,⟨(R u16 (R Z798 u15 15) 16),Z4980,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6900 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3992,Z7789,(R u20 Z161 20)⟩,⟨Z1140,(R (R Z5221 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1860,(R Z6420 u104 104),Z1860,Z1860⟩,⟨(R Z2757 u56 56),Z7029,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z353,Z4326,Z353,Z353⟩,⟨Z1358,Z5449,Z1358,Z1358⟩,⟨Z2150,(R Z6612 u104 104),Z2150,Z2150⟩,⟨(R Z3050 u124 124),Z7310,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z558,Z4757,Z558,Z558⟩,⟨(R u29 Z1474 29),(R Z5797 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2298 45),Z6759,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3380,(R Z7538 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,Z7725,(R u65 Z30 65)⟩,⟨(R Z933 u84 84),(R (R Z5060 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1759 u106 106),Z6194,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2527 49),Z6948,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4115 u126 126),(R (R Z7816 u64 64) u104 104),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z5241 u15 15) u79 79),Z1186,Z1186⟩,⟨Z1930,Z6500,Z1930,Z1930⟩,⟨(R u103 Z2827 103),(R Z7106 u64 64),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z406,Z4510,Z406,Z406⟩,⟨Z1391,Z5537,Z1391,Z1391⟩,⟨Z2209,Z6654,Z2209,Z2209⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7357,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4778 u15 15) u79 79),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1495 93),Z5978,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z6811,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3456,Z7554,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R Z7746 u104 104),(R u65 Z66 65)⟩,⟨(R u20 Z999 20),Z5103,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1815,Z6274,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z6969,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z269,(R (R Z4196 u15 15) u79 79),(R Z7836 u64 64),Z269⟩,⟨(R u93 Z1281 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1970,(R Z6540 u104 104),Z1970,Z1970⟩,⟨(R u113 Z2927 113),Z7204,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z481,(R Z4563 u106 106),Z481,Z481⟩,⟨Z1412,(R Z5618 u106 106),Z1412,Z1412⟩,⟨Z2238,(R Z6688 u64 64),Z2238,Z2238⟩,⟨Z3242,Z7492,Z3242,Z3242⟩⟩,⟨⟨Z611,(R Z4857 u126 126),Z611,Z611⟩,⟨(R u93 Z1529 93),Z6010,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2337 45),Z6842,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3533,(R Z7597 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R Z7767 u64 64),(R u1 Z104 1)⟩,⟨Z1115,(R Z5172 u106 106),Z1115,Z1115⟩,⟨Z1833,Z6374,Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R Z7000 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z296,(R (R (R Z4226 u15 15) u79 79) u106 106),Z296,Z296⟩,⟨Z1333,(R (R (R (R Z5296 u15 15) u79 79) u106 106) u126 126),Z1333,Z1333⟩,⟨(R u103 Z2029 103),Z6573,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2996 u106 106) u124 124),Z7251,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4666 u106 106) u126 126),Z512,Z512⟩,⟨(R u20 Z1430 20),Z5720,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u60 Z2258 60),Z6726,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3320,Z7520,Z3320,Z3320⟩⟩,⟨⟨Z714,(R Z4914 u106 106),Z714,Z714⟩,⟨(R u93 Z1592 93),Z6062,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,(R (R Z6862 u64 64) u104 104),Z2435,Z2435⟩,⟨Z3615,(R Z7626 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R Z7710 u104 104),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5007,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6130,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z6907,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z176,Z4032,(R Z7799 u104 104),Z176⟩,⟨Z1167,(R (R Z5225 u15 15) u79 79),Z1167,Z1167⟩,⟨(R Z1867 u104 104),Z6428,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2773 120),Z7082,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4362 u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1369,(R Z5474 u106 106),Z1369,Z1369⟩,⟨Z2157,(R Z6624 u104 104),Z2157,Z2157⟩,⟨(R u60 Z3060 60),Z7314,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z562,Z4762,Z562,Z562⟩,⟨(R u29 Z1483 29),(R Z5838 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2303 45),Z6774,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3386,(R Z7542 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7732 u64 64),(R u1 Z36 1)⟩,⟨(R u20 Z944 20),(R (R Z5064 u15 15) u79 79),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R Z1763 u106 106),Z6206,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2549 113),Z6952,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4146,Z7820,(R u65 Z226 65)⟩,⟨(R u88 Z1230 88),(R (R Z5247 u15 15) u79 79),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1943,Z6508,Z1943,Z1943⟩,⟨(R u120 Z2868 120),Z7132,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4518,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z5554,Z1395,Z1395⟩,⟨Z2217,Z6662,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7372 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 Z583 16),Z4799,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨Z1500,Z5989,Z1500,Z1500⟩,⟨(R u109 Z2324 109),(R Z6817 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3472,(R Z7560 u64 64),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,Z7750,(R u65 Z70 65)⟩,⟨(R u20 Z1009 20),Z5129,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1821,Z6350,Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z6984 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z276,(R (R Z4203 u15 15) u79 79),Z7844,Z276⟩,⟨(R u93 Z1293 93),(R (R (R Z5270 u15 15) u79 79) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z1974 u104 104),Z6546,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2942,Z7208,Z2942,Z2942⟩⟩,⟨⟨Z488,(R Z4583 u126 126),Z488,Z488⟩,⟨(R u60 Z1417 60),(R Z5633 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2242,(R Z6708 u64 64),Z2242,Z2242⟩,⟨Z3259,Z7496,Z3259,Z3259⟩⟩,⟨⟨(R Z616 u80 80),(R Z4869 u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1552 u126 126),Z6020,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2359 109),(R Z6847 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3563,(R Z7605 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R Z7771 u104 104),(R u65 Z118 65)⟩,⟨Z1120,Z5182,Z1120,Z1120⟩,⟨Z1837,Z6386,Z1837,Z1837⟩,⟨(R u120 Z2660 120),(R Z7011 u104 104),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z300,(R (R Z4230 u15 15) u79 79),Z300,Z300⟩,⟨Z1341,(R (R Z5302 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2048,Z6580,Z2048,Z2048⟩,⟨(R u60 Z3005 60),(R Z7257 u104 104),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R Z533 u15 15),Z4690,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1440,Z5738,Z1440,Z1440⟩,⟨Z2264,Z6734,Z2264,Z2264⟩,⟨Z3333,Z7524,Z3333,Z3333⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4924 u15 15) u79 79),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6070 u104 104),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2467,Z6866,Z2467,Z2467⟩,⟨Z3619,(R Z7689 u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7714,(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5015,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1733,Z6146,Z1733,Z1733⟩,⟨(R u113 Z2517 113),Z6914,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z185,Z4051,(R Z7803 u104 104),Z185⟩,⟨(R Z1172 u24 24),(R (R Z5230 u15 15) u79 79),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1871,Z6438,Z1871,Z1871⟩,⟨Z2802,(R Z7087 u104 104),Z2802,Z2802⟩⟩,⟨⟨Z366,Z4432,Z366,Z366⟩,⟨Z1380,(R Z5488 u106 106),Z1380,Z1380⟩,⟨Z2161,Z6632,Z2161,Z2161⟩,⟨(R u60 Z3067 60),(R Z7331 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u16 Z566 16),(R (R Z4769 u15 15) u79 79),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1487 93),(R Z5868 u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),(R Z6798 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3417,Z7546,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,Z7736,(R u1 Z40 1)⟩,⟨(R Z985 u84 84),(R (R (R Z5071 u15 15) u79 79) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1788 u39 39),Z6214,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2553 113),Z6956,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z244,(R Z4163 u106 106),Z7824,Z244⟩,⟨(R u120 (R u88 Z1237 88) 120),(R (R Z5252 u15 15) u79 79),(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1948,Z6516,Z1948,Z1948⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7165,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z463,Z4533,Z463,Z463⟩,⟨Z1403,Z5589,Z1403,Z1403⟩,⟨Z2222,(R Z6670 u64 64),Z2222,Z2222⟩,⟨(R Z3182 u64 64),Z7383,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z594,Z4829,Z594,Z594⟩,⟨(R u29 Z1504 29),Z5996,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2329,Z6832,Z2329,Z2329⟩,⟨Z3505,Z7581,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,Z7754,(R u1 Z90 1)⟩,⟨(R u93 Z1070 93),(R Z5141 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,Z6360,Z1825,Z1825⟩,⟨(R u113 Z2602 113),Z6989,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z285,(R (R Z4210 u15 15) u79 79),Z285,Z285⟩,⟨Z1310,(R (R Z5276 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u103 Z2021 103),Z6556,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u60 Z2958 60),Z7213,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z499,(R Z4595 u106 106),Z499,Z499⟩,⟨(R u60 (R u20 Z1422 20) 60),Z5658,(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨(R u60 Z2248 60),Z6715,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u120 Z3298 120),Z7512,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4875,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),(R Z6028 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z6851,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3572,Z7613,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,Z7776,(R u65 Z128 65)⟩,⟨(R u88 Z1125 88),(R (R Z5210 u15 15) u79 79),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1846,(R Z6398 u64 64),Z1846,Z1846⟩,⟨(R u113 Z2708 113),Z7018,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R (R Z4235 u15 15) u79 79),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1347,Z5422,Z1347,Z1347⟩,⟨(R (R Z2054 u39 39) u56 56),Z6592,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨Z3038,(R (R Z7271 u64 64) u104 104),Z3038,Z3038⟩⟩,⟨⟨(R Z537 u15 15),(R (R Z4734 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5752 u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2286,Z6748,Z2286,Z2286⟩,⟨Z3352,Z7529,Z3352,Z3352⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4928 u15 15) u79 79),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u88 Z1643 88),Z6080,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6872,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3635,Z7694,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z7720,(R u65 Z26 65)⟩,⟨Z927,Z5046,Z927,Z927⟩,⟨Z1737,Z6158,Z1737,Z1737⟩,⟨Z2522,Z6922,Z2522,Z2522⟩⟩,⟨⟨(R Z191 u84 84),Z4083,(R Z7809 u104 104),(R Z191 u84 84)⟩,⟨(R u88 Z1179 88),(R (R Z5236 u15 15) u79 79),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6448 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u120 (R u103 Z2819 103) 120),Z7092,(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩⟩,⟨⟨(R u88 Z382 88),Z4451,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1385,Z5516,Z1385,Z1385⟩,⟨Z2196,Z6642,Z2196,Z2196⟩,⟨(R (R u60 Z3075 60) u64 64),Z7349,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u16 Z572 16),(R (R Z4773 u15 15) u79 79),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1491 93),Z5960,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z6803,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3451,Z7550,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7741 u104 104),(R u65 Z62 65)⟩,⟨(R u20 Z992 20),Z5091,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1798 103),Z6242,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),Z6961,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,(R Z4183 u126 126),Z7830,Z262⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R Z5258 u15 15) u79 79),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1957,Z6533,Z1957,Z1957⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7182,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z475,(R Z4547 u126 126),Z475,Z475⟩,⟨Z1408,Z5603,Z1408,Z1408⟩,⟨Z2229,Z6678,Z2229,Z2229⟩,⟨(R Z3233 u64 64),(R Z7391 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z601,Z4840,Z601,Z601⟩,⟨(R u29 Z1508 29),Z6002,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),(R Z6838 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3527,Z7588,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,Z7759,(R u1 Z100 1)⟩,⟨Z1091,Z5147,Z1091,Z1091⟩,⟨Z1829,(R Z6369 u104 104),Z1829,Z1829⟩,⟨(R u113 Z2612 113),Z6994,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z291,(R (R Z4215 u15 15) u79 79),Z291,Z291⟩,⟨Z1327,(R (R (R Z5283 u15 15) u79 79) u126 126),Z1327,Z1327⟩,⟨(R (R u103 Z2025 103) u104 104),Z6564,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2965,Z7245,Z2965,Z2965⟩⟩,⟨⟨(R Z508 u106 106),(R Z4615 u126 126),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨(R u60 Z1426 60),Z5693,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2254 60),Z6721,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7516,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4904 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1580 93),Z6050,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),(R Z6857 u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3594,Z7618,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R (R Z3981 u15 15) u79 79),Z7782,(R u20 Z153 20)⟩,⟨(R u88 Z1134 88),(R (R (R Z5215 u15 15) u79 79) u106 106),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1853,Z6410,Z1853,Z1853⟩,⟨Z2734,Z7022,Z2734,Z2734⟩⟩,⟨⟨(R u103 Z336 103),(R (R (R Z4248 u15 15) u79 79) u126 126),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1354,Z5438,Z1354,Z1354⟩,⟨(R u109 Z2121 109),(R Z6604 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z3046 u124 124),(R Z7282 u64 64),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z546,(R (R Z4751 u15 15) u79 79),Z546,Z546⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5769 u106 106),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6755,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3372,Z7533,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z794 16),(R (R (R Z4935 u15 15) u79 79) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1655 u80 80),Z6096,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2505 49),(R Z6880 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,Z7699,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R Z7707 u104 104),(R u1 Z5 1)⟩,⟨(R u16 (R Z799 u15 15) 16),Z4991,(R u16 (R Z799 u15 15) 16),(R u16 (R Z799 u15 15) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),Z6901,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z163,Z3999,(R Z7795 u64 64),Z163⟩,⟨Z1146,(R (R Z5222 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1864,Z6422,Z1864,Z1864⟩,⟨(R u120 Z2763 120),(R Z7035 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z354,Z4327,Z354,Z354⟩,⟨Z1359,Z5459,Z1359,Z1359⟩,⟨Z2151,(R Z6616 u104 104),Z2151,Z2151⟩,⟨(R u60 Z3054 60),Z7311,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z559 u79 79),Z4758,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1475 29),(R (R Z5800 u106 106) u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2299 45),(R Z6763 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3382,(R Z7539 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R Z7726 u64 64),(R u65 Z31 65)⟩,⟨Z934,(R (R Z5061 u15 15) u79 79),Z934,Z934⟩,⟨(R Z1760 u106 106),Z6198,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2528 49),Z6949,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4122 u15 15) u79 79),(R (R Z7817 u64 64) u104 104),(R u1 Z206 1)⟩,⟨Z1193,(R (R Z5242 u15 15) u79 79),Z1193,Z1193⟩,⟨Z1936,(R Z6501 u104 104),Z1936,Z1936⟩,⟨(R u103 Z2830 103),(R Z7120 u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4514,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1392,Z5541,Z1392,Z1392⟩,⟨Z2210,Z6656,Z2210,Z2210⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7361 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 Z578 16),(R (R Z4779 u15 15) u79 79),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1497 93),Z5980,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6812,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3458,Z7555,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R (R Z7747 u64 64) u104 104),(R u65 Z67 65)⟩,⟨(R u20 Z1003 20),Z5106,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1818,Z6286,Z1818,Z1818⟩,⟨(R u49 Z2578 49),(R Z6970 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,(R (R Z4198 u15 15) u79 79),Z7840,Z270⟩,⟨(R u93 Z1286 93),(R (R (R Z5266 u15 15) u79 79) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z1971 u104 104),Z6541,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2928 113),Z7205,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z483,(R Z4564 u106 106),Z483,Z483⟩,⟨Z1413,Z5620,Z1413,Z1413⟩,⟨Z2239,Z6702,Z2239,Z2239⟩,⟨Z3244,(R Z7493 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R Z612 u80 80),(R Z4861 u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1531 93),Z6012,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),Z6843,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3536,Z7598,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R Z7768 u64 64),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),(R Z5173 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1834,Z6378,Z1834,Z1834⟩,⟨(R u113 Z2617 113),Z7003,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z297,(R (R (R Z4227 u15 15) u79 79) u106 106),Z297,Z297⟩,⟨Z1335,(R (R (R Z5297 u15 15) u79 79) u106 106),Z1335,Z1335⟩,⟨Z2041,Z6574,Z2041,Z2041⟩,⟨(R (R Z2997 u106 106) u126 126),Z7252,(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z516,(R (R Z4667 u106 106) u126 126),Z516,Z516⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z5723 u126 126),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨(R u60 Z2259 60),Z6728,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3321,(R Z7521 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R Z718 u80 80),(R Z4919 u126 126),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1594 93),Z6064,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u16 Z2444 16),Z6863,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3616,Z7630,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R (R Z7711 u64 64) u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5010 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1712,Z6132,Z1712,Z1712⟩,⟨(R u113 Z2514 113),(R Z6909 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z178,(R Z4044 u126 126),(R Z7800 u104 104),Z178⟩,⟨(R Z1169 u24 24),(R (R Z5226 u15 15) u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1868,Z6430,Z1868,Z1868⟩,⟨(R u120 Z2776 120),Z7084,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z360,Z4378,Z360,Z360⟩,⟨Z1370,Z5476,Z1370,Z1370⟩,⟨Z2158,(R (R Z6626 u64 64) u104 104),Z2158,Z2158⟩,⟨(R u60 Z3061 60),Z7318,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R Z563 u79 79),Z4763,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u93 Z1484 93),(R (R Z5845 u106 106) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),(R Z6778 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3390,(R Z7543 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R Z7733 u104 104),(R u1 Z37 1)⟩,⟨Z962,(R (R (R Z5066 u15 15) u79 79) u106 106),Z962,Z962⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6953,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4147,Z7821,(R u65 Z227 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R Z5248 u15 15) u79 79),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1945,Z6510,Z1945,Z1945⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z7146 u104 104),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4519,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z5576,Z1396,Z1396⟩,⟨Z2218,Z6664,Z2218,Z2218⟩,⟨(R Z3179 u64 64),(R (R Z7376 u64 64) u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u16 Z584 16),Z4800,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1501 29),Z5990,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2325 109),Z6829,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3495,(R Z7563 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3854,Z7751,(R u65 Z71 65)⟩,⟨(R (R u20 Z1011 20) u24 24),Z5132,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1822,Z6351,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z6985,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z281,(R (R Z4204 u15 15) u79 79),Z7846,Z281⟩,⟨Z1304,(R (R Z5271 u15 15) u79 79),Z1304,Z1304⟩,⟨(R Z1976 u104 104),Z6548,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,Z7209,Z2946,Z2946⟩⟩,⟨⟨Z491,Z4588,Z491,Z491⟩,⟨(R u20 Z1418 20),(R Z5637 u106 106),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2243,(R Z6712 u64 64),Z2243,Z2243⟩,⟨Z3260,Z7498,Z3260,Z3260⟩⟩,⟨⟨(R Z617 u80 80),Z4870,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1553,Z6022,Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R Z6848 u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3564,(R Z7606 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R Z7773 u104 104),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),Z5186,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1838,Z6389,Z1838,Z1838⟩,⟨(R u120 Z2666 120),(R Z7013 u104 104),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4231 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1344,(R (R (R Z5305 u15 15) u79 79) u126 126),Z1344,Z1344⟩,⟨(R (R Z2051 u39 39) u56 56),Z6582,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨(R u60 Z3006 60),Z7259,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R Z534 u15 15),(R Z4703 u126 126),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1442,Z5742,Z1442,Z1442⟩,⟨Z2273,Z6737,Z2273,Z2273⟩,⟨Z3337,Z7525,Z3337,Z3337⟩⟩,⟨⟨Z722,(R (R Z4925 u15 15) u79 79),Z722,Z722⟩,⟨(R u88 Z1637 88),(R Z6072 u104 104),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨Z2473,(R Z6868 u64 64),Z2473,Z2473⟩,⟨Z3620,Z7690,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,Z7715,(R u65 Z23 65)⟩,⟨Z883,(R Z5022 u106 106),Z883,Z883⟩,⟨Z1734,Z6148,Z1734,Z1734⟩,⟨(R u113 Z2518 113),Z6918,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4054 u15 15) u79 79),(R Z7805 u104 104),(R Z188 u84 84)⟩,⟨(R Z1173 u24 24),(R (R (R Z5233 u15 15) u79 79) u126 126),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6440,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2805,Z7088,Z2805,Z2805⟩⟩,⟨⟨(R u16 Z368 16),Z4434,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1381,(R Z5489 u106 106),Z1381,Z1381⟩,⟨Z2162,Z6634,Z2162,Z2162⟩,⟨(R u60 Z3068 60),Z7343,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z567,(R (R Z4770 u15 15) u79 79),Z567,Z567⟩,⟨(R u93 Z1488 93),Z5954,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),Z6799,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3422,Z7547,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,Z7738,(R u1 Z42 1)⟩,⟨(R Z986 u84 84),(R (R Z5072 u15 15) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1789,Z6226,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6957,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z247,(R Z4164 u106 106),Z7825,Z247⟩,⟨(R u88 Z1241 88),(R (R Z5253 u15 15) u79 79),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1949,Z6520,Z1949,Z1949⟩,⟨(R u120 Z2877 120),Z7174,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z466,Z4534,Z466,Z466⟩,⟨Z1404,(R Z5591 u106 106),Z1404,Z1404⟩,⟨Z2223,(R Z6672 u64 64),Z2223,Z2223⟩,⟨Z3183,Z7386,Z3183,Z3183⟩⟩,⟨⟨Z595,(R Z4831 u106 106),Z595,Z595⟩,⟨(R u29 Z1505 29),(R Z5998 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z6833,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3506,Z7582,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,Z7756,(R u1 Z91 1)⟩,⟨(R u93 Z1076 93),Z5142,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1826,Z6362,Z1826,Z1826⟩,⟨(R u113 Z2603 113),Z6990,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z287,(R (R Z4211 u15 15) u79 79),Z287,Z287⟩,⟨Z1321,(R (R (R Z5278 u15 15) u79 79) u106 106),Z1321,Z1321⟩,⟨(R u103 Z2022 103),Z6558,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u60 Z2959 60),(R Z7214 u64 64),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z502,(R Z4596 u106 106),Z502,Z502⟩,⟨(R u60 Z1423 60),Z5662,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2249,Z6717,Z2249,Z2249⟩,⟨(R u120 Z3299 120),Z7513,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4887 u106 106) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z6032,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z6854,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3578,Z7614,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,Z7778,(R u65 Z129 65)⟩,⟨Z1127,(R (R Z5211 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1847,(R Z6400 u64 64),Z1847,Z1847⟩,⟨(R u113 Z2714 113),Z7019,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z4236 u15 15) u79 79),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1348,Z5426,Z1348,Z1348⟩,⟨(R (R Z2055 u39 39) u56 56),Z6596,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3041,Z7274,Z3041,Z3041⟩⟩,⟨⟨(R Z538 u15 15),Z4736,(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R Z1462 u124 124),(R Z5754 u106 106),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6750,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3353,(R Z7530 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u16 Z791 16),(R (R (R Z4930 u15 15) u79 79) u106 106),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1645,Z6082,Z1645,Z1645⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6873 u64 64),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3637,(R Z7696 u64 64),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,Z7721,(R u65 Z27 65)⟩,⟨(R Z930 u84 84),Z5050,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1750,(R Z6168 u64 64),Z1750,Z1750⟩,⟨(R u49 Z2523 49),Z6925,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z192 u84 84),Z4087,(R Z7810 u104 104),(R Z192 u84 84)⟩,⟨(R u88 Z1180 88),(R (R Z5237 u15 15) u79 79),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6494,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u120 (R u103 Z2821 103) 120),Z7093,(R u120 (R u103 Z2821 103) 120),(R u120 (R u103 Z2821 103) 120)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4462 u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1388,Z5521,Z1388,Z1388⟩,⟨Z2197,Z6644,Z2197,Z2197⟩,⟨(R u60 Z3076 60),(R Z7352 u64 64),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨Z573,(R (R Z4774 u15 15) u79 79),Z573,Z573⟩,⟨(R u93 Z1492 93),Z5962,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R Z6805 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3452,(R Z7551 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R Z7742 u104 104),(R u65 Z63 65)⟩,⟨(R u20 Z993 20),Z5096,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u103 Z1808 103),Z6266,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2558 113),(R Z6963 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,(R Z4184 u126 126),(R Z7831 u64 64),Z263⟩,⟨(R u88 (R Z1248 u84 84) 88),(R (R Z5259 u15 15) u79 79),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z1967,Z6534,Z1967,Z1967⟩,⟨(R u120 (R Z2887 u104 104) 120),Z7183,(R u120 (R Z2887 u104 104) 120),(R u120 (R Z2887 u104 104) 120)⟩⟩,⟨⟨Z477,Z4553,Z477,Z477⟩,⟨Z1409,(R Z5606 u126 126),Z1409,Z1409⟩,⟨Z2235,Z6680,Z2235,Z2235⟩,⟨(R Z3234 u64 64),Z7395,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z605,(R Z4847 u126 126),Z605,Z605⟩,⟨(R u29 Z1509 29),Z6004,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z6839,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3528,(R Z7589 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,Z7761,(R u1 Z101 1)⟩,⟨Z1095,Z5148,Z1095,Z1095⟩,⟨Z1830,(R Z6370 u104 104),Z1830,Z1830⟩,⟨(R u113 Z2613 113),Z6995,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z293,(R (R Z4218 u15 15) u79 79),Z293,Z293⟩,⟨Z1328,(R (R Z5284 u15 15) u79 79),Z1328,Z1328⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6566 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),Z7248,(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4649 u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u20 Z1427 20),Z5701,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2255,Z6722,Z2255,Z2255⟩,⟨Z3317,Z7517,Z3317,Z3317⟩⟩,⟨⟨(R u16 Z683 16),Z4906,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u93 Z1581 93),Z6052,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6858 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3595,Z7620,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z3982 u15 15) u79 79),Z7784,(R u20 Z158 20)⟩,⟨(R u88 Z1135 88),(R (R Z5216 u15 15) u79 79),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1854,Z6412,Z1854,Z1854⟩,⟨Z2743,Z7024,Z2743,Z2743⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4250 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1355,(R Z5441 u126 126),Z1355,Z1355⟩,⟨(R u109 Z2122 109),(R Z6606 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z3047 u124 124),Z7285,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z547,Z4754,Z547,Z547⟩,⟨(R u29 Z1468 29),Z5774,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2293 u124 124),(R Z6756 u104 104),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3373,Z7534,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4936 u15 15) u79 79),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6098 u64 64),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6882 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,Z7702,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R Z7708 u104 104),(R u1 Z9 1)⟩,⟨(R u16 (R Z802 u15 15) 16),Z5003,(R u16 (R Z802 u15 15) 16),(R u16 (R Z802 u15 15) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6120,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2511 113),Z6903,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z172,Z4016,(R Z7797 u104 104),Z172⟩,⟨Z1148,(R (R Z5223 u15 15) u79 79),Z1148,Z1148⟩,⟨(R Z1865 u104 104),Z6424,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2764 120),Z7039,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4334,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1360,Z5464,Z1360,Z1360⟩,⟨Z2152,(R Z6620 u104 104),Z2152,Z2152⟩,⟨(R u60 Z3055 60),(R Z7312 u104 104),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z560 u79 79),Z4759,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1477 29),(R Z5801 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z6768,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3384,(R Z7540 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7730,(R u65 Z34 65)⟩,⟨Z936,(R (R Z5062 u15 15) u79 79),Z936,Z936⟩,⟨Z1761,(R Z6202 u104 104),Z1761,Z1761⟩,⟨(R u49 Z2530 49),Z6950,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4123 u15 15) u79 79),Z7818,(R u1 Z207 1)⟩,⟨Z1200,(R (R (R Z5245 u15 15) u79 79) u126 126),Z1200,Z1200⟩,⟨Z1937,(R Z6502 u104 104),Z1937,Z1937⟩,⟨(R u103 Z2833 103),Z7122,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4515,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1393,Z5542,Z1393,Z1393⟩,⟨Z2211,Z6658,Z2211,Z2211⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7364,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z580,(R (R (R Z4782 u15 15) u79 79) u126 126),Z580,Z580⟩,⟨(R u93 Z1498 93),Z5986,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6813,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3469,(R Z7556 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,Z7748,(R u65 Z68 65)⟩,⟨(R u20 Z1004 20),Z5116,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1819,(R Z6290 u64 64),Z1819,Z1819⟩,⟨(R u49 Z2579 49),Z6982,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z273,(R (R Z4200 u15 15) u79 79),(R Z7841 u64 64),Z273⟩,⟨(R u93 Z1287 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z1972 u104 104),Z6542,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2933 113),Z7206,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z485,Z4566,Z485,Z485⟩,⟨(R u20 Z1415 20),(R Z5623 u126 126),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2240,Z6704,Z2240,Z2240⟩,⟨Z3255,Z7494,Z3255,Z3255⟩⟩,⟨⟨(R Z613 u80 80),Z4862,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1532 93),Z6016,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),Z6845,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3538,Z7599,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R Z7769 u104 104),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),(R (R Z5176 u106 106) u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1835,Z6380,Z1835,Z1835⟩,⟨Z2628,(R Z7009 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z298,(R (R (R Z4228 u15 15) u79 79) u106 106),Z298,Z298⟩,⟨Z1336,(R (R Z5298 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2043,Z6576,Z2043,Z2043⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),Z7254,(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z522,(R Z4670 u106 106),Z522,Z522⟩,⟨(R u60 Z1432 60),(R Z5733 u106 106),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2260,Z6729,Z2260,Z2260⟩,⟨Z3323,Z7522,Z3323,Z3323⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4922 u15 15) u79 79),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1604 u79 79),Z6065,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u16 Z2453 16),Z6864,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3617,(R Z7631 u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7712,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5012,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1723,(R Z6140 u104 104),Z1723,Z1723⟩,⟨(R u113 Z2515 113),Z6910,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z180,Z4047,(R Z7801 u104 104),Z180⟩,⟨(R Z1170 u24 24),(R (R (R Z5228 u15 15) u79 79) u106 106),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1869 u104 104),Z6432,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2785 u126 126),Z7085,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u16 Z362 16),Z4422,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1374,(R Z5479 u126 126),Z1374,Z1374⟩,⟨Z2159,(R (R Z6628 u64 64) u104 104),Z2159,Z2159⟩,⟨(R u60 Z3062 60),(R Z7319 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4766 u126 126),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u93 Z1485 93),(R Z5855 u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2308 45),Z6793,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3412,(R Z7544 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z7734,(R u1 Z38 1)⟩,⟨(R Z983 u84 84),(R (R Z5067 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1786 u39 39),Z6210,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),Z6954,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4151,(R Z7822 u64 64),(R u65 Z232 65)⟩,⟨(R u88 Z1235 88),(R (R Z5249 u15 15) u79 79),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1946,Z6512,Z1946,Z1946⟩,⟨(R u120 Z2871 120),Z7154,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z455,(R Z4526 u106 106),Z455,Z455⟩,⟨Z1401,(R Z5579 u126 126),Z1401,Z1401⟩,⟨Z2219,Z6666,Z2219,Z2219⟩,⟨(R Z3180 u64 64),Z7377,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z585,Z4812,Z585,Z585⟩,⟨(R u29 Z1502 29),Z5992,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2326 109),Z6830,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3498,(R Z7565 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3859,Z7752,Z88⟩,⟨(R (R u20 Z1015 20) u24 24),Z5137,(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1823,Z6352,Z1823,Z1823⟩,⟨(R u49 Z2589 49),Z6986,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z282,(R (R Z4206 u15 15) u79 79),(R Z7848 u64 64),Z282⟩,⟨Z1307,(R (R Z5272 u15 15) u79 79),Z1307,Z1307⟩,⟨(R u103 Z2015 103),Z6550,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z2947 60),Z7211,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z496,(R Z4593 u106 106),Z496,Z496⟩,⟨(R u60 Z1420 60),(R Z5645 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2245 60),Z6713,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3261,Z7499,Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4871,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z6024,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2381 u106 106) u126 126),Z6849,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,⟨Z3566,(R (R Z7611 u64 64) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R Z7774 u104 104),(R u65 Z126 65)⟩,⟨(R u88 Z1122 88),(R (R Z5208 u15 15) u79 79),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1840,Z6392,Z1840,Z1840⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7015 u64 64) u104 104),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),(R (R Z4232 u15 15) u79 79),(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1345,(R (R Z5306 u15 15) u79 79),Z1345,Z1345⟩,⟨(R Z2052 u39 39),Z6584,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u60 Z3009 60),(R Z7266 u104 104),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z535 u15 15),(R Z4730 u126 126),(R Z535 u15 15),(R Z535 u15 15)⟩,⟨Z1445,(R Z5745 u126 126),Z1445,Z1445⟩,⟨Z2275,Z6742,Z2275,Z2275⟩,⟨Z3339,Z7526,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4926 u15 15) u79 79),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1639,Z6074,Z1639,Z1639⟩,⟨(R Z2482 u104 104),Z6869,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3632,Z7691,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7716,(R u65 Z24 65)⟩,⟨(R u20 Z894 20),(R Z5036 u106 106),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1735,Z6150,Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z6919,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z189,(R (R Z4055 u15 15) u79 79),(R Z7806 u104 104),Z189⟩,⟨(R u88 Z1175 88),(R (R Z5234 u15 15) u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u109 Z1905 109),Z6444,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2815 120),Z7089,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u16 Z371 16),Z4435,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1382,Z5494,Z1382,Z1382⟩,⟨Z2189,Z6636,Z2189,Z2189⟩,⟨(R u60 Z3072 60),(R Z7345 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z569,(R (R Z4771 u15 15) u79 79),Z569,Z569⟩,⟨(R u93 Z1489 93),Z5956,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z6800,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3424,Z7548,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,Z7739,(R u1 Z44 1)⟩,⟨Z988,Z5088,Z988,Z988⟩,⟨(R u103 Z1796 103),(R Z6232 u64 64),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),(R Z6958 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z4167,Z7827,Z256⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R (R Z5256 u15 15) u79 79) u126 126),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1950,Z6524,Z1950,Z1950⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7177,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z471,Z4535,Z471,Z471⟩,⟨Z1406,Z5593,Z1406,Z1406⟩,⟨Z2224,Z6674,Z2224,Z2224⟩,⟨Z3211,(R Z7387 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z599,Z4833,Z599,Z599⟩,⟨(R u29 Z1506 29),(R Z6000 u104 104),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z6834,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3508,Z7586,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,Z7757,(R u1 Z92 1)⟩,⟨(R u93 Z1082 93),Z5143,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1827,Z6366,Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R Z6991 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z288,(R (R Z4212 u15 15) u79 79),Z288,Z288⟩,⟨Z1322,(R (R Z5279 u15 15) u79 79),Z1322,Z1322⟩,⟨(R u103 Z2023 103),Z6560,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u60 Z2962 60),Z7217,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z506,Z4603,Z506,Z506⟩,⟨(R u20 Z1424 20),Z5667,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u60 Z2250 60),Z6718,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3300,(R Z7514 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4889,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z6036,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),(R Z6855 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3589,Z7616,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,Z7779,(R u65 Z130 65)⟩,⟨(R u88 Z1132 88),(R (R Z5212 u15 15) u79 79),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1848,Z6406,Z1848,Z1848⟩,⟨(R u113 Z2720 113),Z7020,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R (R Z4246 u15 15) u79 79) u126 126),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1349,Z5432,Z1349,Z1349⟩,⟨(R Z2056 u56 56),(R Z6598 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3043,Z7275,Z3043,Z3043⟩⟩,⟨⟨Z541,Z4738,Z541,Z541⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5759 u126 126),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2290 u106 106),Z6751,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3355,(R Z7531 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4931 u15 15) u79 79),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u88 Z1647 88),Z6088,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6876,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3639,(R Z7697 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R Z7722 u64 64),(R u65 Z28 65)⟩,⟨(R Z931 u84 84),(R (R Z5058 u15 15) u79 79),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1751,Z6178,Z1751,Z1751⟩,⟨(R u49 Z2524 49),(R Z6931 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4095 u106 106),(R (R Z7811 u64 64) u104 104),(R Z193 u84 84)⟩,⟨(R u88 Z1181 88),(R (R Z5238 u15 15) u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1924,Z6496,Z1924,Z1924⟩,⟨(R u120 Z2822 120),(R Z7094 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u88 Z391 88),Z4466,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1389,Z5527,Z1389,Z1389⟩,⟨Z2198,Z6648,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),Z7355,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z574,(R (R Z4775 u15 15) u79 79),Z574,Z574⟩,⟨(R u93 Z1493 93),Z5966,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z6807,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3454,Z7552,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R Z7743 u104 104),(R u65 Z64 65)⟩,⟨(R u20 Z997 20),(R Z5100 u126 126),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u103 Z1809 103),Z6270,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2574,Z6964,Z2574,Z2574⟩⟩,⟨⟨Z267,(R (R Z4194 u15 15) u79 79),(R Z7832 u64 64),Z267⟩,⟨Z1254,(R (R (R Z5261 u15 15) u79 79) u106 106),Z1254,Z1254⟩,⟨Z1968,Z6536,Z1968,Z1968⟩,⟨(R u49 Z2895 49),(R Z7187 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,Z4554,Z478,Z478⟩,⟨Z1410,(R Z5610 u106 106),Z1410,Z1410⟩,⟨Z2236,Z6682,Z2236,Z2236⟩,⟨(R Z3235 u64 64),Z7490,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z606,Z4848,Z606,Z606⟩,⟨(R u29 Z1510 29),Z6006,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),(R Z6840 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3530,Z7592,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R Z7762 u64 64),(R u1 Z102 1)⟩,⟨Z1102,Z5152,Z1102,Z1102⟩,⟨Z1831,(R Z6371 u104 104),Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6996,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z294,(R (R Z4219 u15 15) u79 79),Z294,Z294⟩,⟨Z1329,(R (R (R Z5292 u15 15) u79 79) u106 106),Z1329,Z1329⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6568 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7249 u104 104),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4654 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u60 (R u20 Z1428 20) 60),Z5708,(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨(R u60 Z2256 60),(R Z6723 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3318,Z7518,Z3318,Z3318⟩⟩,⟨⟨(R u16 Z684 16),Z4910,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1583 93),Z6058,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2420 109),(R Z6860 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3613,(R Z7622 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3983 u15 15) u79 79),Z7785,Z159⟩,⟨(R u88 Z1137 88),(R (R Z5217 u15 15) u79 79),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1858,Z6416,Z1858,Z1858⟩,⟨Z2754,(R Z7026 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4251 u15 15) u79 79),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1356,Z5443,Z1356,Z1356⟩,⟨(R u109 Z2128 109),(R Z6608 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z3048 u124 124),Z7307,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z548,Z4755,Z548,Z548⟩,⟨(R u29 Z1471 29),(R Z5781 u126 126),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6757,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3375,Z7536,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z796 16),Z4955,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6100 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),Z6887,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3647,(R Z7704 u64 64),Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31009 ok31009)
